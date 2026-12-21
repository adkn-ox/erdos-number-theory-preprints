import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Finite residue lists from a uniform inequality on integer vectors.
The polynomial is fixed before the prime set, residue multipliers and box. -/

open Finset Real
noncomputable section
namespace Erdos451

def mass (S : Finset ℕ) : ℝ := ∑ p ∈ S, log (p : ℝ)

/-- The zero reduction is allowed. This convention handles nonprimitive vectors. -/
def Aligned {m : ℕ} (B p : ℕ) (v : Fin m → ℤ) : Prop :=
  ∃ c : ℤ, ∀ i, ∃ a : ℤ, a.natAbs ≤ B ∧ v i ≡ c * a [ZMOD (p : ℤ)]

def Outside {m : ℕ} (P : MvPolynomial (Fin m) ℚ) (v : Fin m → ℤ) : Prop :=
  MvPolynomial.eval (fun i => (v i : ℚ)) P ≠ 0

/-- A projective gcd inequality, written for integer lifts of any content.
Proved via logarithmic Jacobians in Integration/Global.lean and Integration/OpenAI.lean. -/
def GcdBound : Prop := ∀ m : ℕ, 3 ≤ m → ∀ B : ℕ,
  ∃ P : MvPolynomial (Fin m) ℚ, P ≠ 0 ∧ ∃ C : ℝ,
  ∀ v : Fin m → ℤ, Outside P v →
  ∀ H : ℝ, (∀ i, |(v i : ℝ)| ≤ exp H) →
  ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → (∀ p ∈ S, Aligned B p v) →
  ((m : ℝ) - 2) * mass S ≤ (m + 1 : ℝ) * H + C

theorem grid_bound {m : ℕ} {P : MvPolynomial (Fin m) ℚ} (hP : P ≠ 0)
    (T : Finset ℤ) (vanish : ∀ v : Fin m → ℤ, (∀ i, v i ∈ T) → ¬ Outside P v) :
    T.card ≤ P.totalDegree := by
  classical
  by_contra! h
  let U := T.image (fun z : ℤ => (z : ℚ))
  have card : U.card = T.card := Finset.card_image_of_injective _ Int.cast_injective
  apply hP
  apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P (fun _ => U)
  · intro i
    rw [card]
    exact lt_of_le_of_lt (MvPolynomial.degreeOf_le_totalDegree P i) h
  · intro x hx
    choose v hv he using fun i => Finset.mem_image.mp (hx i)
    have hxe : (fun i => (v i : ℚ)) = x := funext he
    rw [← hxe]
    exact not_ne_iff.mp (vanish v hv)

/-- A list may miss a different set of primes in each row. -/
def Fits (B : ℕ) (S : Finset ℕ) (c : ℕ → ℤ) (budget : ℝ) (z : ℤ) : Prop :=
  ∃ D : Finset ℕ, mass D ≤ budget ∧
    ∀ p ∈ S, p ∉ D → ∃ a : ℤ, a.natAbs ≤ B ∧ z ≡ c p * a [ZMOD (p : ℤ)]

lemma mass_mono {A B : Finset ℕ} (h : A ⊆ B) : mass A ≤ mass B := by
  apply Finset.sum_le_sum_of_subset_of_nonneg h
  intro p _ _
  rcases Nat.eq_zero_or_pos p with rfl|hp
  · simp
  · exact log_nonneg (by exact_mod_cast hp)

lemma mass_union (A B : Finset ℕ) : mass (A ∪ B) ≤ mass A + mass B := by
  have h : 0 ≤ mass (A ∩ B) := by simpa [mass] using
    (mass_mono (Finset.empty_subset (A ∩ B)))
  unfold mass at *
  linarith [show ∑ p ∈ A ∪ B, log (p : ℝ) + ∑ p ∈ A ∩ B, log (p : ℝ) = ∑ p ∈ A, log (p : ℝ) + ∑ p ∈ B, log (p : ℝ) from Finset.sum_union_inter]

lemma common_rows {m B : ℕ} {S : Finset ℕ} {c : ℕ → ℤ} {b : ℝ} {v : Fin m → ℤ}
    (rows : ∀ i, Fits B S c b (v i)) :
    ∃ G ⊆ S, mass S - m * b ≤ mass G ∧ ∀ p ∈ G, Aligned B p v := by
  classical
  unfold Fits at rows
  choose D hD h using rows
  have cost (I : Finset (Fin m)) : mass (I.biUnion D) ≤ ∑ i ∈ I, mass (D i) := by
    induction I using Finset.induction_on with
    | empty => simp [mass]
    | @insert i I hi ih =>
      rw [biUnion_insert, sum_insert hi]
      exact (mass_union _ _).trans (add_le_add le_rfl ih)
  let A := univ.biUnion D
  have bound : mass A ≤ m * b := by
    refine (cost univ).trans ?_
    simpa using Finset.sum_le_sum (s := (univ : Finset (Fin m))) (fun i _ => hD i)
  refine ⟨S \ A, sdiff_subset, ?_, ?_⟩
  · have hs : S ⊆ (S \ A) ∪ A := by
      intro p hp
      by_cases hpa : p ∈ A
      · exact mem_union_right _ hpa
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hp, hpa⟩)
    linarith [mass_mono hs, mass_union (S \ A) A]
  · intro p hp
    obtain ⟨hpS, hpA⟩ := mem_sdiff.mp hp
    exact ⟨c p, fun i => h i p hpS (fun hd => hpA (mem_biUnion.mpr ⟨i, mem_univ _, hd⟩))⟩

/-- Uniform finite list bound, with independent erasures per integer.
The parameter t is the saving in the logarithm of the box radius. -/
theorem short_lists (hg : GcdBound) (m B : ℕ) (hm : 3 ≤ m) :
    ∃ L : ℕ, ∃ C : ℝ, ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      ∀ (c : ℕ → ℤ) (T : Finset ℤ) (t b : ℝ),
      (∀ z ∈ T, |(z : ℝ)| ≤ exp (mass S - t)) →
      (∀ z ∈ T, Fits B S c b z) →
      3 * mass S + ((m : ℝ) - 2) * (m * b) + C < (m + 1 : ℝ) * t →
      T.card ≤ L := by
  obtain ⟨P,hP,C,hC⟩ := hg m hm B
  refine ⟨P.totalDegree, C, ?_⟩
  intro S hs c T t b small rows gap
  apply grid_bound hP
  intro v hv hout
  obtain ⟨G,hG,low,align⟩ := common_rows (fun i => rows _ (hv i))
  have ge : (0 : ℝ) ≤ m - 2 := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have upper := hC v hout _ (fun i => small _ (hv i)) G (fun p hp => hs p (hG hp)) align
  linarith [mul_le_mul_of_nonneg_left low ge]

end Erdos451
