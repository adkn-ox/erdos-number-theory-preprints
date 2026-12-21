import ErdosLean.Runs
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination

/-! Prime power incidences in arbitrary positive integer blocks. -/
noncomputable section
namespace Erdos945
open Finset Real Filter

def primes (n H : ℕ) := (Icc 2 (n+H)).filter Nat.Prime
def hits (n H r p : ℕ) := ((Ioc n (n+H)).filter (fun m => p^r ∣ m)).card
def inc (n H r : ℕ) : ℝ := ∑ p ∈ primes n H, (hits n H r p : ℝ)

def countAt (n H r m : ℕ) : ℕ := ((primes n H).filter (fun p => p^r ∣ m)).card

lemma inc_rows (n H r : ℕ) :
    inc n H r = ∑ m ∈ Ioc n (n+H), (countAt n H r m : ℝ) := by
  unfold inc hits countAt
  simp_rw [← Finset.sum_boole]
  exact sum_comm

lemma hits_bound {n H r p : ℕ} (hp : 0 < p) :
    (hits n H r p : ℝ) ≤ H / (p : ℝ)^r + 1 := by
  let d := p ^ r
  have hd : 0 < d := pow_pos hp _
  have bound : hits n H r p ≤ (n + H) / d - n / d := by
    rw [← Nat.card_Ioc]
    apply Finset.card_le_card_of_injOn (fun m => m / d)
    · intro m hm
      obtain ⟨hm, he⟩ := mem_filter.mp hm
      obtain ⟨h1,h2⟩ := mem_Ioc.mp hm
      apply mem_Ioc.mpr
      refine ⟨?_, Nat.div_le_div_right h2⟩
      rw [Nat.div_lt_iff_lt_mul hd, Nat.div_mul_cancel he]
      exact h1
    · intro m hm l hl hml
      change m / d = l / d at hml
      rw [← Nat.div_mul_cancel (show d ∣ m from (mem_filter.mp hm).2),
          ← Nat.div_mul_cancel (show d ∣ l from (mem_filter.mp hl).2), hml]
  have hdiv : n < (n / d + 1) * d :=
    (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have he : (n / d + hits n H r p) * d ≤ n + H :=
    (Nat.le_div_iff_mul_le hd).mp (by
      have := Nat.div_le_div_right (Nat.le_add_right n H) (c := d)
      omega)
  have hh : hits n H r p * d ≤ H + d := by nlinarith
  rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity : 0 < (p : ℝ)^r)]
  have he' : (hits n H r p : ℝ) * (p : ℝ)^r ≤ H + (p : ℝ)^r := by
    dsimp [d] at hh
    exact_mod_cast hh
  linarith

lemma prime_ge {n H p : ℕ} (hp : p ∈ primes n H) : 2 ≤ p :=
  (mem_filter.mp hp).2.two_le

lemma small_card {n H : ℕ} {T : ℝ} (ht : 0 ≤ T) :
    (((primes n H).filter (fun p : ℕ => (p : ℝ) ≤ T)).card : ℝ) ≤ T := by
  have sub : (primes n H).filter (fun p : ℕ => (p : ℝ) ≤ T) ⊆ Ioc 0 ⌊T⌋₊ := by
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    exact mem_Ioc.mpr ⟨(mem_filter.mp hp).2.pos, Nat.le_floor hp'⟩
  have h := Finset.card_le_card sub
  rw [Nat.card_Ioc, Nat.sub_zero] at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le ht)

/-- A telescoping bound, with no asymptotic prime counting input. -/
lemma sum_inverse_square {n H : ℕ} {S : Finset ℕ} (hs : S ⊆ primes n H) :
    ∑ p ∈ S, 1 / (p : ℝ)^2 ≤ 1 := by
  let f := fun i : ℕ => -(1 : ℝ) / ((i : ℝ)-1)
  have term (p : ℕ) (hp : 2 ≤ p) : 1 / (p : ℝ)^2 ≤ f (p+1) - f p := by
    have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have h1 : 0 < (p : ℝ)-1 := by linarith
    have h2 : (0 : ℝ) < p := by linarith
    simp only [f, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    field_simp
    linarith
  have sub : S ⊆ Ico 2 (n+H+2) := by
    intro p hp
    have := mem_Icc.mp (mem_filter.mp (hs hp)).1
    exact mem_Ico.mpr (by omega)
  calc
    _ ≤ ∑ p ∈ S, (f (p+1) - f p) := sum_le_sum fun p hp => term p (prime_ge (hs hp))
    _ ≤ ∑ p ∈ Ico 2 (n+H+2), (f (p+1) - f p) := by
      apply sum_le_sum_of_subset_of_nonneg sub
      intro i hi _
      exact le_trans (by positivity) (term i (mem_Ico.mp hi).1)
    _ = _ := Finset.sum_Ico_sub f (by omega : 2 ≤ n+H+2)
    _ ≤ 1 := by
      have h : 0 < ((n+H+2 : ℕ) : ℝ) - 1 := by push_cast; linarith
      have hf : f (n+H+2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) h.le
      have : f 2 = -1 := by norm_num [f]
      linarith

def tailPrimes (n H : ℕ) (T : ℝ) := (primes n H).filter fun p : ℕ => T < (p : ℝ)
def tailMass (n H r : ℕ) (T : ℝ) : ℝ :=
  ∑ p ∈ tailPrimes n H T, (hits n H r p : ℝ) * log (p : ℝ)

/-- The single-mark small-shift inequality needed for the exponent.
Use order r, T as cutoff and weight log(p)/T. This is a hypothesis.
The input includes the local comparison with the integrated pivots. -/
def SmallShiftTest : Prop := ∀ᶠ X : ℝ in atTop, ∀ n H : ℕ,
    (n : ℝ) + H ≤ X → 1 ≤ H → ∀ r : ℕ, r = 2 ∨ r = 4 →
    ∀ T : ℝ, 2 ≤ T → T ≤ 2 * X → H ≤ T ^ r →
    (((r : ℝ) * log T - log H) / 2) * (tailMass n H r T / T) ≤ 100 * log X

lemma inc_split {n H r : ℕ} {T κ : ℝ} (ht : 0 < T) (hk : 0 ≤ κ)
    (coef : ∀ p : ℕ, 2 ≤ p → 1 / (p : ℝ)^r ≤ κ * (1 / (p : ℝ)^2)) :
    inc n H r ≤ H * κ + T + ∑ p ∈ tailPrimes n H T, (hits n H r p : ℝ) := by
  let S := (primes n H).filter (fun p : ℕ => (p : ℝ) ≤ T)
  have hs : S ⊆ primes n H := filter_subset _ _
  have splitting : inc n H r = (∑ p ∈ S, (hits n H r p : ℝ)) +
        ∑ p ∈ tailPrimes n H T, (hits n H r p : ℝ) := by
    unfold inc tailPrimes
    simpa [S,not_le] using (sum_filter_add_sum_filter_not (primes n H)
      (fun p : ℕ => (p : ℝ) ≤ T) (fun p => (hits n H r p : ℝ))).symm
  rw [splitting]
  apply add_le_add_left
  calc
    _ ≤ ∑ p ∈ S, ((H : ℝ) * κ * (1 / (p : ℝ)^2) + 1) := by
      apply sum_le_sum
      intro p hp
      have h := prime_ge (hs hp)
      refine (hits_bound (by omega : 0 < p)).trans ?_
      have he := mul_le_mul_of_nonneg_left (coef p h) (Nat.cast_nonneg (α := ℝ) H)
      rw [← mul_div_assoc, mul_one, ← mul_assoc] at he
      exact add_le_add_left he _
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
      exact add_le_add (by simpa using
        mul_le_mul_of_nonneg_left (sum_inverse_square hs) (by positivity : 0 ≤ (H : ℝ)*κ))
        (small_card ht.le)

end Erdos945
