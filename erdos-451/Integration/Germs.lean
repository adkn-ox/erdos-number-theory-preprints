import Integration.Charts
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations

/-! A generic sequence of integer vectors generates a rational function field in
the ultraproduct. Every element has height bounded by a constant times the scale. -/

open Filter MvPolynomial OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section
namespace Erdos451.Shear

variable {S : Type} {m : ℕ} (u : Ultrafilter S)
local notation "G" => Germ (u : Filter S) ℚ

lemma constant (q : ℚ) : algebraMap ℚ G q = (↑(fun _ : S => q) : G) := by
  let f : ℚ →+* G := {
    toFun := fun r => ↑(fun _ : S => r)
    map_one' := rfl
    map_zero' := rfl
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => rfl }
  exact DFunLike.congr_fun (Subsingleton.elim (algebraMap ℚ G) f) q

def rat (v : Fin m → ℤ) := fun i => (v i : ℚ)

def coords (v : S → Fin m → ℤ) (i : Fin m) : G := ↑(fun s => rat (v s) i)

lemma poly (v : S → Fin m → ℤ) (P : MvPolynomial (Fin m) ℚ) :
    aeval (coords u v) P = (↑(fun s => eval (rat (v s)) P) : G) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, eval_C, constant u]
  | add p q hp hq => simp only [map_add, hp, hq]; rfl
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_X]; rfl

lemma independent (v : S → Fin m → ℤ)
    (gen : ∀ P : MvPolynomial (Fin m) ℚ, P ≠ 0 → ∀ᶠ s in (u : Filter S), Outside P (v s)) :
    AlgebraicIndependent ℚ (coords u v) := by
  rw [algebraicIndependent_iff]
  intro P he
  rw [poly, ← Germ.coe_zero] at he
  by_contra hp
  obtain ⟨s, hs, hne⟩ := ((Germ.coe_eq.mp he).and (gen _ hp)).exists
  exact hne hs

def small (H : S → ℝ) (z : G) : Prop :=
  ∃ w : S → ℚ, z = (↑w : G) ∧ ∃ C : ℝ, ∀ᶠ s in (u : Filter S), height (w s) ≤ C * H s

lemma bounded {H : S → ℝ} (hH : Tendsto H (u : Filter S) atTop)
    (v : S → Fin m → ℤ) (box : ∀ s i, |(v s i : ℝ)| ≤ Real.exp (H s))
    (z : G) (hz : z ∈ IntermediateField.adjoin ℚ (Set.range (coords u v))) :
    small u H z := by
  have large := hH.eventually (eventually_ge_atTop 1)
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    refine ⟨fun s => (v s i : ℚ), rfl, 1, ?_⟩
    filter_upwards [large] with s hs
    rw [height_intCast, one_mul, Real.log_le_iff_le_exp (by positivity), Int.norm_eq_abs]
    exact max_le (Real.one_le_exp (by linarith)) (box _ _)
  | algebraMap q =>
    refine ⟨fun _ => q, constant u _, height q, ?_⟩
    filter_upwards [large] with s hs
    exact le_mul_of_one_le_right (height_nonneg _) hs
  | add x y _ _ hx hy =>
    obtain ⟨a,rfl,C,hc⟩ := hx
    obtain ⟨b,rfl,D,hd⟩ := hy
    refine ⟨a+b, rfl, Real.log 2+C+D, ?_⟩
    filter_upwards [large,hc,hd] with s hs h₁ h₂
    exact (height_add_le (a s) (b s)).trans (by
      linarith [le_mul_of_one_le_right (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)) hs])
  | inv x _ hx =>
    obtain ⟨a,rfl,C,hc⟩ := hx
    exact ⟨a⁻¹, rfl, C, by simpa using hc⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a,rfl,C,hc⟩ := hx
    obtain ⟨b,rfl,D,hd⟩ := hy
    refine ⟨a*b, rfl, C+D, ?_⟩
    filter_upwards [hc,hd] with s h₁ h₂
    exact (height_mul_le (a s) (b s)).trans (by linarith)

attribute [local instance high] IntermediateField.algebra'

lemma generators {E : Type} [Field E] [Algebra ℚ E] (x : Fin m → E) :
    let F := IntermediateField.adjoin ℚ (Set.range x)
    let y : Fin m → F := fun i => ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩⟩
    IntermediateField.adjoin ℚ (Set.range y) = ⊤ := by
  intro F y
  let L := IntermediateField.adjoin ℚ (Set.range y)
  have h : F ≤ L.map F.val := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro z ⟨i,rfl⟩
    exact ⟨y i, IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩, rfl⟩
  apply top_unique
  intro z _
  obtain ⟨w, hw, he⟩ := h z.property
  have : w = z := Subtype.ext he
  exact this ▸ hw

lemma eval_out (x : Fin m → G) (w : S → Fin m → ℚ)
    (hx : ∀ i, x i = ↑(fun s => w s i)) (a : Chart m) (i : Fin m) :
    out a x i = ↑(fun s => out a (w s) i) := by
  unfold out
  rw [hx, hx, constant, show algebraMap ℚ ℚ = RingHom.id ℚ from Subsingleton.elim _ _, RingHom.id_apply]
  rfl

lemma eval_jac (x : Fin m → G) (w : S → Fin m → ℚ)
    (hx : ∀ i, x i = ↑(fun s => w s i)) :
    jac x = ↑(fun s => jac (w s)) := by
  have hh (t : Finset (Fin m)) :
      ∏ i ∈ t, x i = (↑(fun s => ∏ i ∈ t, w s i) : G) := by
    induction t using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; rfl
    | insert i t hi ih =>
      simp only [Finset.prod_insert hi, ih, hx i]
      rfl
  unfold jac
  rw [hh]
  rfl

end Erdos451.Shear
