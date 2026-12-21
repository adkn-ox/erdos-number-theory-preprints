import Integration.Alignment

/-! Sum the local gains and deduce the integer inequality without a geometric
model assumption. The single exceptional polynomial is independent of S. -/

open Finset Filter Real OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry.Boundary
open scoped Classical
noncomputable section
namespace Erdos451.Shear

variable {m B : ℕ}

lemma finite_gain {A : Type} [Fintype A] (y : A → Fin m → ℚ) (hy : ∀ a i, y a i ≠ 0)
    (c : Place ℚ → A) :
    Function.HasFiniteSupport (fun w : Place ℚ => gain w (y (c w))) := by
  have he : ∀ᶠ w : Place ℚ in cofinite, ∀ a i, w.abv (y a i) = 1 :=
    eventually_all.mpr fun a => eventually_all.mpr fun i => Place.eventually_one (hy a i)
  have hz : ∀ᶠ w : Place ℚ in cofinite, gain w (y (c w)) = 0 := by
    filter_upwards [he] with w hw
    rw [log_gain _ _ (hy _)]
    simp only [hw, log_one, neg_zero, sum_const_zero, zero_sub, neg_eq_zero]
    cases w with
    | inf v => rfl
    | fin v =>
      simp only [charge]
      exact ite_eq_left (hw _)
  exact eventually_cofinite.mp hz

def infinity : Place ℚ := .inf Classical.ofNonempty

lemma sum_places (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime)
    (f : Place ℚ → ℝ) (hf : Function.HasFiniteSupport f)
    (h₀ : ∀ w : FinPlace ℚ, 0 ≤ f (.fin w))
    (h : ∀ w : FinPlace ℚ, w.resPrime.val ∈ S →
      ((m:ℝ) - 2) * log w.resPrime.val ≤ f (.fin w)) :
    f infinity + ((m:ℝ) - 2) * mass S ≤ ∑ᶠ w, f w := by
  have hv (p : ℕ) : ∃ w : FinPlace ℚ, p ∈ S → w.resPrime.val = p := by
    by_cases hps : p ∈ S
    · have : Fact p.Prime := ⟨hp p hps⟩
      let w : PPlace ℚ p := Classical.ofNonempty
      exact ⟨w.val, fun _ => w.property⟩
    · let w : PPlace ℚ 2 := Classical.ofNonempty
      exact ⟨w.val, fun h => (hps h).elim⟩
  choose v hv using hv
  let e (p : ℕ) : Place ℚ := .fin (v p)
  let T := insert infinity (hf.toFinset ∪ S.image e)
  have hin : infinity ∈ T := mem_insert_self _ _
  rw [finsum_eq_sum_of_support_subset f (s:=T) (by
        intro w hw
        exact mem_insert_of_mem (mem_union_left _ (hf.mem_toFinset.mpr hw))),
      ← add_sum_erase T f hin, mass, mul_sum]
  apply add_le_add_right
  apply sum_le_sum_of_injOn e
  · intro p hp' q hq he
    exact (hv p hp').symm.trans ((congrArg (fun w : FinPlace ℚ => w.resPrime.val)
      (Place.fin.inj he)).trans (hv q hq))
  · intro w hw
    refine mem_erase.mpr ⟨?_, mem_insert_of_mem (mem_union_right _ hw)⟩
    obtain ⟨p,_,rfl⟩ := mem_image.mp hw
    simp [e,infinity]
  · intro p hps
    have hh := h (v p) (by rw [hv p hps]; exact hps)
    rwa [hv p hps] at hh
  · intro w hw _
    cases w with
    | fin v => exact h₀ v
    | inf v => exact ((mem_erase.mp hw).1 (congrArg Place.inf (Subsingleton.elim _ _))).elim

lemma good_bound {v : Fin m → ℤ} {H : ℝ} (hm : 3 ≤ m)
    (g : Good (shear (m:=m) (B:=B)) v H) (box : ∀ i, |(v i : ℝ)| ≤ Real.exp H)
    (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime) (ha : ∀ p ∈ S, Aligned B p v) :
    ((m:ℝ) - 2) * mass S ≤ (m + 1 : ℝ) * H := by
  let j : Fin m := ⟨0, by omega⟩
  let d := baseChoice j B
  have hn : ∀ i, rat v i ≠ 0 := by simpa [d,base] using g.1 d
  let y (t : Choice m B) := out (shear t) (rat v)
  have sel (w : FinPlace ℚ) : ∃ t : Choice m B,
      0 ≤ gain (.fin w) (y t) ∧ (w.resPrime.val ∈ S →
        ((m:ℝ)-2) * log w.resPrime.val ≤ gain (.fin w) (y t)) := by
    by_cases hs : w.resPrime.val ∈ S
    · obtain ⟨t,ht⟩ := aligned_gain w j v (ha _ hs) g.1
      have h₂ : (2:ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
      exact ⟨t, (mul_nonneg (sub_nonneg.mpr h₂)
        (log_nonneg (by exact_mod_cast w.resPrime.property.one_le))).trans ht, fun _ => ht⟩
    · refine ⟨d, ?_, fun h => (hs h).elim⟩
      simpa [y,d,base] using ordinary w v hn
  choose b hb using sel
  let c : Place ℚ → Choice m B := fun w => match w with
    | .fin u => b u
    | .inf _ => d
  let f (w : Place ℚ) := gain w (y (c w))
  have hs := (sum_places S hp f (finite_gain y g.1 c)
    (fun w => (hb w).1) (fun w => (hb w).2)).trans (g.2 c)
  have ha' : -(m:ℝ) * H ≤ f infinity := by
    change -(m:ℝ) * H ≤ gain (.inf Classical.ofNonempty) (out (shear (baseChoice j B)) (rat v))
    rw [base]
    exact arch _ hn box
  linarith

theorem gcd_from_jacobian (h : RationalLogJacobianBound) : GcdBound := by
  intro m hm B
  let j : Fin m := ⟨0,by omega⟩
  let : Nonempty (Choice m B) := ⟨baseChoice j B⟩
  obtain ⟨P,hP,N,hn⟩ := uniform (shear (m:=m) (B:=B)) h
  refine ⟨P,hP,(m + 1 : ℝ) * N,?_⟩
  intro v hv H box S hp ha
  have bx : ∀ i, |(v i : ℝ)| ≤ Real.exp (max (N:ℝ) H) :=
    fun i => (box i).trans (exp_le_exp.mpr (le_max_right _ _))
  have good := hn v hv _ (le_max_left _ _) bx
  have hj : (v j : ℚ) ≠ 0 := by
    simpa [base, rat] using good.1 (baseChoice j B) j
  have h₀ : 0 ≤ H := by
    apply one_le_exp_iff.mp
    refine le_trans ?_ (box j)
    exact_mod_cast (Int.one_le_abs (show v j ≠ 0 by exact_mod_cast hj))
  apply (good_bound hm good bx S hp ha).trans
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith [(Nat.cast_nonneg (α:=ℝ) N)]))
    (by positivity)

end Erdos451.Shear
