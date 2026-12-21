import Integration.Uniform
import OAI.NumberTheory.Transcendence.Arith.Place.Value

/-! Local estimates for logarithmic Jacobians of shears over the rationals. -/

open Finset Real OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry.Boundary
open scoped Classical
noncomputable section
namespace Erdos451.Shear

variable {m B : ℕ} (w : FinPlace ℚ)

lemma log_gain (v : Place ℚ) (y : Fin m → ℚ) (hy : ∀ i, y i ≠ 0) :
    gain v y = (∑ i, - log (v.abv (y i))) - charge v y := by
  rw [gain, jac, map_inv₀, log_inv, map_prod, log_prod, sum_neg_distrib]
  exact fun i _ => (v.abv.pos (hy i)).ne'

lemma integral (n : ℤ) : w.abv n ≤ 1 := by
  simpa using w.abv_le_one (n : NumberField.RingOfIntegers ℚ)

lemma unit_iff (n : ℤ) : w.abv n = 1 ↔ ¬ (w.resPrime.val : ℤ) ∣ n := by
  simpa using
    ((w.abv_eq_one_iff (n : NumberField.RingOfIntegers ℚ)).trans (w.intCast_mem n).not)

lemma discount {n : ℤ} (h : (w.resPrime.val : ℤ) ∣ n) :
    w.abv n ≤ (w.resPrime.val : ℝ)⁻¹ := by
  obtain ⟨k,rfl⟩ := h
  rw [Int.cast_mul, Int.cast_natCast, map_mul, w.abv_resPrime]
  exact mul_le_of_le_one_right (by positivity) (integral w k)

lemma log_discount {q : ℚ} (hq : q ≠ 0) (h : w.abv q ≤ (w.resPrime.val : ℝ)⁻¹) :
    log w.resPrime.val ≤ -log (w.abv q) := by
  have he := log_le_log (w.abv.pos hq) h
  rw [log_inv] at he
  linarith

lemma ordinary (v : Fin m → ℤ) (hv : ∀ i, rat v i ≠ 0) :
    0 ≤ gain (.fin w) (rat v) := by
  rw [log_gain _ _ hv, Place.abv_fin]
  have h (i : Fin m) (_ : i ∈ (univ : Finset (Fin m))) : 0 ≤ -log (w.abv (rat v i)) :=
    neg_nonneg.mpr (log_nonpos (w.abv.nonneg _) (integral w _))
  simp only [charge]
  split
  · rw [sub_zero]
    exact sum_nonneg h
  · rename_i hn
    push Not at hn
    obtain ⟨i,hi⟩ := hn
    exact sub_nonneg.mpr ((log_discount w (hv i)
      (discount w (not_not.mp (mt (unit_iff w (v i)).mpr hi)))).trans
        (single_le_sum h (mem_univ i)))

lemma special {y : Fin m → ℚ} (hy : ∀ i, y i ≠ 0) (j : Fin m) (hj : w.abv (y j) ≤ 1)
    (ht : ∀ i, i ≠ j → w.abv (y i) ≤ (w.resPrime.val : ℝ)⁻¹) :
    ((m:ℝ) - 2) * log w.resPrime.val ≤ gain (.fin w) y := by
  rw [log_gain _ _ hy, Place.abv_fin, ← add_sum_erase _ _ (mem_univ j)]
  have he : ∑ _i ∈ univ.erase j, log w.resPrime.val ≤
      ∑ i ∈ univ.erase j, - log (w.abv (y i)) :=
    sum_le_sum fun i hi => log_discount w (hy i) (ht i (mem_erase.mp hi).1)
  have hm : 1 ≤ m := Nat.succ_le_of_lt (Fin.pos j)
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ j), card_univ,
    Fintype.card_fin, Nat.cast_sub hm, Nat.cast_one] at he
  have hn := log_nonpos (w.abv.nonneg _) hj
  have hc : charge (.fin w) y ≤ log w.resPrime.val := by
    simp only [charge]
    split
    · exact log_nonneg (by exact_mod_cast w.resPrime.property.one_le)
    · exact le_rfl
  linarith

lemma arch (w' : NumberField.InfinitePlace ℚ) {v : Fin m → ℤ} (hv : ∀ i, rat v i ≠ 0)
    {H : ℝ} (box : ∀ i, |(v i : ℝ)| ≤ Real.exp H) :
    -(m:ℝ) * H ≤ gain (.inf w') (rat v) := by
  rw [log_gain _ _ hv]
  have he : ∑ i : Fin m, log ((Place.inf w').abv (rat v i)) ≤ ∑ _i : Fin m, H := by
    apply sum_le_sum
    intro i _
    apply (Real.log_le_iff_le_exp ((Place.inf w').abv.pos (hv i))).mpr
    change w' ((v i : ℤ) : ℚ) ≤ _
    rw [w'.map_intCast, Int.norm_eq_abs]
    exact box i
  simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] at he
  simp only [sum_neg_distrib, charge]
  linarith

end Erdos451.Shear
