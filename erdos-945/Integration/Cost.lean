import Integration.Metric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Quantitative control of the two archimedean terms. -/

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Spectral
open Real
noncomputable section
namespace Erdos945.Spectral

def cutoff (H : ℕ) := 16 * √(H:ℝ)

variable {n H j : ℕ} {X : ℝ}

lemma cutoff_ge (hH : 1 ≤ H) : 2 ≤ cutoff H := by
  have h : 1 ≤ √(H:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hH)
  unfold cutoff
  linarith

lemma log_cutoff (hH : 1 ≤ H) :
    log (cutoff H) = 4*log 2 + log H / 2 := by
  have hh : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hl : log 16 = 4 * log 2 := by
    rw [show (16:ℝ) = 2^4 by norm_num,Real.log_pow]; norm_num
  rw [cutoff, log_mul (by norm_num) (by positivity), hl, log_sqrt (by positivity)]

lemma diagonal_bounds (n : ℕ) (hH : 1 ≤ H) :
    let P := (n:ℝ)+H
    P^2 ≤ first n H ∧ first n H ≤ 4*P^2 ∧
    (P*H)^2 ≤ second n H ∧ second n H ≤ 4*(P*H)^2 := by
  intro P
  have hh : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hp : (n:ℝ) ≤ P := le_add_of_nonneg_right (by positivity)
  have he : 1 ≤ P := by unfold P; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hs : P ≤ P * H := le_mul_of_one_le_right (by linarith) hh
  have h₁ := one_le_pow₀ he (n:=2)
  have h₂ := pow_le_pow_left₀ (by linarith : 0 ≤ P) hs 2
  have h₃ := pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)) hp 2
  change P^2 ≤ 3+P^2 ∧ 3+P^2 ≤ _ ∧ (P*H)^2 ≤ 1+2*(n:ℝ)^2+(P*H)^2 ∧
    1+2*(n:ℝ)^2+(P*H)^2 ≤ _
  refine ⟨by linarith, by linarith, by linarith [sq_nonneg (n:ℝ)], by linarith⟩

lemma log_det (n : ℕ) (hH : 1 ≤ H) :
    log (first n H * second n H) ≤
      4*log 2 + 4*log ((n:ℝ)+H) + 2*log H := by
  obtain ⟨_,h₁,_,h₂⟩ := diagonal_bounds n hH
  have ha : 0 < first n H := by unfold first; positivity
  have hb : 0 < second n H := by unfold second; positivity
  have hh : 0 < (H:ℝ) := by exact_mod_cast (show 0 < H by omega)
  apply (log_le_log (mul_pos ha hb) (mul_le_mul h₁ h₂ hb.le (ha.le.trans h₁))).trans
  have he : log 4 = 2 * log 2 := by rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]; norm_num
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_mul (by positivity) hh.ne', he]
  norm_num
  linarith

lemma fee_bound (n : ℕ) (hH : 1 ≤ H) (hj : j ≤ H) :
    (flag (cutoff_ge hH) j).fee (gram (first n H) (second n H)) ≤ log (cutoff H) - 1 := by
  have ha : 0 < first n H := by unfold first; positivity
  have hb : 0 < second n H := by unfold second; positivity
  rw [fee _ _ ha hb,log_cutoff hH]
  let P := (n:ℝ)+H
  have hh : 0 < (H:ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hp : 0 < P := by unfold P; positivity
  obtain ⟨h₁,_,h₂,_⟩ := diagonal_bounds n hH
  have h₃ : (j:ℝ)^2 * (second n H)⁻¹ ≤ (P^2)⁻¹ := by
    rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hb (by positivity), one_mul, mul_comm]
    apply le_trans _ h₂
    rw [mul_pow]
    gcongr
  have he : (first n H)⁻¹ + (j:ℝ)^2 * (second n H)⁻¹ ≤ 2/(P^2) := by
    have := one_div_le_one_div_of_le (sq_pos_of_pos hp) h₁
    rw [one_div, one_div] at this
    rw [div_eq_mul_inv]
    linarith
  have hl := log_le_log (by positivity) he
  rw [log_div (by norm_num) (by positivity), log_pow] at hl
  norm_num at hl
  unfold P at hl
  linarith [log_det n hH, Real.log_two_gt_d9]

lemma theta_le {T : ℝ} (hT : 2 ≤ T) : theta (band hT) ≤ 1 + log T := by
  have hq : T / (T - 1) ≤ 2 := (div_le_iff₀ (by linarith : 0 < T-1)).mpr (by linarith)
  have hl : 0 ≤ log T := log_nonneg (by linarith)
  have he : 1 ≤ exp 1 := one_le_exp (by norm_num)
  have hb : 0 ≤ log (2 * π * exp 1) := log_nonneg (by nlinarith [Real.two_le_pi])
  unfold theta
  simp only [band,div_one]
  linarith [mul_le_mul_of_nonneg_right hq hl, Real.one_half_lt_eulerMascheroniConstant,
    log_nonneg (by linarith : 1 ≤ T - 1)]

lemma cost_bound (hx : 4 ≤ log X) (hn : (n:ℝ)+H ≤ X) (hH : 1 ≤ H) :
    (band (cutoff_ge hH)).width *
      (log (first n H * second n H)/2 + 2 * (band (cutoff_ge hH)).len +
      4 * theta (band (cutoff_ge hH))) ≤ 20 * log X := by
  have hh : 0 < (H:ℝ) := by exact_mod_cast (show 0 < H by omega)
  have ht := theta_le (cutoff_ge hH)
  rw [len]
  apply le_trans _ (mul_le_of_le_one_left (by linarith : 0 ≤ 20 * log X) (width (cutoff_ge hH)))
  apply mul_le_mul_of_nonneg_left _ (band _).width_pos.le
  have hl := log_le_log hh ((le_add_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) n)).trans hn)
  linarith [log_det n hH,log_cutoff hH,log_le_log (by positivity) hn, Real.log_two_lt_d9]

end Erdos945.Spectral
