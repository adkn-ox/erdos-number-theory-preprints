import Integration.Quadratic

open Filter Real
noncomputable section
namespace Erdos945

theorem pair_square (hF : ∀ᶠ X : ℝ in atTop, (F X : ℝ) ≤ (660 * scale X)^2) :
    ∀ᶠ X : ℝ in atTop, ∃ a b : ℕ, a ≠ b ∧
      (a:ℝ) ∈ Set.Icc X (X + log X ^ (2:ℝ)) ∧
      (b:ℝ) ∈ Set.Icc X (X + log X ^ (2:ℝ)) ∧ τ a = τ b := by
  filter_upwards [explicit_pairs hF,
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop 1),
    Real.tendsto_log_atTop.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1321)]
    with X h hx hl
  obtain ⟨a,b,hab,ha,hb,ht⟩ := h
  have he := envelope hx hl
  rw [Real.rpow_two]
  exact ⟨a,b,hab,⟨ha.1,by linarith [ha.2]⟩,⟨hb.1,by linarith [hb.2]⟩,ht⟩

/-- A relative bound that tends to zero as log log X grows. -/
theorem little_o (hF : ∀ᶠ X : ℝ in atTop, (F X : ℝ) ≤ (660 * scale X)^2) :
    (fun X : ℝ => (F X:ℝ)) =o[atTop] (fun X : ℝ => (log X)^2) := by
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  filter_upwards [hF, Real.tendsto_log_atTop.eventually (eventually_gt_atTop 1),
    Real.tendsto_log_atTop.eventually
      (Real.tendsto_log_atTop.eventually_ge_atTop (660 / √ε))]
      with X hf hx hl
  simp only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (sq_nonneg (log X))]
  have he : 660 * scale X ≤ √ε * log X := by
    unfold scale
    rw [← mul_div_assoc,div_le_iff₀ (log_pos hx)]
    rw [div_le_iff₀ (sqrt_pos.mpr hε)] at hl
    nlinarith [mul_le_mul_of_nonneg_right hl (by linarith : 0 ≤ log X)]
  refine hf.trans ((pow_le_pow_left₀ (by linarith [one_le_scale hx]) he 2).trans_eq ?_)
  rw [mul_pow,sq_sqrt hε.le]

end Erdos945
