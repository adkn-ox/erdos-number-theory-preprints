import Integration.Quadratic

/-! A sequence version of the uniform density bound, allowing arbitrary moving
blocks satisfying n+H ≤ X. -/

open OAI.NumberTheory.Beal.Spectral Real Filter
open scoped Topology
noncomputable section
namespace Erdos945

theorem vanishing_of_spectral (hsi : SpectralInequality) {α : Type*} {l : Filter α}
    (X : α → ℝ) (n H : α → ℕ) (hx : Tendsto X l atTop)
    (hn : ∀ᶠ i in l, (n i:ℝ)+H i ≤ X i)
    (hs : Tendsto (fun i => (H i:ℝ)/(scale (X i))^2) l atTop) :
    Tendsto (fun i => (distinct (n i) (H i):ℝ)/H i) l (𝓝 0) := by
  have ht := Real.tendsto_log_atTop.comp hx
  have hl := Real.tendsto_log_atTop.comp ht
  have hh : ∀ᶠ i in l, log (X i) ≤ H i := by
    filter_upwards [ht.eventually (eventually_gt_atTop 1), hs.eventually_ge_atTop 4] with i h h'
    change 1 < log (X i) at h
    have le := one_le_scale h
    rw [le_div_iff₀ (by nlinarith : 0 < (scale (X i))^2)] at h'
    have hsq := pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_log_le h) 2
    rw [sq_sqrt (by linarith : 0 ≤ log (X i))] at hsq
    linarith
  have hH : Tendsto (fun i => (H i:ℝ)) l atTop := tendsto_atTop_mono' l hh ht
  have hroot := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp hH
  have hbase := Real.tendsto_sqrt_atTop.comp hs
  have h₁ := tendsto_const_nhds (x:=(18:ℝ)) |>.div_atTop hroot
  have h₂ := tendsto_const_nhds (x:=(650:ℝ)) |>.div_atTop hbase
  have hz := h₁.add h₂
  rw [zero_add] at hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hz (.of_forall fun i => by positivity) ?_
  filter_upwards [hn, hh,ht.eventually_ge_atTop 4,hl.eventually_ge_atTop 1] with i hi h h' h''
  change 4 ≤ log (X i) at h'
  have he := relative_of_spectral hsi h' h'' hi h
  have hL : 0 < scale (X i) := by linarith [one_le_scale (by linarith : 1 < log (X i))]
  change _ ≤ 18 / (H i:ℝ)^((1:ℝ)/4) + 650 / √((H i:ℝ)/(scale (X i))^2)
  rw [Real.sqrt_div (by positivity),Real.sqrt_sq hL.le, div_div_eq_mul_div]
  exact he

end Erdos945
