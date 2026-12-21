import Integration.Density

/-! Quantitative versions of both formulations of Erdős 945. -/
open OAI.NumberTheory.Beal.Spectral
open Real Filter
noncomputable section
namespace Erdos945

lemma sqrt_log_le {X : ℝ} (hx : 1 < log X) : √(log X) ≤ 2 * scale X := by
  have root : 0 < √(log X) := sqrt_pos.2 (by linarith)
  have root2 := sq_sqrt (by linarith : 0 ≤ log X)
  have hl : 2 * log √(log X) = log (log X) := by
    rw [Real.log_sqrt (by linarith : 0 ≤ log X)]
    ring
  unfold scale
  rw [← mul_div_assoc,le_div_iff₀ (log_pos hx),← hl]
  nlinarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos root) root.le]

theorem quadratic_of_spectral (hsi : SpectralInequality) :
    ∀ᶠ X : ℝ in atTop, (F X : ℝ) ≤ (660 * scale X)^2 := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 4,
    Real.tendsto_log_atTop.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1),
    eventually_ge_atTop (0:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop (4400^2)] with X hx hl hX hh
  obtain ⟨n,hn,hi⟩ := F_mem_runSet hX
  have hx' : 1 < log X := by linarith
  have hL := one_le_scale hx'
  have he := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) (F X))
  have bound : √(F X:ℝ) ≤ 660 * scale X := by
    rcases le_total (F X:ℝ) (log X) with h|h
    · exact (sqrt_le_sqrt h).trans (by linarith [sqrt_log_le hx'])
    have hs : 4400 ≤ √(log X) := by
      have := sqrt_le_sqrt hh
      rwa [sqrt_sq (by norm_num : (0:ℝ) ≤ 4400)] at this
    exact sqrt_run_bound hsi hx hl (by linarith [sqrt_log_le hx']) hn h hi
  exact he.ge.trans (pow_le_pow_left₀ (sqrt_nonneg _) bound 2)

lemma envelope {X : ℝ} (hx : 1 < log X) (hl : 1321 ≤ log (log X)) :
    (1321 * scale X)^2 ≤ (log X)^2 := by
  have hL := one_le_scale hx
  apply pow_le_pow_left₀ (by linarith)
  unfold scale
  rw [← mul_div_assoc, div_le_iff₀ (log_pos hx),mul_comm]
  exact mul_le_mul_of_nonneg_left hl (by linarith)

lemma explicit_polylog (hF : ∀ᶠ X : ℝ in atTop, (F X : ℝ) ≤ (660 * scale X)^2) :
    ∀ᶠ X : ℝ in atTop, (F X : ℝ) ≤ log X ^ (2:ℝ) := by
  filter_upwards [hF, Real.tendsto_log_atTop.eventually (eventually_gt_atTop 1),
    Real.tendsto_log_atTop.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1321)]
    with X h hx hl
  have := one_le_scale hx
  rw [Real.rpow_two]
  exact h.trans ((pow_le_pow_left₀ (by linarith : 0 ≤ 660 * scale X)
    (by linarith : 660 * scale X ≤ 1321 * scale X) 2).trans (envelope hx hl))

lemma explicit_pairs (hF : ∀ᶠ X : ℝ in atTop, (F X : ℝ) ≤ (660 * scale X)^2) :
    ∀ᶠ X : ℝ in atTop, ∃ a b : ℕ, a ≠ b ∧
      (a:ℝ) ∈ Set.Icc X (X + (1321 * scale X)^2) ∧
      (b:ℝ) ∈ Set.Icc X (X + (1321 * scale X)^2) ∧ τ a = τ b := by
  have hpow : Tendsto (fun X : ℝ => X ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [hpow.eventually hF,eventually_ge_atTop (2:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop 1),
    Real.tendsto_log_atTop.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1321)]
    with X hb hX hx hl
  have hL := one_le_scale hx
  have h₂ : log (X^2) = 2*log X := by rw [Real.log_pow]; norm_num
  have hll : log (log X) ≤ log (log (X^2)) :=
    log_le_log (by linarith) (by linarith)
  have hs : scale (X^2) ≤ 2 * scale X := by
    unfold scale
    rw [h₂,← mul_div_assoc]
    rw [h₂] at hll
    exact div_le_div_of_nonneg_left (by linarith) (by linarith) hll
  have hs' := one_le_scale (by linarith : 1 < log (X^2))
  let k := F (X^2) + 1
  have hk : (k : ℝ) ≤ (1321 * scale X)^2 := by
    have hu := pow_le_pow_left₀ (by linarith : 0 ≤ 660 * scale (X^2))
      (by linarith : 660 * scale (X^2) ≤ 1320 * scale X) 2
    unfold k
    push_cast
    nlinarith
  have hend : (⌊X⌋₊:ℝ) + k ≤ X^2 := by
    have he := pow_le_pow_left₀ (by linarith : 0 ≤ log X)
      (Real.log_le_sub_one_of_pos (by linarith : 0 < X)) 2
    linarith [envelope hx hl,Nat.floor_le (by linarith : 0 ≤ X)]
  obtain ⟨a,b,hab,ha,hb',ht⟩ := pair_of_long_block (show F (X^2) < k from Nat.lt_succ_self _) hend
  have lift (m : ℕ) (hm : m ∈ Set.Ioc ⌊X⌋₊ (⌊X⌋₊+k)) :
      (m:ℝ) ∈ Set.Icc X (X + (1321 * scale X)^2) := by
    have hlo : (⌊X⌋₊:ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hm.1
    have hhi : (m:ℝ) ≤ ⌊X⌋₊ + (k:ℝ) := by exact_mod_cast hm.2
    exact ⟨by linarith [Nat.lt_floor_add_one X],by linarith [Nat.floor_le (by linarith : 0 ≤ X)]⟩
  exact ⟨a,b,hab,lift _ ha,lift _ hb',ht⟩

end Erdos945
