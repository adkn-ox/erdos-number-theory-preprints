import Integration.Fourth
import Mathlib.Analysis.MeanInequalitiesPow

/-! The finite threshold, the prime-power estimate and the conditional
interval consequence for runs of distinct divisor counts. -/
namespace Erdos945
open Real Filter Finset

/-- Count prime powers above the square cutoff, for every order at least 2. -/
theorem large_prime_powers {n H r : ℕ} {X : ℝ} (hx : 4 ≤ log X)
    (hl : 1 ≤ log (log X)) (hn : (n:ℝ)+H ≤ X) (hs : log X ≤ H) (hr : 2 ≤ r) :
    ∑ p ∈ tailPrimes n H (16 * √(H:ℝ)), (hits n H r p:ℝ) ≤
      640 * √(H:ℝ) * scale X :=
  Spectral.tail_count OAI.NumberTheory.Beal.Spectral.inequality hx hl hn hs hr

/-- An explicit range in the quadratic theorem. -/
theorem finite_run_bound {X : ℝ} (hX : 0 < X) (hh : 4400^2 ≤ log X) :
    (F X : ℝ) ≤ (660 * scale X)^2 := by
  have hx : 4 ≤ log X := by linarith
  have hl : 1 ≤ log (log X) := by
    have e := log_le_log (by norm_num : (0:ℝ) < 4) hx
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow] at e
    norm_num at e
    linarith [Real.log_two_gt_d9]
  obtain ⟨n,hn,hi⟩ := F_mem_runSet hX.le
  have hx' : 1 < log X := by linarith
  have hL := one_le_scale hx'
  have bound : √(F X:ℝ) ≤ 660 * scale X := by
    rcases le_total (F X:ℝ) (log X) with h|h
    · exact (sqrt_le_sqrt h).trans (by linarith [sqrt_log_le hx'])
    have hs : 4400 ≤ √(log X) := by
      have := sqrt_le_sqrt hh
      rwa [sqrt_sq (by norm_num : (0:ℝ) ≤ 4400)] at this
    exact sqrt_run_bound OAI.NumberTheory.Beal.Spectral.inequality hx hl
      (by linarith [sqrt_log_le hx']) hn h hi
  exact (Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) (F X))).ge.trans
    (pow_le_pow_left₀ (sqrt_nonneg _) bound 2)

/-- A pair of equal divisor counts under the same fourth-power hypothesis
as the sharper run bound. The interval lies inside the bare log power. -/
theorem fourth_root_pairs (test : FourthPowerTest) :
    ∀ᶠ x : ℝ in atTop, ∃ a b : ℕ, a ≠ b ∧
      (a:ℝ) ∈ Set.Icc x (x + (3601 * scale x)^((4:ℝ)/3)) ∧
      (b:ℝ) ∈ Set.Icc x (x + (3601 * scale x)^((4:ℝ)/3)) ∧ τ a = τ b ∧
      (3601 * scale x)^((4:ℝ)/3) ≤ (log x)^((4:ℝ)/3) := by
  have hpow : Tendsto (fun X : ℝ => X ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [hpow.eventually (fourth_root_bound test),eventually_ge_atTop (2:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop 1),
    Real.tendsto_log_atTop.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 3601)]
    with x hb hx hlog hll
  have hL := one_le_scale hlog
  have h₂ : log (x^2) = 2 * log x := by rw [Real.log_pow]; norm_num
  have hd : log (log x) ≤ log (log (x^2)) :=
    log_le_log (by linarith) (by linarith)
  have hs : scale (x^2) ≤ 2 * scale x := by
    unfold scale
    rw [h₂,← mul_div_assoc]
    rw [h₂] at hd
    exact div_le_div_of_nonneg_left (by linarith) (by linarith) hd
  have hs' := one_le_scale (by linarith : 1 < log (x^2))
  have env : (3601 * scale x)^((4:ℝ)/3) ≤ (log x)^((4:ℝ)/3) := by
    apply Real.rpow_le_rpow (by linarith) _ (by norm_num)
    unfold scale
    rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < log (log x)),mul_comm]
    exact mul_le_mul_of_nonneg_left hll (by linarith)
  let k := F (x^2) + 1
  have hk : (k:ℝ) ≤ (3601 * scale x)^((4:ℝ)/3) := by
    have h := Real.add_rpow_le_rpow_add (by linarith : 0 ≤ 1800 * scale (x^2))
      (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (1:ℝ) ≤ 4/3)
    rw [Real.one_rpow] at h
    unfold k
    push_cast
    exact (add_le_add_left hb _).trans (h.trans
      (Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)))
  have hend : (⌊x⌋₊:ℝ) + k ≤ x^2 := by
    have he := pow_le_pow_left₀ (by linarith : 0 ≤ log x)
      (Real.log_le_sub_one_of_pos (by linarith : 0 < x)) 2
    have he' := Real.rpow_le_rpow_of_exponent_le hlog.le (by norm_num : (4:ℝ)/3 ≤ 2)
    rw [Real.rpow_two] at he'
    linarith [Nat.floor_le (by linarith : 0 ≤ x)]
  obtain ⟨a,b,hab,ha,hb',ht⟩ := pair_of_long_block (show F (x^2) < k from Nat.lt_succ_self _) hend
  have lift (m : ℕ) (hm : m ∈ Set.Ioc ⌊x⌋₊ (⌊x⌋₊+k)) :
      (m:ℝ) ∈ Set.Icc x (x + (3601 * scale x)^((4:ℝ)/3)) := by
    have hlo : (⌊x⌋₊:ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hm.1
    have hhi : (m:ℝ) ≤ ⌊x⌋₊ + (k:ℝ) := by exact_mod_cast hm.2
    exact ⟨by linarith [Nat.lt_floor_add_one x],by linarith [Nat.floor_le (by linarith : 0 ≤ x)]⟩
  exact ⟨a,b,hab,lift _ ha,lift _ hb',ht,env⟩

end Erdos945
