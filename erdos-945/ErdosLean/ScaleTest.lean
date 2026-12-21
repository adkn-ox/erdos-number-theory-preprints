import ErdosLean.Labels

noncomputable section
namespace Erdos945
open Finset Real Filter

/-- The order-r test at T = 2 H^(1/r). -/
theorem incidence_of_test {X q κ : ℝ} {n H r : ℕ}
    (hx : 1 < log X) (hsize : 2 * scale X ≤ H) (hX : (H : ℝ) ≤ X)
    (hq : 1 ≤ q) (he : q^r = (H : ℝ)) (hr : r = 2 ∨ r = 4)
    (hk : 0 ≤ κ) (coef : ∀ p : ℕ, 2 ≤ p → 1 / (p : ℝ)^r ≤ κ * (1 / (p : ℝ)^2))
    (test : ∀ T : ℝ, 2 ≤ T → T ≤ 2 * X → H ≤ T ^ r →
      (((r : ℝ) * log T - log H) / 2) * (tailMass n H r T / T) ≤ 100 * log X) :
    inc n H r ≤ H * κ + 3202 * q * scale X := by
  have hq0 : 0 < q := by linarith
  have hden := log_pos hx
  have hlo : (1:ℝ) ≤ H := by linarith [one_le_scale hx]
  have hqH : q ≤ H := he ▸ (le_self_pow₀ hq (by omega : r ≠ 0))
  have hlog : log (log X) ≤ 2 * log H := by
    have root : 0 < √(log X) := sqrt_pos.2 (by linarith)
    have root2 := sq_sqrt (by linarith : 0 ≤ log X)
    have hl : 2 * log √(log X) = log (log X) := by
      conv => rhs; rw [← root2, log_pow]
      norm_num
    have hrx : √(log X) ≤ 2 * scale X := by
      unfold scale
      rw [← mul_div_assoc, le_div_iff₀ hden, ← hl]
      nlinarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos root) root.le]
    linarith [log_le_log root (hrx.trans hsize)]
  have he' : (r : ℝ) * log q = log H := by rw [← Real.log_pow, he]
  have hr' : (2 : ℝ) ≤ r ∧ (r : ℝ) ≤ 4 := by rcases hr with rfl|rfl <;> norm_num
  have ht : 0 < 2 * q := by positivity
  have htest := test (2*q) (by linarith) (by linarith)
    (he ▸ pow_le_pow_left₀ hq0.le (show q ≤ 2*q by linarith) r)
  have wt : (1/2:ℝ) ≤ ((r : ℝ) * log (2*q) - log H) / 2 := by
    rw [log_mul (by norm_num) hq0.ne', mul_add, he']
    nlinarith [log_two_gt_d9]
  have low : log (log X) ≤ 8 * log (2*q) := by
    have hl := Real.log_nonneg hq
    rw [log_mul (by norm_num) hq0.ne']
    nlinarith [log_two_gt_d9]
  let S := tailPrimes n H (2*q)
  let A := ∑ p ∈ S, (hits n H r p : ℝ)
  have hA : 0 ≤ A := by unfold A; positivity
  have total : A * log (log X) ≤ 8 * tailMass n H r (2*q) := by
    unfold A S tailMass
    rw [sum_mul, mul_sum]
    apply sum_le_sum
    intro p hp
    have ht' := (mem_filter.mp hp).2
    have h := log_le_log ht ht'.le
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hmass : 0 ≤ tailMass n H r (2*q) := by nlinarith [mul_nonneg hA hden.le]
  have hbound : A ≤ 3200 * q * scale X := by
    unfold scale
    rw [← mul_div_assoc, le_div_iff₀ hden]
    have w := (mul_le_mul_of_nonneg_right wt (div_nonneg hmass ht.le)).trans htest
    rw [← mul_div_assoc, div_le_iff₀ ht] at w
    linarith
  apply (inc_split ht hk coef).trans
  change _ + A ≤ _
  nlinarith [mul_le_mul_of_nonneg_left (one_le_scale hx) hq0.le]

/-- Consequences of the two single-mark tests on a common block. -/
theorem budgets (hs : SmallShiftTest) :
    ∀ᶠ X : ℝ in atTop, ∀ n H : ℕ, (n : ℝ) + H ≤ X → 2 * scale X ≤ H →
      ∀ u : ℝ, 1 ≤ u → u^4 = (H : ℝ) →
        inc n H 2 ≤ H + 3202 * u^2 * scale X ∧
        inc n H 4 ≤ (H : ℝ)/4 + 3202 * u * scale X := by
  filter_upwards [hs, Real.tendsto_log_atTop.eventually (eventually_gt_atTop 1)]
    with X ht hx
  intro n H hn hH u hu he
  have hsize : (1:ℝ) ≤ H := by linarith [one_le_scale hx]
  have ha := ht n H hn (by exact_mod_cast hsize)
  have hX : (H : ℝ) ≤ X := by linarith [Nat.cast_nonneg (α := ℝ) n]
  constructor
  · have eq : (u^2)^2 = (H : ℝ) := by rw [← pow_mul]; exact he
    simpa using incidence_of_test hx hH hX (one_le_pow₀ hu) eq (Or.inl rfl)
      (by norm_num : (0:ℝ) ≤ 1) (fun _ _ => by simp) (ha 2 (Or.inl rfl))
  · have coef : ∀ p : ℕ, 2 ≤ p → 1 / (p : ℝ)^4 ≤ (1/4) * (1 / (p : ℝ)^2) := by
      intro p hp
      have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
      have hp0 : (0:ℝ) < p := by linarith
      field_simp
      nlinarith
    linarith [incidence_of_test hx hH hX hu he (Or.inr rfl)
      (by norm_num : (0:ℝ) ≤ 1/4) coef (ha 4 (Or.inr rfl))]

end Erdos945
