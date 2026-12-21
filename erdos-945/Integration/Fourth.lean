import Integration.Beal

/-! Supplemental conditional result. Only the fourth-power tail at one cutoff
remains an assumption. No declaration in Integration.Beal depends on this file. -/
noncomputable section
namespace Erdos945
open Real Filter Finset

/-- A single order-four estimate in the range left by the two-slot theorem.
This is the only hypothesis of fourth_root_bound. -/
def FourthPowerTest : Prop := ∀ᶠ X : ℝ in atTop, ∀ n H : ℕ,
    (n:ℝ) + H ≤ X → log X ≤ H → (H:ℝ) ≤ (660*scale X)^2 →
    ∀ u : ℝ, 1 ≤ u → u^4 = (H:ℝ) →
      tailMass n H 4 (2*u) ≤ 160*u*log X

lemma fourth_of_small_shift (htest : SmallShiftTest) : FourthPowerTest := by
  filter_upwards [htest,Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with X ht hx
  intro n H hn hs _ u hu he
  have hh : 1 ≤ H := by exact_mod_cast (show (1:ℝ) ≤ H by linarith)
  have he' : u ≤ H := he ▸ le_self_pow₀ hu (by decide : (4:ℕ) ≠ 0)
  have hp : 0 < u := by linarith
  have t := ht n H hn hh 4 (Or.inr rfl) (2*u) (by linarith)
    (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    (he ▸ pow_le_pow_left₀ hp.le (by linarith : u ≤ 2*u) _)
  rw [← he,log_pow,log_mul (by norm_num) hp.ne'] at t
  norm_num at t
  have hmass : 0 ≤ tailMass n H 4 (2*u) := by
    refine sum_nonneg fun p h => mul_nonneg (by positivity) (log_nonneg ?_)
    linarith [(mem_filter.mp h).2]
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < 2*u)] at t
  have he'' := mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le hmass
  linarith [mul_nonneg hp.le (show 0 ≤ log X by linarith)]

lemma fourth_inc {X u : ℝ} {n H : ℕ} (hx : 4 ≤ log X) (hs : log X ≤ H)
    (hu : 1 ≤ u) (he : u^4 = (H:ℝ))
    (ht : tailMass n H 4 (2*u) ≤ 160*u*log X) :
    inc n H 4 ≤ (H:ℝ)/4 + 642*u*scale X := by
  have hc : ∀ p : ℕ, 2 ≤ p → 1/(p:ℝ)^4 ≤ (1/4) * (1/(p:ℝ)^2) := by
    intro p hp
    have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
    have hp0 : (0:ℝ) < p := by linarith
    field_simp
    nlinarith
  have hp : 0 < u := by linarith
  have hd := log_pos (by linarith : 1 < log X)
  have ht' : ∑ p ∈ tailPrimes n H (2*u), (hits n H 4 p:ℝ) ≤ 640*u*scale X := by
    unfold scale
    rw [← mul_div_assoc,le_div_iff₀ hd,sum_mul]
    apply le_trans (b:=4*tailMass n H 4 (2*u)) _ (by linarith)
    unfold tailMass
    rw [mul_sum]
    apply sum_le_sum
    intro p h
    have hl := log_le_log (by linarith : 0 < log X) hs
    rw [← he,log_pow] at hl
    norm_num at hl
    have hlog := log_le_log hp (show u ≤ (p:ℝ) by linarith [(mem_filter.mp h).2])
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  apply (inc_split (show 0 < 2*u by positivity) (by norm_num : (0:ℝ) ≤ 1/4) hc).trans
  linarith [le_mul_of_one_le_right hp.le (one_le_scale (by linarith : 1 < log X))]

lemma fourth_compare {u X : ℝ} {H : ℕ} (hu : 0 < u)
    (he : u^4 = (H:ℝ)) (h : u^3 ≤ 1800*scale X) :
    (H:ℝ) ≤ (1800*scale X)^((4:ℝ)/3) := by
  have ht := Real.rpow_le_rpow (by positivity) h (by norm_num : (0:ℝ) ≤ 4/3)
  rw [← Real.rpow_natCast_mul hu.le] at ht
  norm_num at ht
  simpa [he] using ht

theorem fourth_root_bound (test : FourthPowerTest) :
    ∀ᶠ X : ℝ in atTop, (F X:ℝ) ≤ (1800 * scale X)^((4:ℝ)/3) := by
  filter_upwards [test,quadratic_bound,Real.tendsto_log_atTop.eventually_ge_atTop (100^4),
    Real.tendsto_log_atTop.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1),
    eventually_ge_atTop (0:ℝ)] with X ht hF hx hl hX
  have h₄ : 4 ≤ log X := by linarith
  obtain ⟨n,hn,hi⟩ := F_mem_runSet hX
  have h₁ : 1 < log X := by linarith
  rcases le_total (F X:ℝ) (log X) with h|h
  · let t := (log X)^((1:ℝ)/4)
    have htp : 0 < t := by unfold t; exact Real.rpow_pos_of_pos (by linarith) _
    have he : t^4 = log X := by
      unfold t
      rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ log X)]
      norm_num
    have hlog : log (log X) ≤ 4*t := by
      rw [← he,log_pow]
      norm_num
      linarith [log_le_sub_one_of_pos htp]
    have hb : t^3 ≤ 1800 * scale X := by
      unfold scale
      rw [← mul_div_assoc,le_div_iff₀ (log_pos h₁)]
      linarith [mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ t^3)]
    have hu := Real.rpow_le_rpow (by positivity) hb (by norm_num : (0:ℝ) ≤ 4/3)
    rw [← Real.rpow_natCast_mul htp.le] at hu
    norm_num at hu
    exact h.trans (by simpa [he] using hu)
  let H := F X
  let u := (H:ℝ)^((1:ℝ)/4)
  have he : u^4 = (H:ℝ) := (fourth_root (by linarith : (1:ℝ) ≤ F X)).2
  have hu : 100 ≤ u := by
    have h₀ : 0 ≤ u := Real.rpow_nonneg (Nat.cast_nonneg _) _
    by_contra! hlt
    have := pow_lt_pow_left₀ hlt h₀ (by decide : (4:ℕ) ≠ 0)
    change log X ≤ (H:ℝ) at h
    linarith
  have h₂ := Spectral.two_slot_inc OAI.NumberTheory.Beal.Spectral.inequality h₄ hl hn h le_rfl
    (by norm_num : (0:ℝ) ≤ 1) (fun _ _ => by simp)
  have hroot : √(F X:ℝ) = u^2 := by
    change √(H:ℝ) = _
    rw [← he,show (4:ℕ) = 2*2 by decide,pow_mul,sqrt_sq (sq_nonneg _)]
  rw [hroot] at h₂
  have hb := fourth_inc h₄ h (by linarith : 1 ≤ u) he (ht n H hn h hF u (by linarith) he)
  have hd := packing h₁ hn (by linarith : 1 ≤ u)
  rw [whole_block hi] at hd
  have hup : 0 < u := by linarith
  apply fourth_compare hup he
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hup)
  change u^4 = (F X:ℝ) at he
  nlinarith [mul_le_mul_of_nonneg_left hb hup.le,
    mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) (F X)),
    mul_le_mul_of_nonneg_right he.le hup.le, mul_le_mul_of_nonneg_left
      (show 0 ≤ scale X by linarith [one_le_scale h₁]) (sq_nonneg u)]

end Erdos945
