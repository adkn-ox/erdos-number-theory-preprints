import Integration.PrimeCost

/-! From the two-slot inequality to a bound for distinct divisor counts. -/

open OAI.NumberTheory.Beal.Spectral
open Real Finset Filter
open scoped Classical
noncomputable section
namespace Erdos945.Spectral

variable {n H r : ℕ} {X : ℝ}

/-- Select only primes that actually contribute. -/
def active (n H r : ℕ) := (tailPrimes n H (cutoff H)).filter (fun p => 0 < hits n H r p)

lemma at_most_one (hr : 2 ≤ r) {p : ℕ}
    (hp : p ∈ tailPrimes n H (cutoff H)) : hits n H r p ≤ 1 := by
  obtain ⟨hb,hl⟩ := mem_filter.mp hp
  have hp' := prime_ge hb
  have hs : √(H:ℝ) < p := by
    unfold cutoff at hl
    linarith [Real.sqrt_nonneg (H:ℝ)]
  have he : (H:ℝ) < (p:ℝ)^r := by
    have := pow_lt_pow_left₀ hs (sqrt_nonneg _) (by decide : (2:ℕ) ≠ 0)
    rw [sq_sqrt (by positivity)] at this
    exact this.trans_le (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ p by omega)) hr)
  have ht := hits_bound (n:=n) (H:=H) (r:=r) (by omega : 0 < p)
  have : (hits n H r p:ℝ) < 2 := by
    linarith [(div_lt_one (by positivity : 0 < (p:ℝ)^r)).mpr he]
  have : hits n H r p < 2 := by exact_mod_cast this
  omega

lemma to_test (hH : 1 ≤ H) (hr : 2 ≤ r) :
    ∃ a : Test n H, a.P = active n H r := by
  have shifts (p : ℕ) : ∃ j : ℕ, p ∈ active n H r → (0 < j ∧ j ≤ H) ∧ p^2 ∣ n+j := by
    by_cases h : p ∈ active n H r
    · obtain ⟨m,hm⟩ := card_pos.mp (mem_filter.mp h).2
      obtain ⟨hm,hd⟩ := mem_filter.mp hm
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hm
      refine ⟨m-n,fun _ => ⟨⟨by omega,by omega⟩,?_⟩⟩
      rw [Nat.add_sub_of_le h₁.le]
      exact dvd_trans (pow_dvd_pow p hr) hd
    exact ⟨0,fun h' => (h h').elim⟩
  choose j hj using shifts
  exact ⟨⟨hH, active n H r, j,
    fun p hp => (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).2,
    fun p hp => (mem_filter.mp (mem_filter.mp hp).1).2,
    fun p hp => (hj p hp).1,fun p hp => (hj p hp).2⟩,rfl⟩

lemma tail_count (hsi : SpectralInequality) (hx : 4 ≤ log X) (hl : 1 ≤ log (log X))
    (hn : (n:ℝ)+H ≤ X) (hs : log X ≤ H) (hr : 2 ≤ r) :
    ∑ p ∈ tailPrimes n H (cutoff H), (hits n H r p:ℝ) ≤
      640 * √(H:ℝ) * scale X := by
  have hH : 1 ≤ H := by exact_mod_cast (show (1:ℝ) ≤ H by linarith)
  obtain ⟨a,ha⟩ := to_test (n:=n) hH hr
  have he : ∑ p ∈ tailPrimes n H (cutoff H), (hits n H r p:ℝ) = a.P.card := by
    rw [ha,active,← sum_boole]
    apply sum_congr rfl
    intro p hp
    have := at_most_one hr hp
    split
    · exact_mod_cast (show hits n H r p = 1 by omega)
    · exact_mod_cast (show hits n H r p = 0 by omega)
  rw [he]
  have h₀ : 0 < cutoff H := by linarith [cutoff_ge hH]
  have hb := prime_budget a hsi hx hl hn
  rw [weight,← mul_div_assoc,div_le_iff₀ h₀] at hb
  have hlog : log (log X) ≤ 2 * log (cutoff H) := by
    rw [log_cutoff hH]
    linarith [log_le_log (by linarith : 0 < log X) hs, log_two_gt_d9]
  unfold scale
  rw [← mul_div_assoc,le_div_iff₀ (by linarith : 0 < log (log X))]
  unfold cutoff at *
  linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) a.P.card)]

lemma two_slot_inc (hsi : SpectralInequality) (hx : 4 ≤ log X) (hl : 1 ≤ log (log X))
    (hn : (n:ℝ)+H ≤ X) (hs : log X ≤ H) (hr : 2 ≤ r)
    {κ : ℝ} (hk : 0 ≤ κ) (coef : ∀ p : ℕ, 2 ≤ p → 1 / (p : ℝ)^r ≤ κ * (1 / (p : ℝ)^2)) :
    inc n H r ≤ H * κ + 656 * √(H:ℝ) * scale X := by
  have hH : 1 ≤ H := by exact_mod_cast (show (1:ℝ) ≤ H by linarith)
  have h₀ : 0 < cutoff H := by linarith [cutoff_ge hH]
  apply (inc_split h₀ hk coef).trans
  have h := tail_count hsi hx hl hn hs hr
  have h₁ : cutoff H ≤ 16 * √(H:ℝ) * scale X :=
    le_mul_of_one_le_right h₀.le (one_le_scale (by linarith))
  linarith

theorem two_slot_distinct (hsi : SpectralInequality) (hx : 4 ≤ log X) (hl : 1 ≤ log (log X))
    (hn : (n:ℝ)+H ≤ X) (hs : log X ≤ H) :
    (distinct n H : ℝ) ≤ H/2 + 892 * √(H:ℝ) * scale X := by
  have h₂ := two_slot_inc hsi hx hl hn hs le_rfl (by norm_num : (0:ℝ) ≤ 1)
    (fun p _ => by simp)
  have h₄ := two_slot_inc hsi hx hl hn hs (by decide : 2 ≤ 4) (by norm_num : (0:ℝ) ≤ 1/4) (by
    intro p hp
    have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
    have hp0 : (0:ℝ) < p := by linarith
    field_simp
    nlinarith)
  have he : 1 ≤ √(H:ℝ) := one_le_sqrt.mpr (by linarith)
  have hh : 1 < log X := by linarith
  linarith [packing hh hn (by norm_num : (1:ℝ) ≤ 4),
    le_mul_of_one_le_left (show 0 ≤ scale X by linarith [one_le_scale hh]) he]

end Erdos945.Spectral
