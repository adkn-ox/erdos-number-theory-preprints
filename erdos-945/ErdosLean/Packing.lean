import ErdosLean.ScaleTest

/-! A direct count of the image of the divisor function. -/
noncomputable section
namespace Erdos945
open Finset Real Filter

def distinct (n H : ℕ) := ((Ioc n (n+H)).image τ).card

/-- Finite inequality with no spectral assumptions. The cutoff u is free. -/
theorem packing {X u : ℝ} {n H : ℕ} (hx : 1 < log X)
    (hn : (n : ℝ) + H ≤ X) (hu : 1 ≤ u) :
    u * distinct n H ≤ u * inc n H 4 + inc n H 2 + 18 * u^2 * scale X := by
  let I := Ioc n (n+H)
  let bad (m : ℕ) := countAt n H 4 m ≠ 0 ∨ u < (bLabel m : ℝ)
  let B := I.filter bad
  let R := range (⌊8 * scale X⌋₊+1) ×ˢ range (⌊u⌋₊+1)
  let val (ab : ℕ × ℕ) := 2^ab.1 * 3^ab.2
  have pos : 0 < u := by linarith
  have sub : I.image τ ⊆ B.image τ ∪ R.image val := by
    intro v hv
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hv
    by_cases h : bad m
    · exact mem_union_left _ (mem_image.mpr ⟨m,mem_filter.mpr ⟨hm,h⟩,rfl⟩)
    · unfold bad at h
      push Not at h
      have hh := mem_Ioc.mp hm
      have hmx : (m : ℝ) ≤ X :=
        le_trans (by exact_mod_cast hh.2 : (m : ℝ) ≤ (n : ℝ)+H) hn
      have ha := a_bound hx (by omega : 0 < m) hmx
      refine mem_union_right _ (mem_image.mpr ⟨(aLabel m,bLabel m), ?_, (tau_factors hm h.1).symm⟩)
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor ha)),
        mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor h.2))⟩
  have hd : distinct n H ≤ B.card + R.card :=
    (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  have hr : (R.card : ℝ) ≤ 18 * u * scale X := by
    have hl := one_le_scale hx
    dsimp [R]
    rw [card_product, card_range, card_range]
    push_cast
    have h1 : (⌊8 * scale X⌋₊ : ℝ) + 1 ≤ 9 * scale X := by
      linarith [Nat.floor_le (by linarith : 0 ≤ 8 * scale X)]
    have h2 : (⌊u⌋₊ : ℝ) + 1 ≤ 2 * u := by linarith [Nat.floor_le pos.le]
    linarith [mul_le_mul h1 h2 (by positivity) (by linarith)]
  have hb : u * B.card ≤ u * inc n H 4 + inc n H 2 := by
    rw [inc_rows,inc_rows, mul_sum, ← sum_add_distrib]
    dsimp [B]
    rw [← sum_boole, mul_sum]
    apply sum_le_sum
    intro m hm
    split_ifs with h
    · rw [mul_one]
      rcases h with h|h
      · have ho : (1:ℝ) ≤ countAt n H 4 m := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h)
        nlinarith [Nat.cast_nonneg (α := ℝ) (countAt n H 2 m)]
      · have h2 := h.trans_le (Nat.cast_le.mpr (b_bound hm))
        exact h2.le.trans (le_add_of_nonneg_left (by positivity))
    · rw [mul_zero]
      positivity
  have hc : (distinct n H : ℝ) ≤ B.card + (R.card : ℝ) := by exact_mod_cast hd
  linarith [mul_le_mul_of_nonneg_left hc pos.le, mul_le_mul_of_nonneg_left hr pos.le]

/-- At the fourth-root cutoff the packing argument gives a value-set bound
uniformly in the block. -/
theorem distinct_bound (hs : SmallShiftTest) :
    ∀ᶠ X : ℝ in atTop, ∀ n H : ℕ, (n : ℝ) + H ≤ X → 2 * scale X ≤ H →
      ∀ u : ℝ, 1 ≤ u → u^4 = (H : ℝ) →
       u * distinct n H ≤ u * H / 4 + H + 6422 * u^2 * scale X := by
  filter_upwards [budgets hs, Real.tendsto_log_atTop.eventually (eventually_gt_atTop 1)]
    with X ht hx
  intro n H hn hH u hu he
  obtain ⟨b2,b4⟩ := ht n H hn hH u hu he
  linarith [packing hx hn hu, mul_le_mul_of_nonneg_left b4 (by linarith : 0 ≤ u)]

lemma whole_block {n H : ℕ} (h : (Set.Ioc n (n+H)).InjOn τ) :
    distinct n H = H := by
  unfold distinct
  rw [card_image_of_injOn (by simpa using h), Nat.card_Ioc, Nat.add_sub_cancel_left]

/-- An explicit bound of the correct order from the low-shift part of the test alone. -/
theorem order_bound (hs : SmallShiftTest) :
    ∀ᶠ X : ℝ in atTop, (F X : ℝ) ≤ (12844 * scale X) ^ ((4:ℝ)/3) := by
  filter_upwards [distinct_bound hs, Real.tendsto_log_atTop.eventually (eventually_gt_atTop 1),
    eventually_ge_atTop (0:ℝ)] with X ht hx hpos
  obtain ⟨n,hn,hinj⟩ := F_mem_runSet hpos
  let H := F X
  have hl := one_le_scale hx
  have lpos : 0 < scale X := by linarith
  have base : 12844 * scale X ≤ (12844 * scale X) ^ ((4:ℝ)/3) :=
    Real.self_le_rpow_of_one_le (by linarith) (by norm_num)
  change (H : ℝ) ≤ _
  by_cases hsmall : (H : ℝ) ≤ 12844 * scale X
  · exact hsmall.trans base
  have hh : 256 ≤ (H : ℝ) := by linarith
  let u := (H : ℝ) ^ ((1:ℝ)/4)
  have he : u^4 = (H : ℝ) := by
    dsimp [u]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg H)]
    norm_num
  have hu : 4 ≤ u := by
    by_contra! h
    have hl' : 0 ≤ u := Real.rpow_nonneg (Nat.cast_nonneg H) _
    have := pow_lt_pow_left₀ h hl' (by decide : (4:ℕ) ≠ 0)
    linarith
  have h := ht n H hn (by linarith) u (by linarith) he
  rw [whole_block hinj] at h
  have hu0 : 0 < u := by linarith
  have ub : u^3 ≤ 12844 * scale X := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hu0)
    have hmul := mul_le_mul_of_nonneg_left he.le hu0.le
    nlinarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) H)]
  have last := Real.rpow_le_rpow (by positivity) ub (by norm_num : (0:ℝ) ≤ 4/3)
  rw [← Real.rpow_natCast_mul hu0.le] at last
  norm_num at last
  simpa [he] using last

theorem polylog_of_order {C : ℝ} (hc : 1 ≤ C)
    (h : ∀ᶠ X : ℝ in atTop, (F X : ℝ) ≤ (C * scale X) ^ ((4:ℝ)/3)) : Erdos945Prop := by
  refine ⟨fun _ => (3:ℝ), Asymptotics.isBigO_const_const 3
    (show (1:ℝ) ≠ 0 by norm_num) (atTop : Filter ℝ), ?_⟩
  filter_upwards [h, Real.tendsto_log_atTop.eventually_ge_atTop (C^2),
    Real.tendsto_log_atTop.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1)]
    with X hf hX hh
  have hp : 1 ≤ log X := by nlinarith
  have h1 : scale X ≤ log X := div_le_self (by linarith) hh
  have h2 : 1 ≤ C * scale X := by
    have hp' : 1 < log X := by
      by_contra! hle
      have e : log X = 1 := by linarith
      rw [e, Real.log_one] at hh
      norm_num at hh
    nlinarith [one_le_scale hp']
  refine hf.trans ?_
  calc
    _ ≤ (C * scale X) ^ ((2:ℕ):ℝ) := Real.rpow_le_rpow_of_exponent_le h2 (by norm_num)
    _ = (C * scale X)^2 := Real.rpow_natCast _ _
    _ ≤ (C * log X)^2 := pow_le_pow_left₀ (by linarith) (by gcongr) 2
    _ ≤ (log X)^3 := by nlinarith [mul_le_mul_of_nonneg_right hX (sq_nonneg (log X))]
    _ = (log X) ^ (3:ℝ) := by norm_cast

theorem polylog_of_small_shift (hs : SmallShiftTest) : Erdos945Prop :=
  polylog_of_order (by norm_num) (order_bound hs)

theorem constant_of_small_shift (hs : SmallShiftTest) : Erdos945Constant :=
  equivalence.mp (polylog_of_small_shift hs)

end Erdos945
