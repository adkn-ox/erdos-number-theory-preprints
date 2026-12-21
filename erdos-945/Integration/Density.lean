import Integration.SquareBudget
import ErdosLean.ValuePacking

/-! A density estimate for the image of the divisor function. -/
noncomputable section
namespace Erdos945
open OAI.NumberTheory.Beal.Spectral
open Real Filter

variable {X q : ℝ} {n H : ℕ}

lemma fourth_root {H : ℕ} (h : (1:ℝ) ≤ H) :
    1 ≤ (H:ℝ)^((1:ℝ)/4) ∧ ((H:ℝ)^((1:ℝ)/4))^4 = (H:ℝ) := by
  refine ⟨Real.one_le_rpow h (by norm_num), ?_⟩
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg H)]
  norm_num

/-- At the fourth-root cutoff, the number of distinct values is at most
18 H^(3/4) + 650 H^(1/2) L. -/
theorem density_of_spectral (hsi : SpectralInequality) (hx : 4 ≤ log X)
    (hl : 1 ≤ log (log X)) (hn : (n:ℝ)+H ≤ X) (hs : log X ≤ H)
    (hq : 1 ≤ q) (he : q^4 = (H:ℝ)) :
    (distinct n H : ℝ) ≤ 18*q^3 + 650*q^2*scale X := by
  have ht := Spectral.tail_count hsi hx hl hn hs (le_refl 2)
  have hroot : √(H:ℝ) = q^2 := by
    rw [← he,show (4:ℕ) = 2*2 by decide,pow_mul,sqrt_sq (sq_nonneg _)]
  let B := ⌊q⌋₊
  have hB : 1 ≤ B := Nat.le_floor (by simpa using hq)
  have hp : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hs₁ : (B:ℝ) ≤ q := Nat.floor_le (by linarith)
  have hs₂ : q ≤ 2*(B:ℝ) := by
    have := Nat.lt_floor_add_one q
    change q < (B:ℝ)+1 at this
    linarith
  have hx' : 1 < log X := by linarith
  have hv := value_packing hx' hn hB (show 0 ≤ Spectral.cutoff H by unfold Spectral.cutoff; positivity)
  have bound : (H:ℝ)/B ≤ 2*q^3 := by
    rw [div_le_iff₀ (by linarith : 0 < (B:ℝ)), ← he]
    linarith [mul_le_mul_of_nonneg_right hs₂ (show 0 ≤ q^3 by positivity)]
  have hs₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs₁ 2)
    (by linarith [one_le_scale hx'] : 0 ≤ 10*scale X)
  have hm : (B:ℝ)*Spectral.cutoff H ≤ 16*q^3 := by
    rw [Spectral.cutoff,hroot]
    linarith [mul_le_mul_of_nonneg_right hs₁ (sq_nonneg q)]
  rw [hroot] at ht
  linarith

lemma relative_of_spectral (hsi : SpectralInequality) (hx : 4 ≤ log X)
    (hl : 1 ≤ log (log X)) (hn : (n:ℝ)+H ≤ X) (hs : log X ≤ H) :
    (distinct n H : ℝ)/H ≤ 18 / (H:ℝ)^((1:ℝ)/4) + 650 * scale X / √(H:ℝ) := by
  obtain ⟨hq,he⟩ := fourth_root (by linarith : (1:ℝ) ≤ H)
  let q := (H:ℝ)^((1:ℝ)/4)
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hroot : √(H:ℝ) = q^2 := by
    rw [← he,show (4:ℕ) = 2*2 by decide,pow_mul,sqrt_sq (sq_nonneg _)]
  apply (div_le_div_of_nonneg_right (density_of_spectral hsi hx hl hn hs hq he)
    (Nat.cast_nonneg (α:=ℝ) H)).trans_eq
  change (18*q^3+650*q^2*scale X)/(H:ℝ) = 18/q+650*scale X/√(H:ℝ)
  rw [hroot, ← he]
  change (18*q^3+650*q^2*scale X)/q^4 = 18/q+650*scale X/q^2
  field_simp

lemma sqrt_run_bound (hsi : SpectralInequality) (hx : 4 ≤ log X)
    (hl : 1 ≤ log (log X)) (hL : 2200 ≤ scale X)
    (hn : (n:ℝ)+H ≤ X) (hs : log X ≤ H)
    (hi : (Set.Ioc n (n+H)).InjOn τ) : √(H:ℝ) ≤ 660 * scale X := by
  obtain ⟨hq,he⟩ := fourth_root (by linarith : (1:ℝ) ≤ H)
  let q := (H:ℝ)^((1:ℝ)/4)
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hroot : √(H:ℝ) = q^2 := by
    rw [← he,show (4:ℕ) = 2*2 by decide,pow_mul,sqrt_sq (sq_nonneg _)]
  rw [hroot]
  have hd := density_of_spectral hsi hx hl hn hs hq he
  rw [whole_block hi] at hd
  have hu : q^2 ≤ 18*q + 650*scale X := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hq0)
    change q^4 = (H:ℝ) at he
    change (H:ℝ) ≤ 18*q^3+650*q^2*scale X at hd
    linarith
  rcases le_total q 1200 with h|h
  · nlinarith
  · linarith [mul_le_mul_of_nonneg_right h hq0.le]

end Erdos945
