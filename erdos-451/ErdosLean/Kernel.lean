import ErdosLean.Phase
import Mathlib.Tactic.LinearCombination

/-! Compactly supported one-sided smoothing for the existence theorem.
The local shift is the sum of three uniforms and a two-point variable. -/
noncomputable section
namespace Erdos451
open Real Finset
open scoped ComplexConjugate

def pair (p L : ℕ) (h : ℤ) := (ph p (h * L) + 1) / 2
def coeff (p L : ℕ) (h : ℤ) := dir p (2*L) h ^ 3 * pair p L h

lemma pair_le (p L : ℕ) (h : ℤ) : ‖pair p L h‖ ≤ 1 := by
  rw [pair,norm_div]
  norm_num
  have t := norm_add_le (ph p (h*L)) 1
  rw [ph_norm,norm_one] at t
  linarith

lemma coeff_zero (p : ℕ) {L : ℕ} (h : 0 < L) : coeff p L 0 = 1 := by
  rw [coeff, dir_zero _ (by omega : 0 < 2 * L)]; norm_num [pair]

lemma coeff_le (p L : ℕ) (h : ℤ) : ‖coeff p L h‖ ≤ ‖dir p (2*L) h‖^2 * ‖dir p (2*L) h‖ := by
  rw [coeff,norm_mul,norm_pow,←pow_succ]
  exact mul_le_of_le_one_right (by positivity) (pair_le _ _ _)

lemma coeff_one (p L : ℕ) (h : ℤ) : ‖coeff p L h‖ ≤ 1 := by
  refine (coeff_le p L h).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (dir_le ..))).trans (dir_le ..)

lemma coeff_gap {p L : ℕ} {C : ℝ} (hp : 0 < p) (hC : 2 ≤ C) (hL : (p : ℝ) ≤ C * L)
    {h : ℤ} (h1 : 1 ≤ |(h : ℝ)|) (hh : 2 * |(h : ℝ)| ≤ p) :
    ‖coeff p L h‖ ≤ 1 - 1 / C^2 := by
  have hp0 : 0 < (p : ℝ) := by positivity
  have hc : 0 < C := by linarith
  have hinv : 1/C^2 ≤ 1/2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  by_cases hb : 2 * |(h : ℝ)| * L ≤ p
  · have key : 4/C ≤ ‖ph p (h*L) - 1‖ := by
      have hh' : 2 * |((h * L : ℤ) : ℝ)| ≤ p := by
        push_cast
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) L)]
        linarith
      refine le_trans ?_ (chord hp hh')
      push_cast
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) L),div_le_div_iff₀ hc hp0]
      nlinarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ C*L by positivity)]
    have para := parallelogram_law_with_norm ℂ (ph p (h*L)) 1
    rw [ph_norm,norm_one] at para
    have pb : ‖pair p L h‖ ≤ 1 - 1/C^2 := by
      have sq := pow_le_pow_left₀ (by positivity) key 2
      rw [div_pow] at sq
      rw [pair,norm_div]
      rw [show ‖(2:ℂ)‖ = 2 by norm_num]
      have hq : (4:ℝ)^2 / C^2 = 16 * (1/C^2) := by ring
      rw [hq] at sq
      apply le_of_sq_le_sq _ (by linarith)
      nlinarith [sq_nonneg (1 / C^2), show 0 < 1 / C^2 by positivity]
    rw [coeff,norm_mul,norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (dir_le ..))).trans pb
  · have he := dir_decay (L := 2 * L) hp hh
    push_cast at he
    have hd : ‖dir p (2 * L) h‖ ≤ 1/2 := by
      apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2*(2*L)*|(h:ℝ)| by linarith)
      linarith
    refine (coeff_le _ _ _).trans ?_
    have h := mul_le_of_le_one_left (norm_nonneg (dir p (2*L) h))
      (pow_le_one₀ (norm_nonneg (dir p (2*L) h)) (dir_le ..) (n:=2))
    linarith

end Erdos451
