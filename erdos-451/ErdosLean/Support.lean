import ErdosLean.Kernel
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
namespace Erdos451
open Real Finset
open scoped ComplexConjugate

lemma ph_orthogonal_ctr {p : ℕ} (hp : 0 < p) {a : ℤ} (ha : ¬ (p:ℤ) ∣ a) :
    ∑ i : Fin p, ph p (ctr p i.val * a) = 0 := by
  refine Eq.trans ?_ (ph_orthogonal hp ha)
  exact sum_congr rfl fun i _ => ph_mod hp ((ctr_mod p i.val).mul_right _)

lemma parseval_dir {p M : ℕ} (hM : 0 < M) (hle : M ≤ p) :
    (∑ i : Fin p, ‖dir p M (ctr p i.val)‖^2) = (p : ℝ) / M := by
  have he (i : Fin p) :
      (↑(‖dir p M (ctr p i.val)‖^2) : ℂ) =
        (∑ a ∈ range M, ∑ b ∈ range M, ph p (ctr p i.val * ((b:ℤ)-a))) / ((M:ℂ)*M) := by
    rw [Complex.ofReal_pow, ← Complex.conj_mul', dir, map_div₀, ← mul_div_mul_comm,
        map_natCast, map_sum, sum_mul]
    congr 1
    apply sum_congr rfl
    intro a _
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    rw [←ph_mul,←ph_mul,←ph_neg,←ph_add]
    congr 1
    ring
  have step (a : ℕ) (ha : a ∈ range M) :
      ∑ i : Fin p, ∑ b ∈ range M, ph p (ctr p i.val * ((b:ℤ)-a)) = p := by
    rw [sum_comm, sum_eq_single_of_mem a ha]
    · simp
    · intro b hb hne
      apply ph_orthogonal_ctr (by omega)
      intro hd
      exact hne ((Nat.modEq_iff_dvd.mpr hd).eq_of_lt_of_lt
        ((mem_range.mp ha).trans_le hle) ((mem_range.mp hb).trans_le hle)).symm
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [he]
  rw [←sum_div, sum_comm, sum_congr rfl step, sum_const, card_range, nsmul_eq_mul]
  push_cast
  have : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  field_simp

lemma support_pow {p M : ℕ} (hp : 0 < p) (a e : ℕ)
    (avoid : ∀ t : ℕ, t ≤ e * M → ¬ p ∣ a + t) :
    ∑ i : Fin p, dir p M (ctr p i.val)^e * ph p (ctr p i.val * a) = 0 := by
  induction e generalizing a with
  | zero =>
    simp only [pow_zero, one_mul]
    apply ph_orthogonal_ctr hp
    exact_mod_cast (by simpa using avoid 0 (by omega))
  | succ e ih =>
    have step (i : Fin p) :
        dir p M (ctr p i.val)^(e+1) * ph p (ctr p i.val * a) =
        (∑ j ∈ range M, dir p M (ctr p i.val)^e * ph p (ctr p i.val * ((a+j:ℕ):ℤ))) / M := by
      rw [pow_succ]
      conv => lhs; lhs; rhs; unfold dir
      rw [← mul_div_assoc, div_mul_eq_mul_div, mul_sum, sum_mul]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [mul_assoc, ←ph_mul, ←ph_add]
      push_cast
      congr 2
      ring
    simp_rw [step]
    rw [←sum_div,sum_comm]
    suffices (∑ j ∈ range M, ∑ i : Fin p, dir p M (ctr p i.val)^e *
        ph p (ctr p i.val * ((a+j:ℕ):ℤ))) = 0 by rw [this,zero_div]
    refine sum_eq_zero fun j hj => ih (a+j) ?_
    intro t ht
    rw [add_assoc]
    have := mem_range.mp hj
    exact avoid _ (by rw [Nat.succ_mul]; omega)

/-- Vanishing of the smoothed local factor at each forbidden residue. -/
lemma support {p L a : ℕ} (hp : 0 < p)
    (avoid : ∀ t : ℕ, t ≤ 7 * L → ¬ p ∣ a + t) :
    ∑ i : Fin p, coeff p L (ctr p i.val) * ph p (ctr p i.val * a) = 0 := by
  have step (i : Fin p) :
      coeff p L (ctr p i.val) * ph p (ctr p i.val * a) =
      (dir p (2*L) (ctr p i.val)^3 * ph p (ctr p i.val * ((a+L:ℕ):ℤ)) +
       dir p (2*L) (ctr p i.val)^3 * ph p (ctr p i.val * a)) / 2 := by
    rw [coeff,pair,Nat.cast_add,mul_add,ph_add]
    ring
  simp_rw [step]
  rw [←sum_div,sum_add_distrib, support_pow hp (a+L) 3, support_pow hp a 3]
  · simp
  · exact fun t ht => avoid t (by omega)
  · intro t ht
    rw [add_assoc]
    exact avoid _ (by omega)

end Erdos451
