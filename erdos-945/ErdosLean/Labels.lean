import ErdosLean.Incidence

/-! Divisor counts on fourth-power-free entries. -/
noncomputable section
namespace Erdos945
open Finset Real Filter

def scale (X : ℝ) : ℝ := log X / log (log X)

lemma one_le_scale {X : ℝ} (hx : 1 < log X) : 1 ≤ scale X :=
  (one_le_div (log_pos hx)).mpr (by linarith [log_le_sub_one_of_pos (by linarith : 0 < log X)])

lemma omega_bound {m : ℕ} {X : ℝ} (hx : 1 < log X) (hm : 0 < m) (hmx : (m : ℝ) ≤ X) :
    (m.primeFactors.card : ℝ) ≤ 4 * scale X := by
  let t := √(log X)
  have ht : 0 < t := Real.sqrt_pos.2 (by linarith)
  have ht2 : t^2 = log X := sq_sqrt (by linarith)
  have hlog : 2 * log t = log (log X) := by
    conv => rhs; rw [← ht2, log_pow]
    norm_num
  have hden := log_pos hx
  let P := m.primeFactors
  have sumlog : ∑ p ∈ P, log (p : ℝ) ≤ log X := by
    have hpos (p : ℕ) (hp : p ∈ P) : 0 < (p : ℝ) := by
      exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos
    rw [← Real.log_prod (fun p hp => (hpos p hp).ne')]
    apply Real.log_le_log (Finset.prod_pos hpos)
    rw [← Nat.cast_prod]
    exact (Nat.cast_le.mpr (Nat.le_of_dvd hm m.prod_primeFactors_dvd)).trans hmx
  have small : ((P.filter (fun p : ℕ => (p : ℝ) ≤ t)).card : ℝ) ≤ t := by
    have h : P.filter (fun p : ℕ => (p : ℝ) ≤ t) ⊆ Ioc 0 ⌊t⌋₊ := by
      intro p hp
      obtain ⟨hp,hp'⟩ := mem_filter.mp hp
      exact mem_Ioc.mpr ⟨(Nat.mem_primeFactors.mp hp).1.pos,Nat.le_floor hp'⟩
    have hc := card_le_card h
    rw [Nat.card_Ioc, Nat.sub_zero] at hc
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le ht.le)
  have aux : ∀ p ∈ P, log (log X) ≤
      2 * log (p : ℝ) + (if (p : ℝ) ≤ t then (1:ℝ) else 0) * log (log X) := by
    intro p hp
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos
    split_ifs with h
    · linarith [log_nonneg hp1]
    · linarith [log_le_log ht (le_of_not_ge h)]
  have he := sum_le_sum aux
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum, ← sum_mul, sum_boole] at he
  have hsmall := mul_le_mul_of_nonneg_right small hden.le
  have htlog : t * log (log X) ≤ 2 * log X := by
    rw [← hlog]
    nlinarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos ht) ht.le]
  unfold scale
  rw [← mul_div_assoc, le_div_iff₀ hden]
  change (P.card : ℝ) * log (log X) ≤ _
  linarith

def aFactor (m p : ℕ) : ℕ :=
  if m.factorization p = 3 then 2 else if m.factorization p = 2 then 0 else 1
def aLabel (m : ℕ) := ∑ p ∈ m.primeFactors, aFactor m p
def bLabel (m : ℕ) := (m.primeFactors.filter (fun p => m.factorization p = 2)).card

lemma a_bound {m : ℕ} {X : ℝ} (hx : 1 < log X) (hm : 0 < m) (hmx : (m : ℝ) ≤ X) :
    (aLabel m : ℝ) ≤ 8 * scale X := by
  have h : aLabel m ≤ m.primeFactors.card * 2 := by
    simpa [aLabel] using (sum_le_card_nsmul m.primeFactors (aFactor m) 2
      (by intros; unfold aFactor; split_ifs <;> decide))
  have he : (aLabel m : ℝ) ≤ m.primeFactors.card * (2 : ℝ) := by exact_mod_cast h
  linarith [omega_bound hx hm hmx]

lemma prime_in_range {n H m p : ℕ} (hm : m ∈ Ioc n (n+H)) (hp : p ∈ m.primeFactors) :
    p ∈ primes n H := by
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hm
  obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hp
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.two_le,(Nat.le_of_dvd (by omega) hd).trans h2⟩,pr⟩

lemma b_bound {n H m : ℕ} (hm : m ∈ Ioc n (n+H)) :
    bLabel m ≤ countAt n H 2 m := by
  apply card_le_card
  intro p hp
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  obtain ⟨pr,_,hm0⟩ := Nat.mem_primeFactors.mp hp
  exact mem_filter.mpr ⟨prime_in_range hm hp, (pr.pow_dvd_iff_le_factorization hm0).mpr he.ge⟩

lemma tau_factors {n H m : ℕ} (hm : m ∈ Ioc n (n+H)) (h4 : countAt n H 4 m = 0) :
    τ m = 2^(aLabel m) * 3^(bLabel m) := by
  have hm0 : m ≠ 0 := by have := mem_Ioc.mp hm; omega
  have b : bLabel m = ∑ p ∈ m.primeFactors, (if m.factorization p = 2 then 1 else 0 : ℕ) := by
    simp [bLabel, sum_boole]
  unfold τ
  rw [Nat.card_divisors hm0, b, aLabel, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum,
    ← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hp
  have lo : 1 ≤ m.factorization p := (pr.pow_dvd_iff_le_factorization hm0).mp (by simpa)
  have hi : m.factorization p < 4 := by
    by_contra! h
    have hmem : p ∈ (primes n H).filter (fun q => q^4 ∣ m) :=
      mem_filter.mpr ⟨prime_in_range hm hp, (pr.pow_dvd_iff_le_factorization hm0).mpr h⟩
    rw [countAt, Finset.card_eq_zero] at h4
    simp [h4] at hmem
  unfold aFactor
  rcases (by omega : m.factorization p = 1 ∨ m.factorization p = 2 ∨ m.factorization p = 3)
    with he|he|he <;> rw [he] <;> decide

end Erdos945
