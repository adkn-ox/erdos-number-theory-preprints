import ErdosLean.Packing

/-! Split off primes with exponent one. The other part of the divisor count is
bounded by the largest square dividing the integer. -/
noncomputable section
namespace Erdos945
open Finset Real

def rootPart (m : ℕ) := ∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2)
def firstCount (m : ℕ) := (m.primeFactors.filter (fun p => m.factorization p = 1)).card
def rest (m : ℕ) :=
  ∏ p ∈ m.primeFactors, if m.factorization p = 1 then 1 else m.factorization p + 1

lemma rootPart_dvd {m : ℕ} (hm : m ≠ 0) : (rootPart m)^2 ∣ m := by
  have he : ∏ p ∈ m.primeFactors, p^(m.factorization p) = m :=
    Nat.prod_factorization_pow_eq_self hm
  unfold rootPart
  rw [← prod_pow]
  apply dvd_trans _ (dvd_refl m)
  conv => rhs; rw [← he]
  apply prod_dvd_prod_of_dvd
  intro p _
  rw [← pow_mul]
  exact pow_dvd_pow p (by omega)

lemma split_tau {m : ℕ} (hm : m ≠ 0) :
    τ m = 2^(firstCount m) * rest m := by
  have h : firstCount m = ∑ p ∈ m.primeFactors,
      (if m.factorization p = 1 then 1 else 0 : ℕ) := by
    simp [firstCount,sum_boole]
  unfold τ rest
  rw [Nat.card_divisors hm,h,← prod_pow_eq_pow_sum,← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  split_ifs with he
  · rw [he]; decide
  · simp

lemma rest_bound (m : ℕ) : rest m ≤ (rootPart m)^2 := by
  have aux (k : ℕ) (hk : 1 ≤ k) : 2*k+2 ≤ 4^k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k h ih => rw [pow_succ]; omega
  unfold rest rootPart
  rw [← prod_pow]
  apply prod_le_prod
  intro p hp
  have h₂ := (Nat.mem_primeFactors.mp hp).1.two_le
  let e := m.factorization p
  have hj : (if e = 1 then 1 else e+1) ≤ 4^(e/2) := by
    by_cases h : e/2 = 0
    · rw [h,pow_zero]
      split <;> omega
    · exact le_trans (by split <;> omega) (aux (e/2) (by omega))
  apply hj.trans
  rw [← pow_mul, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (by nlinarith : 4 ≤ p^2) _

/-- Either there is a large prime square, or an intermediate square divisor.
This uses a least divisor exceeding B, so the intermediate integer need not be prime. -/
lemma root_alternative {m B : ℕ} {T : ℝ} (hm : m ≠ 0) (hB : 1 ≤ B)
    (h : B < rootPart m) :
    (∃ p : ℕ, p.Prime ∧ T < (p:ℝ) ∧ p^2 ∣ m) ∨
    ∃ d ∈ Ioc B ⌊(B:ℝ)*T⌋₊, d^2 ∣ m := by
  have ex : ∃ d : ℕ, B < d ∧ d^2 ∣ m := ⟨_,h,rootPart_dvd hm⟩
  let d := Nat.find ex
  have hd : B < d ∧ d^2 ∣ m := Nat.find_spec ex
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
  rcases lt_or_ge T (p:ℝ) with hl|hl
  · exact Or.inl ⟨p,hp,hl,dvd_trans (pow_dvd_pow_of_dvd hpd 2) hd.2⟩
  have hq : d / p ≤ B := by
    by_contra! hh
    exact (Nat.find_min ex (show d / p < d from Nat.div_lt_self (by omega) hp.one_lt))
      ⟨hh,dvd_trans (pow_dvd_pow_of_dvd (Nat.div_dvd_of_dvd hpd) 2) hd.2⟩
  have he : (d:ℝ) ≤ B*T := by
    have hu : d ≤ B*p := by
      calc
        d = d / p * p := (Nat.div_mul_cancel hpd).symm
        _ ≤ _ := Nat.mul_le_mul_right _ hq
    exact le_trans (by exact_mod_cast hu : (d:ℝ) ≤ B*(p:ℝ))
      (mul_le_mul_of_nonneg_left hl (by positivity))
  exact Or.inr ⟨d,mem_Ioc.mpr ⟨hd.1,Nat.le_floor he⟩,hd.2⟩

end Erdos945
