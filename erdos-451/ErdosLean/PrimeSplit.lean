import ErdosLean.Sieve
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Split at k+7L. A binomial coefficient controls the cost of the
primes just above k. No short-interval prime number theorem is used. -/
noncomputable section
namespace Erdos451
open Real Finset Filter

def top (k L : ℕ) := (primeWindow k).filter (fun p => k + 7*L < p)
def bot (k L : ℕ) := primeWindow k \ top k L

lemma window_prime {k p : ℕ} (h : p ∈ primeWindow k) : p.Prime := (mem_primeWindow.mp h).2.2

lemma split_data (k L : ℕ) : PrimeData (top k L) (modulus (bot k L)) := by
  constructor
  · intro p hp
    exact window_prime (mem_filter.mp hp).1
  · intro p hp
    apply Nat.Coprime.prod_right
    intro q hq
    have pr := window_prime (mem_filter.mp hp).1
    have qr := window_prime (mem_sdiff.mp hq).1
    apply (Nat.coprime_primes pr qr).mpr
    exact fun e => (mem_sdiff.mp hq).2 (e ▸ hp)

lemma bottom_pos (k L : ℕ) : 0 < modulus (bot k L) :=
  modulus_pos (fun _ hp => window_prime (mem_sdiff.mp hp).1)

lemma bottom_dvd {k L : ℕ} (h : 7*L ≤ k) :
    modulus (bot k L) ∣ (k+7*L).choose k := by
  refine prod_primes_dvd _ (fun p hp => (window_prime (mem_sdiff.mp hp).1).prime) ?_
  intro p hp
  obtain ⟨hp,he⟩ := mem_sdiff.mp hp
  have large := (mem_primeWindow.mp hp).1
  have small : p ≤ k+7*L := le_of_not_gt (fun e => he (mem_filter.mpr ⟨hp,e⟩))
  exact (window_prime hp).dvd_choose_add large (h.trans_lt large) small

lemma entropy {k d : ℕ} {x : ℝ} (hx : 0 < x) :
    log ((k+d).choose k : ℝ) ≤ (k + (d:ℝ))*x - d * log x := by
  have hc : (0 : ℝ) < (k+d).choose k := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ k+d)
  have he : x^d * ((k+d).choose k : ℝ) ≤ (x+1)^(k+d) := by
    rw [add_pow,Nat.choose_symm_add]
    simpa using (single_le_sum (f := fun m => x^m * (1:ℝ)^(k+d-m) * ((k+d).choose m : ℝ))
      (s := range (k+d+1)) (by intros; positivity)
      (by simp : d ∈ range (k+d+1)))
  have ht := log_le_log (by positivity) he
  rw [log_mul (by positivity) hc.ne',log_pow,log_pow] at ht
  push_cast at ht
  linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by linarith : 0 < x+1))
    (show (0:ℝ) ≤ k + (d:ℝ) by positivity)]

lemma split_scale {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 2 ≤ C ∧ ∀ᶠ k : ℕ in atTop, ∃ L : ℕ, 0 < L ∧
      (modulus (bot k L) : ℝ) ≤ exp (η*k) ∧
      ∀ p ∈ top k L, (p:ℝ) ≤ C * L := by
  let x := η / 4
  have hx : 0 < x := by unfold x; positivity
  obtain ⟨A,hA⟩ := exists_nat_gt (max 8 ((-14 * log x) / η))
  obtain ⟨h8,hlog⟩ := max_lt_iff.mp hA
  have ha : 8 < A := by exact_mod_cast h8
  have hpos : 0 < A := by omega
  refine ⟨4*A,by linarith,?_⟩
  filter_upwards [eventually_ge_atTop A] with k hk
  let L := k / A
  have hl : 0 < L := Nat.div_pos hk hpos
  have hkl : A*L ≤ k := Nat.mul_div_le k A
  have h7 : 7*L ≤ k := le_trans (Nat.mul_le_mul_right L (by omega : 7 ≤ A)) hkl
  refine ⟨L,hl,?_,?_⟩
  · have c := Nat.choose_pos (by omega : k ≤ k+7*L)
    have bd := Nat.le_of_dvd c (bottom_dvd h7)
    apply Real.le_exp_of_log_le
    apply (log_le_log (by exact_mod_cast bottom_pos k L : (0:ℝ) < modulus (bot k L))
      (Nat.cast_le.mpr bd)).trans
    apply (entropy hx).trans
    rw [div_lt_iff₀ hη] at hlog
    have hk' : (A:ℝ) * L ≤ k := by exact_mod_cast hkl
    have hl' : 7*(L:ℝ) ≤ k := by exact_mod_cast h7
    push_cast
    have hh := mul_le_mul_of_nonneg_right hlog.le (Nat.cast_nonneg (α := ℝ) L)
    have h1 := mul_le_mul_of_nonneg_right hk' hη.le
    have h2 := mul_le_mul_of_nonneg_right hl' hη.le
    linarith [show x = η/4 from rfl, show 0 ≤ (k:ℝ)*η by positivity,
      show (k + 7*(L:ℝ)) * x = (k + 7*(L:ℝ)) * (η/4) from rfl]
  · intro p hp
    have hp' := (mem_primeWindow.mp (mem_filter.mp hp).1).2.1
    have hup : k < A * (L+1) := Nat.lt_mul_div_succ k hpos
    have hpl : p ≤ 4*A*L := by nlinarith
    exact_mod_cast hpl

lemma top_mass (k L : ℕ) : mass (top k L) ≤ 4*k := by
  have h := (split_data k L).prime
  have hd : modulus (top k L) ∣ primorial (2*k) := by
    apply prod_primes_dvd _ (fun p hp => (h p hp).prime)
    exact fun p hp => (h p hp).dvd_primorial_iff.mpr
      (mem_primeWindow.mp (mem_filter.mp hp).1).2.1.le
  have ht := (Nat.le_of_dvd (primorial_pos _) hd).trans (primorial_le_four_pow _)
  have hpos : (0:ℝ) < modulus (top k L) := by exact_mod_cast modulus_pos h
  have hu := log_le_log hpos (Nat.cast_le.mpr ht)
  rw [log_modulus h] at hu
  push_cast at hu
  rw [log_pow] at hu
  have hh : log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  push_cast at hu
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

lemma top_size {k : ℕ} (hk : 2 ≤ k) (L : ℕ) :
    ((top k L).card : ℝ) * log (2*k) ≤ 8*k := by
  have h (p : ℕ) (hp : p ∈ top k L) : log (2*k) ≤ 2 * log p := by
    have hp' := (mem_primeWindow.mp (mem_filter.mp hp).1).1
    have hs : (2:ℝ)*k ≤ (p:ℝ)^2 := by exact_mod_cast (by nlinarith : 2*k ≤ p^2)
    have hh := log_le_log (by positivity) hs
    rw [log_pow] at hh
    simpa using hh
  have bound := sum_le_sum h
  rw [sum_const,nsmul_eq_mul,←mul_sum] at bound
  exact bound.trans (by change 2 * mass (top k L) ≤ _; linarith [top_mass k L])

end Erdos451
