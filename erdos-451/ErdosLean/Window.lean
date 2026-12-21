/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
-- Adapted for this project. Research targets and category metadata omitted.
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Erdős Problem 451

*References:*
- [erdosproblems.com/451](https://www.erdosproblems.com/451)
- [Er79d] Erdős, P., *Some unconventional problems in number theory*.
  Acta Math. Acad. Sci. Hungar. (1979), 71–80.
- [vDTa26] van Doorn, W. and Tang, Q., *Consecutive integers free of certain prime factors*.
  [arXiv:2606.19863](https://arxiv.org/abs/2606.19863) (2026).
-/



namespace Erdos451


/-- Exactly the primes in the strict interval `(k, 2*k)`. -/
def primeWindow (k : ℕ) : Finset ℕ :=
  (Finset.Ioo k (2 * k)).filter Nat.Prime

@[simp]
theorem mem_primeWindow {k p : ℕ} :
    p ∈ primeWindow k ↔ k < p ∧ p < 2 * k ∧ p.Prime := by
  simp [primeWindow, and_assoc]

/-- The product $\prod_{1\le i\le k}(n-i)$. -/
def block (k n : ℕ) : ℕ := ∏ i ∈ Finset.Icc 1 k, (n - i)

/-- $n>2k$, and no prime in $(k,2k)$ divides the product of $n-1,\ldots,n-k$. -/
def Admissible (k n : ℕ) : Prop :=
  2 * k < n ∧ ∀ p ∈ primeWindow k, ¬ p ∣ block k n

instance (k n : ℕ) : Decidable (Admissible k n) :=
  inferInstanceAs (Decidable (2 * k < n ∧ ∀ p ∈ primeWindow k, ¬ p ∣ block k n))

theorem admissible_iff_source (k n : ℕ) :
    Admissible k n ↔ 2 * k < n ∧
      ∀ p : ℕ, p.Prime → k < p → p < 2 * k → ¬ p ∣ block k n := by
  simp only [Admissible, mem_primeWindow]
  constructor
  · rintro ⟨hn, h⟩
    exact ⟨hn, fun p hp hkp hp2 => h p ⟨hkp, hp2, hp⟩⟩
  · rintro ⟨hn, h⟩
    exact ⟨hn, fun p ⟨hkp, hp2, hp⟩ => h p hp hkp hp2⟩

/-- The product of the forbidden primes; the empty product is one. -/
def primeProduct (k : ℕ) : ℕ := ∏ p ∈ primeWindow k, p

theorem primeProduct_pos (k : ℕ) : 0 < primeProduct k := by
  apply Finset.prod_pos
  intro p hp
  exact (mem_primeWindow.mp hp).2.2.pos

theorem prime_dvd_primeProduct {k p : ℕ} (hp : p ∈ primeWindow k) :
    p ∣ primeProduct k := Finset.dvd_prod_of_mem id hp

theorem prime_dvd_block_iff {k n p : ℕ} (hp : p.Prime) :
    p ∣ block k n ↔ ∃ i ∈ Finset.Icc 1 k, p ∣ n - i := by
  exact (Nat.prime_iff.mp hp).dvd_finsetProd_iff _

/-- Any multiple of all forbidden primes lying above `2*k` is admissible. -/
theorem admissible_of_multiple {k n : ℕ} (hn : 2 * k < n)
    (hm : primeProduct k ∣ n) : Admissible k n := by
  refine ⟨hn, ?_⟩
  intro p hp hbad
  have hkp := (mem_primeWindow.mp hp).1
  have hprime := (mem_primeWindow.mp hp).2.2
  obtain ⟨i, hi, hpi⟩ := (prime_dvd_block_iff hprime).mp hbad
  obtain ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi
  have hpn : p ∣ n := (prime_dvd_primeProduct hp).trans hm
  have hle : i ≤ n := by omega
  have hd : p ∣ i := (Nat.dvd_sub_iff_right hle hpn).mp hpi
  have := Nat.le_of_dvd (by omega : 0 < i) hd
  omega

/-- A witness valid even for the small values where `primeProduct k ≤ 2*k`. -/
theorem admissible_witness (k : ℕ) :
    Admissible k ((2 * k + 1) * primeProduct k) := by
  apply admissible_of_multiple
  · have := primeProduct_pos k
    nlinarith
  · exact dvd_mul_left _ _

theorem exists_admissible (k : ℕ) : ∃ n, Admissible k n :=
  ⟨_, admissible_witness k⟩

/-- The least admissible integer $n_k$, extended to $k=0$. -/
def least (k : ℕ) : ℕ := Nat.find (exists_admissible k)

theorem least_admissible (k : ℕ) : Admissible k (least k) :=
  Nat.find_spec (exists_admissible k)

theorem two_mul_lt_least (k : ℕ) : 2 * k < least k :=
  (least_admissible k).1

theorem least_le {k n : ℕ} (hn : Admissible k n) : least k ≤ n :=
  Nat.find_min' (exists_admissible k) hn

theorem not_admissible_of_lt_least {k n : ℕ} (hn : n < least k) :
    ¬ Admissible k n := Nat.find_min (exists_admissible k) hn

theorem least_eq_iff (k n : ℕ) :
    least k = n ↔ Admissible k n ∧ ∀ m < n, ¬ Admissible k m := by
  constructor
  · rintro rfl
    exact ⟨least_admissible k, fun m hm => not_admissible_of_lt_least hm⟩
  · rintro ⟨hn, hmin⟩
    apply Nat.le_antisymm (least_le hn)
    by_contra h
    exact hmin (least k) (by omega) (least_admissible k)

theorem least_le_witness (k : ℕ) :
    least k ≤ (2 * k + 1) * primeProduct k := least_le (admissible_witness k)

/-- The simpler source upper bound, with its necessary small-value guard. -/
theorem least_le_primeProduct {k : ℕ} (hk : 2 * k < primeProduct k) :
    least k ≤ primeProduct k :=
  least_le (admissible_of_multiple hk (dvd_refl _))

/-- For a factor shorter than the prime modulus, divisibility fixes the residue. -/
theorem dvd_factor_iff_residue {k n p i : ℕ}
    (hn : 2 * k < n) (hp : k < p) (hi : i ∈ Finset.Icc 1 k) :
    p ∣ n - i ↔ n % p = i := by
  obtain ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi
  have hip : i < p := by omega
  constructor
  · intro hd
    have heq : n = (n - i) + i := by omega
    calc
      n % p = ((n - i) + i) % p := congrArg (· % p) heq
      _ = i := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd,
                        Nat.mod_eq_of_lt hip, zero_add, Nat.mod_eq_of_lt hip]
  · intro h
    rw [← h]
    exact Nat.dvd_sub_mod n

theorem prime_dvd_block_iff_residue {k n p : ℕ}
    (hn : 2 * k < n) (hp : p.Prime) (hkp : k < p) :
    p ∣ block k n ↔ 1 ≤ n % p ∧ n % p ≤ k := by
  rw [prime_dvd_block_iff hp]
  constructor
  · rintro ⟨i, hi, hd⟩
    rw [dvd_factor_iff_residue hn hkp hi] at hd
    simpa [hd] using Finset.mem_Icc.mp hi
  · intro h
    exact ⟨n % p, Finset.mem_Icc.mpr h,
      (dvd_factor_iff_residue hn hkp (Finset.mem_Icc.mpr h)).mpr rfl⟩

/-- Admissibility is equivalent to avoiding the residues $1,\ldots,k$. -/
theorem admissible_iff_residues (k n : ℕ) :
    Admissible k n ↔ 2 * k < n ∧
      ∀ p ∈ primeWindow k, n % p = 0 ∨ k < n % p := by
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨hn, ?_⟩
    intro p hp
    have hnd := h p hp
    rw [prime_dvd_block_iff_residue hn (mem_primeWindow.mp hp).2.2
      (mem_primeWindow.mp hp).1] at hnd
    omega
  · rintro ⟨hn, h⟩
    refine ⟨hn, ?_⟩
    intro p hp hd
    have hr := (prime_dvd_block_iff_residue hn (mem_primeWindow.mp hp).2.2
      (mem_primeWindow.mp hp).1).mp hd
    have := h p hp
    omega

end Erdos451
