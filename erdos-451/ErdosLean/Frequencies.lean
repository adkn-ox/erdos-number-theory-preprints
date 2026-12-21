import ErdosLean.Support
import ErdosLean.ShortLists
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.NumberTheory.Primorial
import Mathlib.RingTheory.Coprime.Lemmas

/-! CRT numerators of the product Fourier expansion. -/
noncomputable section
namespace Erdos451
open Real Finset

abbrev Word (S : Finset ℕ) := (i : S) → Fin i.val
def modulus (S : Finset ℕ) := ∏ p ∈ S, p
def mult (S : Finset ℕ) (R p : ℕ) := R * modulus (S.erase p)
def raw {S : Finset ℕ} (R : ℕ) (f : Word S) : ℕ := ∑ i : S, mult S R i.val * (f i).val
def num {S : Finset ℕ} (R : ℕ) (f : Word S) := ctr (modulus S) (raw R f % modulus S)

structure PrimeData (S : Finset ℕ) (R : ℕ) : Prop where
  prime : ∀ p ∈ S, Nat.Prime p
  cop : ∀ p ∈ S, Nat.Coprime p R

variable {S : Finset ℕ} {R : ℕ}

lemma modulus_pos (h : ∀ p ∈ S, Nat.Prime p) : 0 < modulus S :=
  Finset.prod_pos fun i hi => (h i hi).pos

lemma log_modulus (h : ∀ p ∈ S, Nat.Prime p) : log (modulus S) = mass S := by
  rw [modulus,Nat.cast_prod,Real.log_prod]
  · rfl
  · intro p hp
    exact_mod_cast (h p hp).ne_zero

lemma modulus_eq (h : ∀ p ∈ S, Nat.Prime p) : exp (mass S) = modulus S := by
  rw [←log_modulus h,exp_log (by exact_mod_cast modulus_pos h : (0:ℝ) < modulus S)]

lemma mul_modulus {p : ℕ} (hp : p ∈ S) : modulus (S.erase p) * p = modulus S :=
  Finset.prod_erase_mul S id hp

def origin (h : PrimeData S R) : Word S := fun i => ⟨0,(h.prime i i.property).pos⟩

lemma num_raw (R : ℕ) (f : Word S) : num R f ≡ raw R f [ZMOD (modulus S : ℤ)] := by
  refine (ctr_mod _ _).trans ?_
  rw [Int.natCast_mod]
  exact Int.mod_modEq _ _

lemma num_small (h : PrimeData S R) (f : Word S) : 2 * |(num R f : ℝ)| ≤ modulus S :=
  ctr_small (Nat.mod_lt _ (modulus_pos h.prime))

lemma num_row (R : ℕ) (f : Word S) (i : S) :
    num R f ≡ ((mult S R i.val * (f i).val : ℕ) : ℤ) [ZMOD (i.val : ℤ)] := by
  have hd : (i.val : ℤ) ∣ (modulus S : ℤ) := by
    exact_mod_cast (dvd_prod_of_mem id i.property : i.val ∣ modulus S)
  refine ((num_raw R f).of_dvd hd).trans (Int.natCast_modEq_iff.mpr ?_)
  unfold raw
  let g (j : S) := mult S R j.val * (f j).val
  have div : i.val ∣ ∑ j ∈ univ.erase i, g j := by
    apply dvd_sum
    intro j hj
    have ne : i.val ≠ j.val := fun e => (mem_erase.mp hj).1 (Subtype.ext e.symm)
    have hmem : i.val ∈ S.erase j.val := mem_erase.mpr ⟨ne,i.property⟩
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_prod_of_mem id hmem) _) _
  change (∑ j, g j) ≡ g i [MOD i.val]
  rw [← sum_erase_add _ g (mem_univ i)]
  unfold Nat.ModEq
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd div,zero_add,Nat.mod_mod]

lemma num_inj (h : PrimeData S R) : Function.Injective (num (S:=S) R) := by
  intro f g e
  funext i
  have hp := h.prime i i.property
  have cop : Nat.Coprime i.val (mult S R i.val) := by
    apply Nat.Coprime.mul_right (h.cop _ i.property)
    apply Nat.Coprime.prod_right
    intro j hj
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    exact (Nat.coprime_primes hp (h.prime j hj)).mpr hne.symm
  have hf := num_row R f i
  rw [e] at hf
  have eq := Int.natCast_modEq_iff.mp (hf.symm.trans (num_row R g i))
  exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime cop eq).eq_of_lt_of_lt (f i).isLt (g i).isLt)

lemma num_origin (h : PrimeData S R) : num R (origin h) = 0 := by
  simp [num,raw,origin,ctr]

lemma num_off (h : PrimeData S R) {f : Word S} (hf : f ≠ origin h) : num R f ≠ 0 :=
  fun e => hf (num_inj h (e.trans (num_origin h).symm))

lemma ph_sum {ι : Type} (q : ℕ) (T : Finset ι) (g : ι → ℤ) :
    ph q (∑ i ∈ T, g i) = ∏ i ∈ T, ph q (g i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [sum_insert hx,prod_insert hx,ph_add,ih]

lemma phase_factor (h : PrimeData S R) (f : Word S) (a : ℕ) :
    ph (modulus S) (num R f * a) =
      ∏ i : S, ph i.val (ctr i.val (f i).val * ((R*a:ℕ) : ℤ)) := by
  have hq := modulus_pos h.prime
  rw [ph_mod hq ((num_raw R f).mul_right _), raw, Nat.cast_sum, sum_mul, ph_sum]
  apply prod_congr rfl
  intro i _
  have hp := (h.prime i i.property).pos
  rw [ph_mod hp ((ctr_mod i.val (f i).val).mul_right _)]
  have hid := mul_modulus i.property
  have hpos : 0 < modulus (S.erase i.val) := modulus_pos
    (fun p hmem => h.prime p (mem_of_mem_erase hmem))
  unfold ph mult
  rw [←hid]
  push_cast
  congr 2
  have hm : (modulus (S.erase i.val) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hi : (i.val : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp

lemma prod_hits {G : Finset ℕ} {z : ℤ} (hg : ∀ p ∈ G, Nat.Prime p)
    (div : ∀ p ∈ G, (p:ℤ) ∣ z) : modulus G ∣ z.natAbs := by
  apply Finset.prod_dvd_of_isRelPrime
  · intro p hp q hq hne
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hg p hp) (hg q hq)).mpr hne)
  · intro p hp
    simpa using Int.natAbs_dvd_natAbs.mpr (div p hp)

def supportSet {S : Finset ℕ} (f : Word S) := univ.filter (fun i : S => (f i).val ≠ 0)
def highSet {S : Finset ℕ} (B : ℕ) (f : Word S) :=
  univ.filter (fun i : S => B < (ctr i.val (f i).val).natAbs)

/-- The product of primes outside the support divides the centered numerator. -/
lemma support_div (R : ℕ) (f : Word S) (h : PrimeData S R) :
    modulus (S \ (supportSet f).image Subtype.val) ∣ (num R f).natAbs := by
  apply prod_hits (fun p hp => h.prime p (mem_sdiff.mp hp).1)
  intro p hp
  obtain ⟨hS, hn⟩ := mem_sdiff.mp hp
  let i : S := ⟨p,hS⟩
  have he : (f i).val = 0 := by
    by_contra ff
    exact hn (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,ff⟩,rfl⟩)
  have hc := num_row R f i
  rw [he,mul_zero,Nat.cast_zero,Int.modEq_iff_dvd,zero_sub,dvd_neg] at hc
  exact hc

end Erdos451
