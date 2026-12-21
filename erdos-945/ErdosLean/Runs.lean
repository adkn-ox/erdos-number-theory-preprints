/-
Copyright 2026 Jonathan Kleid.
Copyright 2025 The Formal Conjectures Authors.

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
-- Adapted from Formal Conjectures and Jonathan Kleid's equivalence proof.
-- Local definitions, standalone imports and Lean 4.34.1 compatibility.
import Mathlib.NumberTheory.Divisors
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.NormNum

open Filter Real

namespace Erdos945

abbrev τ  := fun (n : ℕ) => n.divisors.card

/--
Let $F(x)$ be the maximal $k$ such that there exist $n+1, \dots, n+k \le x$
with $τ(n+1), \dots, τ(n+k)$ all distinct, where $τ(m)$ counts the divisors of $m$. -/
noncomputable def F (x : ℝ) : ℕ :=
  sSup {k | ∃ (n : ℕ), n + k ≤ x ∧ (Set.Ioc n (n + k)).InjOn τ}

def Erdos945Prop : Prop := ∃ O : ℝ → ℝ, O =O[atTop] (1 : ℝ → ℝ) ∧ ∀ᶠ x in atTop, F x ≤ log x ^ O x

def Erdos945Constant : Prop :=
  ∃ C > (0 : ℝ),  ∀ᶠ x : ℝ in atTop,
    ∃ a b : ℕ, a ≠ b ∧
    ↑a ∈ Set.Icc x (x + log x ^ C) ∧
    ↑b ∈ Set.Icc x (x + log x ^ C) ∧
    τ a = τ b

/- ### Groundwork on F -/

/-- The witness set defining F x. -/
def runSet (x : ℝ) : Set ℕ := {k | ∃ (n : ℕ), n + k ≤ x ∧ (Set.Ioc n (n + k)).InjOn τ}

lemma F_def' (x : ℝ) : F x = sSup (runSet x) := rfl

lemma runSet_bddAbove (x : ℝ) : BddAbove (runSet x) := by
  refine ⟨⌊x⌋.toNat, fun k hk => ?_⟩
  obtain ⟨n, hnk, -⟩ := hk
  have h1 : (k : ℝ) ≤ x :=
    le_trans (le_add_of_nonneg_left (Nat.cast_nonneg n)) hnk
  have h2 : (k : ℤ) ≤ ⌊x⌋ := Int.le_floor.mpr (by exact_mod_cast h1)
  have h3 := Int.toNat_le_toNat h2
  simpa using h3

lemma zero_mem_runSet {x : ℝ} (hx : 0 ≤ x) : 0 ∈ runSet x :=
  ⟨0, by simpa using hx, by simp⟩

lemma le_F {x : ℝ} {k : ℕ} (hk : k ∈ runSet x) : k ≤ F x :=
  le_csSup (runSet_bddAbove x) hk

lemma F_mem_runSet {x : ℝ} (hx : 0 ≤ x) : F x ∈ runSet x :=
  Nat.sSup_mem ⟨0, zero_mem_runSet hx⟩ (runSet_bddAbove x)

/- ### Direction 1: Constant → Prop -/

lemma run_length_bound
    {C x₀ : ℝ} (hC : 0 < C) (hx₀ : 3 ≤ x₀)
    (hpair : ∀ y : ℝ, x₀ ≤ y → ∃ a b : ℕ, a ≠ b ∧
      ↑a ∈ Set.Icc y (y + log y ^ C) ∧ ↑b ∈ Set.Icc y (y + log y ^ C) ∧ τ a = τ b)
    {x : ℝ} (hx : x₀ ≤ x) {k n : ℕ} (hnk : (n : ℝ) + k ≤ x)
    (hinj : (Set.Ioc n (n + k)).InjOn τ) :
    (k : ℝ) ≤ (x₀ + log x₀ ^ C) + (1 + log x ^ C) := by
  have hlogx₀ : (0 : ℝ) ≤ log x₀ := Real.log_nonneg (by linarith)
  have hrx₀ : (0 : ℝ) ≤ log x₀ ^ C := Real.rpow_nonneg hlogx₀ C
  have hlogx : (0 : ℝ) ≤ log x := Real.log_nonneg (by linarith)
  have hrx : (0 : ℝ) ≤ log x ^ C := Real.rpow_nonneg hlogx C
  by_contra hlt
  push Not at hlt
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by nlinarith
  set y : ℝ := max ((n : ℝ) + 1) x₀ with hy
  have hyx₀ : x₀ ≤ y := le_max_right _ _
  have hyn : (n : ℝ) + 1 ≤ y := le_max_left _ _
  have hyx : y ≤ x := by
    apply max_le _ hx
    linarith
  have hy1 : (1 : ℝ) ≤ y := by linarith
  have hlogy : (0 : ℝ) ≤ log y := Real.log_nonneg hy1
  have hlogyx : log y ≤ log x := Real.log_le_log (by linarith) hyx
  have hry : log y ^ C ≤ log x ^ C := Real.rpow_le_rpow hlogy hlogyx (le_of_lt hC)
  have hupper : y + log y ^ C ≤ (n : ℝ) + k := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hmax : y ≤ (n : ℝ) + 1 + x₀ := max_le (by linarith) (by linarith)
    nlinarith
  obtain ⟨a, b, hab, ⟨ha1, ha2⟩, ⟨hb1, hb2⟩, htab⟩ := hpair y hyx₀
  have haIoc : a ∈ Set.Ioc n (n + k) := by
    constructor
    · have : (n : ℝ) + 1 ≤ (a : ℝ) := le_trans hyn ha1
      exact_mod_cast Nat.lt_of_succ_le (by exact_mod_cast this)
    · have : (a : ℝ) ≤ (n : ℝ) + k := le_trans ha2 (le_trans (by linarith [hry]) hupper)
      exact_mod_cast this
  have hbIoc : b ∈ Set.Ioc n (n + k) := by
    constructor
    · have : (n : ℝ) + 1 ≤ (b : ℝ) := le_trans hyn hb1
      exact_mod_cast Nat.lt_of_succ_le (by exact_mod_cast this)
    · have : (b : ℝ) ≤ (n : ℝ) + k := le_trans hb2 (le_trans (by linarith [hry]) hupper)
      exact_mod_cast this
  exact hab (hinj haIoc hbIoc htab)

lemma constant_imp_prop : Erdos945Constant → Erdos945Prop := by
  rintro ⟨C, hC, hev⟩
  rw [eventually_atTop] at hev
  obtain ⟨x₀', hpair'⟩ := hev
  set x₀ : ℝ := max x₀' 3 with hx₀def
  have hx₀3 : (3 : ℝ) ≤ x₀ := le_max_right _ _
  have hx₀up : x₀' ≤ x₀ := by rw [hx₀def]; exact le_max_left _ _
  have hpair : ∀ y : ℝ, x₀ ≤ y → ∃ a b : ℕ, a ≠ b ∧
      ↑a ∈ Set.Icc y (y + log y ^ C) ∧ ↑b ∈ Set.Icc y (y + log y ^ C) ∧ τ a = τ b :=
    fun y hy => hpair' y (le_trans hx₀up hy)
  set K₀ : ℝ := x₀ + log x₀ ^ C with hK₀def
  have hK₀0 : (0 : ℝ) ≤ K₀ := by
    have : (0 : ℝ) ≤ log x₀ ^ C := Real.rpow_nonneg (Real.log_nonneg (by linarith)) C
    simp only [hK₀def]; linarith
  refine ⟨fun _ => C + 1, ?_, ?_⟩
  · exact Asymptotics.isBigO_const_const (C + 1)
      (show (1 : ℝ) ≠ 0 from one_ne_zero) (atTop : Filter ℝ)
  · have hlog := Real.tendsto_log_atTop
    have hth : ∀ᶠ x : ℝ in atTop, max 2 ((K₀ + 2) ^ (1 / C)) ≤ log x :=
      hlog.eventually_ge_atTop _
    have hx₀ev : ∀ᶠ x : ℝ in atTop, x₀ ≤ x := eventually_ge_atTop x₀
    filter_upwards [hth, hx₀ev] with x hxth hxx₀
    have hxnn : (0 : ℝ) ≤ x := by linarith
    obtain ⟨n, hnk, hinj⟩ := F_mem_runSet hxnn
    have hbd : ((F x : ℕ) : ℝ) ≤ K₀ + (1 + log x ^ C) :=
      run_length_bound hC hx₀3 hpair hxx₀ hnk hinj
    have hL2 : (2 : ℝ) ≤ log x := le_trans (le_max_left _ _) hxth
    have hLK : (K₀ + 2) ^ (1 / C) ≤ log x := le_trans (le_max_right _ _) hxth
    have htK : K₀ + 2 ≤ log x ^ C := by
      have h1 : ((K₀ + 2) ^ (1 / C)) ^ C ≤ log x ^ C :=
        Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hLK (le_of_lt hC)
      rwa [one_div, Real.rpow_inv_rpow (by linarith) (ne_of_gt hC)] at h1
    have hsplit : log x ^ (C + 1) = log x ^ C * log x := by
      rw [Real.rpow_add (by linarith : (0:ℝ) < log x), Real.rpow_one]
    show ((F x : ℕ) : ℝ) ≤ log x ^ (C + 1)
    rw [hsplit]
    nlinarith [Real.rpow_nonneg (show (0:ℝ) ≤ log x by linarith) C]

/- ### Direction 2: Prop → Constant -/

lemma pair_of_long_block {x' : ℝ} {n K : ℕ}
    (hK : F x' < K) (hend : ((n : ℝ) + K) ≤ x') :
    ∃ a b : ℕ, a ≠ b ∧ a ∈ Set.Ioc n (n + K) ∧ b ∈ Set.Ioc n (n + K) ∧ τ a = τ b := by
  by_contra h
  push Not at h
  have hinj : (Set.Ioc n (n + K)).InjOn τ := by
    intro a ha b hb htab
    by_contra hne
    exact h a b hne ha hb htab
  have : K ≤ F x' := le_F ⟨n, hend, hinj⟩
  omega

lemma prop_imp_constant : Erdos945Prop → Erdos945Constant := by
  rintro ⟨O, hO, hev⟩
  obtain ⟨M, hM⟩ := hO.bound
  set M₀ : ℝ := max M 0 with hM₀def
  have hM₀0 : (0 : ℝ) ≤ M₀ := le_max_right _ _
  set C : ℝ := M₀ + 1 with hCdef
  have hC0 : (0 : ℝ) < C := by simp only [hCdef]; linarith
  refine ⟨C, hC0, ?_⟩
  have hBnn : ∀ᶠ x : ℝ in atTop, (0 : ℝ) ≤ log x ^ C := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact Real.rpow_nonneg (Real.log_nonneg hx) C
  have hφ : Tendsto (fun x : ℝ => x + log x ^ C) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ tendsto_id
    filter_upwards [hBnn] with x hx
    simpa using hx
  have hlog := Real.tendsto_log_atTop
  have hth : ∀ᶠ x : ℝ in atTop,
      max (max 2 (4 * C ^ 2)) ((2 : ℝ) ^ M₀ + 2) ≤ log x := hlog.eventually_ge_atTop _
  filter_upwards [hth, eventually_gt_atTop (1 : ℝ), hφ.eventually hM, hφ.eventually hev,
    hφ.eventually (hlog.eventually_ge_atTop (1 : ℝ))] with x hxth hx1 hMx hevx hlogx'1
  set B : ℝ := log x ^ C with hBdef
  set x' : ℝ := x + B with hx'def
  have hx0 : (0 : ℝ) < x := by linarith
  have hL2 : (2 : ℝ) ≤ log x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxth
  have hL4C : 4 * C ^ 2 ≤ log x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxth
  have hL2M : (2 : ℝ) ^ M₀ + 2 ≤ log x := le_trans (le_max_right _ _) hxth
  have hlogx0 : (0 : ℝ) < log x := by linarith
  have hB0 : (0 : ℝ) ≤ B := Real.rpow_nonneg (le_of_lt hlogx0) C
  have hBx : B ≤ x := by
    set u : ℝ := log x with hudef
    have hu2 : (2 : ℝ) ≤ u := hL2
    have hu0 : (0 : ℝ) < u := by linarith
    have hsq0 : (0 : ℝ) < Real.sqrt u := Real.sqrt_pos.mpr hu0
    have hlogu : log u ≤ 2 * Real.sqrt u := by
      have h1 : log u = 2 * log (Real.sqrt u) := by
        rw [Real.log_sqrt (le_of_lt hu0)]; ring
      have h2 : log (Real.sqrt u) ≤ Real.sqrt u - 1 :=
        Real.log_le_sub_one_of_pos hsq0
      nlinarith
    have hsqu : 2 * C ≤ Real.sqrt u := by
      have h4 : Real.sqrt (4 * C ^ 2) ≤ Real.sqrt u := Real.sqrt_le_sqrt hL4C
      have h5 : Real.sqrt (4 * C ^ 2) = 2 * C := by
        rw [show (4 : ℝ) * C ^ 2 = (2 * C) ^ 2 by ring]
        exact Real.sqrt_sq (by linarith)
      linarith
    have hCu : C * log u ≤ u := by
      have h6 : C * log u ≤ C * (2 * Real.sqrt u) :=
        mul_le_mul_of_nonneg_left hlogu (le_of_lt hC0)
      have h7 : C * (2 * Real.sqrt u) = (2 * C) * Real.sqrt u := by ring
      have h8 : (2 * C) * Real.sqrt u ≤ Real.sqrt u * Real.sqrt u :=
        mul_le_mul_of_nonneg_right hsqu (le_of_lt hsq0)
      have h9 : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt (le_of_lt hu0)
      linarith
    have h10 : log (u ^ C) = C * log u := Real.log_rpow hu0 C
    have h11 : log (u ^ C) ≤ log x := by rw [h10]; exact hCu
    have h12 : (0 : ℝ) < u ^ C := Real.rpow_pos_of_pos hu0 C
    exact (Real.log_le_log_iff h12 hx0).mp h11
  have hx'2x : x' ≤ 2 * x := by simp only [hx'def]; linarith
  have hlogx' : log x' ≤ 2 * log x := by
    have h1 : log x' ≤ log (2 * x) :=
      Real.log_le_log (by simp only [hx'def]; linarith) hx'2x
    have h2 : log (2 * x) = log 2 + log x := Real.log_mul two_ne_zero (ne_of_gt hx0)
    have h3 : log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
      linarith
    nlinarith
  set n : ℕ := ⌊x⌋₊ with hndef
  set K : ℕ := ⌊B⌋₊ with hKdef
  have hnx : (n : ℝ) ≤ x := Nat.floor_le (le_of_lt hx0)
  have hKB : (K : ℝ) ≤ B := Nat.floor_le hB0
  have hend : ((n : ℝ) + K) ≤ x' := by simp only [hx'def]; linarith
  have hOx' : O x' ≤ M₀ := by
    have h1 : ‖O x'‖ ≤ M * ‖(1 : ℝ → ℝ) x'‖ := hMx
    simp only [Pi.one_apply, norm_one, mul_one] at h1
    have h2 : O x' ≤ ‖O x'‖ := le_abs_self _
    have h3 : M ≤ M₀ := le_max_left _ _
    calc O x' ≤ ‖O x'‖ := h2
    _ ≤ M := h1
    _ ≤ M₀ := h3
  have hFx' : ((F x' : ℕ) : ℝ) ≤ log x' ^ M₀ := by
    have h1 : ((F x' : ℕ) : ℝ) ≤ log x' ^ O x' := hevx
    have h2 : log x' ^ O x' ≤ log x' ^ M₀ :=
      Real.rpow_le_rpow_of_exponent_le hlogx'1 hOx'
    linarith
  have hcmp : log x' ^ M₀ < (K : ℝ) := by
    have h1 : log x' ^ M₀ ≤ (2 * log x) ^ M₀ :=
      Real.rpow_le_rpow (le_trans zero_le_one hlogx'1) hlogx' hM₀0
    have h2 : (2 * log x) ^ M₀ = 2 ^ M₀ * log x ^ M₀ :=
      Real.mul_rpow (by norm_num) (le_of_lt hlogx0)
    have h3 : B = log x ^ M₀ * log x := by
      simp only [hBdef, hCdef]
      rw [Real.rpow_add hlogx0, Real.rpow_one]
    have h4 : (1 : ℝ) ≤ log x ^ M₀ := by
      have := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ log x by linarith) hM₀0
      rwa [Real.rpow_zero] at this
    have h5 : (K : ℝ) > B - 1 := by
      have := Nat.lt_floor_add_one B
      simp only [hKdef]; linarith
    nlinarith [h4, hL2M, Real.rpow_nonneg (le_of_lt hlogx0) M₀]
  have hFK : F x' < K := by exact_mod_cast lt_of_le_of_lt hFx' hcmp
  obtain ⟨a, b, hab, haIoc, hbIoc, htab⟩ := pair_of_long_block hFK hend
  refine ⟨a, b, hab, ?_, ?_, htab⟩
  · constructor
    · have h1 : (n : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast Nat.succ_le_of_lt haIoc.1
      have h2 : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
      linarith
    · have h1 : (a : ℝ) ≤ (n : ℝ) + K := by exact_mod_cast haIoc.2
      linarith
  · constructor
    · have h1 : (n : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hbIoc.1
      have h2 : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
      linarith
    · have h1 : (b : ℝ) ≤ (n : ℝ) + K := by exact_mod_cast hbIoc.2
      linarith

/- ### The equivalence -/

/-- The two phrasings of Erdős #945 are equivalent — the content of
formal-conjectures' `erdos_945.variants.equivalence`. -/
theorem equivalence : Erdos945Prop ↔ Erdos945Constant :=
  ⟨prop_imp_constant, constant_imp_prop⟩



end Erdos945
