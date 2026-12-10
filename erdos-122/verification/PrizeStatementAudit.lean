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
module

public import FormalConjectures.ErdosProblems.«122»

/- An independent check of the PR's quantifiers and a boundary case. -/
public section

open Filter Topology
namespace PrizeStatementAudit

/-- The PR's main theorem with every window condition and tail quantifier displayed. -/
theorem expanded (f : ℕ → ℕ) :
    (∀ F : ℕ → ℝ, Tendsto F atTop atTop →
      (∃ S : Set ℕ, S.HasDensity 1 ∧ Tendsto (fun n => F n / (f n : ℝ))
        (atTop ⊓ 𝓟 S) (𝓝 0)) →
      ∀ C : ℝ, ∀ b : ℕ, ∃ x ≥ b, C * F x <
        ({n : ℕ | (x : ℝ) < (n + f n : ℕ) ∧ ((n + f n : ℕ) : ℝ) < x + F x}.ncard : ℝ))
      ↔ ShiftedClustering.R f = ⊤ := by
  have he : {g : ℕ → ℕ | Erdos122.Erdos122Property g} =
      {g : ℕ → ℕ | ShiftedClustering.R g = ⊤} := Erdos122.erdos_122
  have hf := Set.ext_iff.mp he f
  change Erdos122.Erdos122Property f ↔ ShiftedClustering.R f = ⊤ at hf
  simpa only [Erdos122.Erdos122Property, Erdos122.RatioTendsToZeroAlmostAll,
    Erdos122.count, frequently_atTop] using hf

/-- For the constant-one shift the two assumptions on the width are incompatible. -/
theorem no_width_for_one (F : ℕ → ℝ) (hg : Tendsto F atTop atTop) :
    ¬ Erdos122.RatioTendsToZeroAlmostAll F (fun _ => 1) := by
  rintro ⟨S, hS, h⟩
  have small : Tendsto F (atTop ⊓ 𝓟 S) (𝓝 0) := by simpa using h
  have freq : ∃ᶠ n in atTop, n ∈ S := Nat.frequently_atTop_iff_infinite.mpr
    (Nat.infinite_of_hasDensity_pos hS one_ne_zero)
  apply freq
  filter_upwards [hg.eventually_ge_atTop 1,
    eventually_inf_principal.mp ((tendsto_order.mp small).2 1 zero_lt_one)] with n hge hlt hn
  exact (not_lt_of_ge hge) (hlt hn)

/-- As a result, the constant-one shift satisfies the PR's property. -/
theorem one_has_property : Erdos122.Erdos122Property (fun _ => 1) := by
  intro F hg hr
  exact (no_width_for_one F hg hr).elim

/-- Nevertheless its shifted values never outnumber the length of a positive window. -/
theorem one_window_bound (F : ℕ → ℝ) (x : ℕ) (hw : 0 ≤ F x) :
    (Erdos122.count (fun _ => 1) F x : ℝ) ≤ F x := by
  have countPrefix (y : ℕ) : ShiftedClustering.A (fun _ => 1) y = y := by
    have eq : ShiftedClustering.below (fun _ => 1) y = Finset.range y := by
      ext n
      simp only [ShiftedClustering.mem_below, Finset.mem_range]
      omega
    simp [ShiftedClustering.A, eq]
  unfold Erdos122.count
  rw [ShiftedClustering.ncard_window, ShiftedClustering.hits_formula, countPrefix, countPrefix,
    Nat.add_sub_cancel_left]
  by_cases hz : ⌈F x⌉₊ = 0
  · simpa [hz] using hw
  · rw [Nat.cast_sub (show 1 ≤ ⌈F x⌉₊ by omega), Nat.cast_one]
    linarith [Nat.ceil_lt_add_one hw]

#print axioms expanded
#print axioms one_has_property
#print axioms one_window_bound

end PrizeStatementAudit
