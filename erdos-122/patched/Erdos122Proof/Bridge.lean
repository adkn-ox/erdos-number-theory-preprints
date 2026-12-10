module

public import Erdos122Proof
public import FormalConjecturesForMathlib.Data.Set.Density

/-!
# First descents and the definitions in Formal Conjectures PR 6654

This module identifies the open-interval set cardinality and the relative density
on all natural numbers with the finite counts in Henriksson's classification.
-/

@[expose] public section

namespace ShiftedClustering
open Filter
open scoped Topology

/-- Count the indices of an open shifted interval with the PR's set cardinality. -/
theorem ncard_window (f : ℕ → ℕ) (F : ℕ → ℝ) (x : ℕ) :
    {n : ℕ | (x : ℝ) < (n + f n : ℕ) ∧ ((n + f n : ℕ) : ℝ) < x + F x}.ncard =
      hits f x (F x) := by
  have he : {n : ℕ | (x : ℝ) < (n + f n : ℕ) ∧ ((n + f n : ℕ) : ℝ) < x + F x} =
      (window f x (F x) : Set ℕ) := by
    ext n
    exact mem_window.symm
  rw [he, Set.ncard_coe_finset]
  rfl

private noncomputable def proportion (S : Set ℕ) (n : ℕ) : ℝ :=
  ((prefixSet S n).card : ℝ) / n

private theorem pr_proportion (S : Set ℕ) (n : ℕ) :
    S.partialDensity Set.univ n = proportion S n := by
  have he : S ∩ Set.Iio n = (prefixSet S n : Set ℕ) := by
    ext i
    exact (and_comm : (i ∈ S ∧ i < n) ↔ _).trans mem_prefixSet.symm
  simp [Set.partialDensity, he, proportion]

private theorem complement_proportion (S : Set ℕ) :
    ∀ᶠ n : ℕ in atTop, proportion Sᶜ n = 1 - proportion S n := by
  classical
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hcard : (prefixSet S n).card + (prefixSet Sᶜ n).card = n := by
    simpa [prefixSet] using
      Finset.card_filter_add_card_filter_not (s := Finset.range n) (p := fun i => i ∈ S)
  have hc : ((prefixSet S n).card : ℝ) + (prefixSet Sᶜ n).card = n := by exact_mod_cast hcard
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp only [proportion]
  rw [show ((prefixSet Sᶜ n).card : ℝ) = n - (prefixSet S n).card by linarith,
      sub_div, div_self hn']

/-- The PR's density-one predicate is precisely density zero of the complement. -/
theorem density_one_iff (S : Set ℕ) :
    S.HasDensity 1 ↔ Tendsto (fun n : ℕ => ((prefixSet Sᶜ n).card : ℝ)/n) atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => S.partialDensity Set.univ n) atTop (𝓝 1) ↔
    Tendsto (proportion Sᶜ) atTop (𝓝 0)
  simp only [pr_proportion]
  have complement (E : Set ℕ) (a : ℝ) (h : Tendsto (proportion E) atTop (𝓝 a)) :
      Tendsto (proportion Eᶜ) atTop (𝓝 (1-a)) :=
    (tendsto_const_nhds.sub h).congr' (by
      filter_upwards [complement_proportion E] with n hn
      exact hn.symm)
  exact ⟨fun h => by simpa using complement S 1 h,
    fun h => by simpa using complement Sᶜ 0 h⟩

/-- Both definitions permit the same single exceptional set for the quotient limit. -/
theorem density_one_ratio_iff (F : ℕ → ℝ) (f : ℕ → ℕ) :
    (∃ S : Set ℕ, S.HasDensity 1 ∧
      Tendsto (fun n : ℕ => F n / (f n : ℝ)) (atTop ⊓ 𝓟 S) (𝓝 0)) ↔ RatioSmall F f := by
  constructor
  · rintro ⟨S,hS,hF⟩
    exact ⟨Sᶜ,(density_one_iff S).mp hS,by simpa using hF⟩
  · rintro ⟨E,hE,hF⟩
    exact ⟨Eᶜ,(density_one_iff Eᶜ).mpr (by simpa using hE),hF⟩

/-- The classification with the PR's actual natural density and set cardinality. -/
theorem classification_with_pr_definitions (f : ℕ → ℕ) :
    (∀ F : ℕ → ℝ, Tendsto F atTop atTop →
      (∃ S : Set ℕ, S.HasDensity 1 ∧
        Tendsto (fun n : ℕ => F n / (f n : ℝ)) (atTop ⊓ 𝓟 S) (𝓝 0)) →
      ∀ C : ℝ, ∃ᶠ x in atTop, C * F x <
        ({n : ℕ | (x : ℝ) < (n + f n : ℕ) ∧ ((n + f n : ℕ) : ℝ) < x + F x}.ncard : ℝ)) ↔
      R f = ⊤ := by
  rw [← clusters_iff_R_top]
  simp only [density_one_ratio_iff, ncard_window, Clusters, admissible_iff, FrequentAbove,
    frequently_atTop, and_imp]

end ShiftedClustering
