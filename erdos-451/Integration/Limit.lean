import Integration.OpenAI

open Real Filter
open scoped Topology
namespace Erdos451

/-- An asymptotic formulation of the upper bound. -/
theorem log_little_o :
    (fun k : ℕ => log (least k : ℝ)) =o[atTop] (fun k : ℕ => (k : ℝ)) := by
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  obtain ⟨K,hK⟩ := erdos_451.upper_bound ε hε
  filter_upwards [eventually_ge_atTop K] with k hk
  have ht := two_mul_lt_least k
  have h₁ : (1:ℝ) ≤ least k := by exact_mod_cast (show 1 ≤ least k by omega)
  simp only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (Real.log_nonneg h₁)]
  exact ((Real.log_lt_iff_lt_exp (by linarith : 0 < (least k:ℝ))).mpr (hK k hk)).le

theorem log_ratio_tendsto_zero :
    Tendsto (fun k : ℕ => log (least k : ℝ) / (k:ℝ)) atTop (𝓝 0) :=
  log_little_o.tendsto_div_nhds_zero

/-- A direct witness statement containing no project-specific definitions. -/
theorem subexponential_witness (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∃ n : ℕ, 2*k < n ∧ (n:ℝ) < exp (ε*k) ∧
      ∀ p : ℕ, p.Prime → k < p → p < 2*k →
        ¬ p ∣ ∏ i ∈ Finset.Icc 1 k, (n-i) := by
  obtain ⟨K,hK⟩ := erdos_451.upper_bound ε hε
  filter_upwards [eventually_ge_atTop K] with k hk
  obtain ⟨ha,hb⟩ := (admissible_iff_source _ _).mp (least_admissible k)
  exact ⟨least k,ha,hK k hk,hb⟩

end Erdos451
