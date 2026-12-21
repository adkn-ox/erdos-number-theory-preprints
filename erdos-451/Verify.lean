import ErdosLean

open Filter Real

example : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    (Erdos451.least k : ℝ) < exp (ε * (k : ℝ)) :=
  Erdos451.erdos_451.upper_bound

example (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∃ n : ℕ, 2*k < n ∧ (n:ℝ) < exp (ε*k) ∧
      ∀ p : ℕ, p.Prime → k < p → p < 2*k →
        ¬ p ∣ ∏ i ∈ Finset.Icc 1 k, (n-i) :=
  Erdos451.subexponential_witness ε hε

example (α δ : ℝ) (hα : 0 < α) (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ x N : ℕ, exp (α * k) ≤ (N:ℝ) →
      (N:ℝ) / exp (δ * k) <
        (((Finset.Ioc x (x+N)).filter (Erdos451.Admissible k)).card : ℝ) :=
  Erdos451.uniform_count α δ hα hδ

example (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∃ D : ℕ, 0 < D ∧ (D:ℝ) < exp (ε*k) ∧
      (∀ x : ℕ, ∃ n : ℕ, x < n ∧ n ≤ x + D ∧ Erdos451.Admissible k n) ∧
      ∀ x N : ℕ, N / D ≤ ((Finset.Ioc x (x+N)).filter (Erdos451.Admissible k)).card :=
  Erdos451.gap_and_count ε hε

#check Erdos451.release383_jacobian
#check Erdos451.gcd_bound
#check Erdos451.finite_lists
#check Erdos451.proportional_lists
#check Erdos451.weighted_lists
#check Erdos451.Sieve.nonvanishing
#check Erdos451.Sieve.translated_hit
#check Erdos451.split_scale
#check Erdos451.erdos_451.upper_bound
#check Erdos451.log_little_o
#check Erdos451.log_ratio_tendsto_zero
#check Erdos451.subexponential_witness
#check Erdos451.uniform_gaps
#check Erdos451.gap_and_count
#check Erdos451.uniform_count

#print axioms Erdos451.release383_jacobian
#print axioms Erdos451.gcd_bound
#print axioms Erdos451.finite_lists
#print axioms Erdos451.proportional_lists
#print axioms Erdos451.weighted_lists
#print axioms Erdos451.Sieve.nonvanishing
#print axioms Erdos451.Sieve.translated_hit
#print axioms Erdos451.split_scale
#print axioms Erdos451.erdos_451.upper_bound
#print axioms Erdos451.log_little_o
#print axioms Erdos451.log_ratio_tendsto_zero
#print axioms Erdos451.subexponential_witness
#print axioms Erdos451.uniform_gaps
#print axioms Erdos451.gap_and_count
#print axioms Erdos451.uniform_count
