import Integration.Intervals

/-! Finite and asymptotic forms of the prime avoidance results. -/

namespace Erdos451
open Real Filter Finset

/-- The list theorem with the rational Jacobian input discharged. -/
theorem finite_lists (m B : ℕ) (hm : 3 ≤ m) :
    ∃ M : ℕ, ∃ A : ℝ, ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      ∀ (c : ℕ → ℤ) (T : Finset ℤ) (t b : ℝ),
      (∀ z ∈ T, |(z : ℝ)| ≤ exp (mass S - t)) →
      (∀ z ∈ T, Fits B S c b z) →
      3 * mass S + ((m : ℝ) - 2) * (m * b) + A < (m + 1 : ℝ) * t →
      T.card ≤ M :=
  short_lists gcd_bound m B hm

/-- For a fixed proportional saving a small proportional loss of primes
is allowed, independently for each row, uniformly in the multipliers. -/
theorem proportional_lists (B : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ β : ℝ, 0 < β ∧ ∃ M : ℕ, ∃ s₀ : ℝ,
      ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → s₀ ≤ mass S →
      ∀ (c : ℕ → ℤ) (T : Finset ℤ),
      (∀ z ∈ T, |(z : ℝ)| ≤ exp ((1-η) * mass S)) →
      (∀ z ∈ T, Fits B S c (β * mass S) z) → T.card ≤ M := by
  obtain ⟨m,β,hm,hβ,_,price⟩ := row_parameters η hη
  obtain ⟨M,A,lists⟩ := finite_lists m B hm
  refine ⟨β,hβ,M,max 1 A,?_⟩
  intro S hs hs' c T small fits
  obtain ⟨hs₁,hs₂⟩ := max_le_iff.mp hs'
  refine lists S hs c T (η * mass S) (β * mass S) ?_ fits ?_
  · simpa only [sub_mul,one_mul] using small
  · linarith [mul_lt_mul_of_pos_right price (show 0 < mass S by linarith)]

/-- A common gap length and an integer lower bound for every translate
and every length, even when N is below the asymptotic range. -/
theorem gap_and_count (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∃ D : ℕ, 0 < D ∧ (D:ℝ) < exp (ε * (k:ℝ)) ∧
      (∀ x : ℕ, ∃ n : ℕ, x < n ∧ n ≤ x + D ∧ Admissible k n) ∧
      ∀ x N : ℕ, N / D ≤ hitCount k x N := by
  filter_upwards [uniform_gaps ε hε] with k hk
  obtain ⟨D,hd,hD,hit⟩ := hk
  exact ⟨D,hd,hD,hit,count_of_gaps hit⟩

end Erdos451
