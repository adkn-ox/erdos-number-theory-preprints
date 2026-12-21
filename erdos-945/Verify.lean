import ErdosLean

open Filter Real

example : ∃ O : ℝ → ℝ, O =O[atTop] (1 : ℝ → ℝ) ∧
    ∀ᶠ x in atTop, Erdos945.F x ≤ log x ^ O x :=
  Erdos945.erdos_945

example : ∀ᶠ x : ℝ in atTop,
    ((sSup {k : ℕ | ∃ n : ℕ, (n:ℝ) + k ≤ x ∧
        (Set.Ioc n (n+k)).InjOn (fun m => m.divisors.card)} : ℕ) : ℝ) ≤
          (660 * (log x / log (log x)))^2 :=
  Erdos945.quadratic_bound

example : ∀ᶠ x : ℝ in atTop, ∃ a b : ℕ, a ≠ b ∧
    (a:ℝ) ∈ Set.Icc x (x + log x ^ (2:ℝ)) ∧ (b:ℝ) ∈ Set.Icc x (x + log x ^ (2:ℝ)) ∧
    a.divisors.card = b.divisors.card :=
  Erdos945.pair_square Erdos945.quadratic_bound

example {X : ℝ} (hX : 0 < X) (hx : 4400^2 ≤ log X) :
    (Erdos945.F X : ℝ) ≤ (660 * (log X / log (log X)))^2 :=
  Erdos945.finite_run_bound hX hx

example {X : ℝ} {n H : ℕ} (hx : 4 ≤ log X) (hl : 1 ≤ log (log X))
    (hn : (n:ℝ) + H ≤ X) (hs : log X ≤ H) :
    (((Finset.Ioc n (n+H)).image (fun m => m.divisors.card)).card : ℝ) / H ≤
      18 / (H:ℝ)^((1:ℝ)/4) + 650 * (log X / log (log X)) / √(H:ℝ) :=
  Erdos945.distinct_values hx hl hn hs

example : ∀ᶠ x : ℝ in atTop, ∃ a b : ℕ, a ≠ b ∧
    (a:ℝ) ∈ Set.Icc x (x + (1321 * (log x / log (log x)))^2) ∧
    (b:ℝ) ∈ Set.Icc x (x + (1321 * (log x / log (log x)))^2) ∧
    a.divisors.card = b.divisors.card :=
  Erdos945.pairs_in_short_intervals

/-- The extra assumption is shown explicitly down to primality and divisibility. -/
example (test : ∀ᶠ X : ℝ in atTop, ∀ n H : ℕ,
    (n:ℝ) + H ≤ X → log X ≤ H → (H:ℝ) ≤ (660 * (log X / log (log X)))^2 →
    ∀ u : ℝ, 1 ≤ u → u^4 = (H:ℝ) →
      ∑ p ∈ ((Finset.Icc 2 (n+H)).filter Nat.Prime).filter (fun p : ℕ => 2*u < (p:ℝ)),
        ((((Finset.Ioc n (n+H)).filter (fun m : ℕ => p^4 ∣ m)).card : ℝ) * log p) ≤
          160*u*log X) :
    (∀ᶠ X : ℝ in atTop, (Erdos945.F X:ℝ) ≤
      (1800 * (log X / log (log X)))^((4:ℝ)/3)) ∧
    (∀ᶠ x : ℝ in atTop, ∃ a b : ℕ, a ≠ b ∧
      (a:ℝ) ∈ Set.Icc x (x + (3601 * (log x / log (log x)))^((4:ℝ)/3)) ∧
      (b:ℝ) ∈ Set.Icc x (x + (3601 * (log x / log (log x)))^((4:ℝ)/3)) ∧
      a.divisors.card = b.divisors.card ∧
      (3601 * (log x / log (log x)))^((4:ℝ)/3) ≤ (log x)^((4:ℝ)/3)) :=
  ⟨Erdos945.fourth_root_bound test, Erdos945.fourth_root_pairs test⟩

example {X : ℝ} {n H : ℕ} (hx : 4 ≤ log X) (hl : 1 ≤ log (log X))
    (hn : (n:ℝ)+H ≤ X) (hs : log X ≤ H) :
    ∃ P : Finset (Finset ℕ),
      ((∀ p ∈ P, p ⊆ Finset.Ioc n (n+H) ∧ p.card = 2 ∧
        (p.image (fun m => m.divisors.card)).card = 1) ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint p q)) ∧
      1 - (2 * (P.card:ℝ)) / H ≤ 18 / (H:ℝ)^((1:ℝ)/4) +
        650 * (log X / log (log X)) / √(H:ℝ) :=
  Erdos945.matching_bound hx hl hn hs

#check OAI.NumberTheory.Beal.Spectral.inequality
#check Erdos945.large_prime_powers
#check Erdos945.value_packing
#check Erdos945.packing
#check Erdos945.finite_run_bound
#check Erdos945.quadratic_bound
#check Erdos945.subquadratic_log
#check Erdos945.pairs_in_short_intervals
#check Erdos945.erdos_945
#check Erdos945.erdos_945.variants.constant
#check Erdos945.erdos_945.variants.equivalence
#check Erdos945.distinct_values
#check Erdos945.vanishing_fraction
#check Erdos945.match_values
#check Erdos945.matching_bound
#check Erdos945.fourth_of_small_shift
#check Erdos945.fourth_root_bound
#check Erdos945.fourth_root_pairs
#check Erdos945.order_bound

#print axioms OAI.NumberTheory.Beal.Spectral.inequality
#print axioms Erdos945.large_prime_powers
#print axioms Erdos945.value_packing
#print axioms Erdos945.packing
#print axioms Erdos945.finite_run_bound
#print axioms Erdos945.quadratic_bound
#print axioms Erdos945.subquadratic_log
#print axioms Erdos945.pairs_in_short_intervals
#print axioms Erdos945.erdos_945
#print axioms Erdos945.erdos_945.variants.constant
#print axioms Erdos945.erdos_945.variants.equivalence
#print axioms Erdos945.distinct_values
#print axioms Erdos945.vanishing_fraction
#print axioms Erdos945.match_values
#print axioms Erdos945.matching_bound
#print axioms Erdos945.fourth_of_small_shift
#print axioms Erdos945.fourth_root_bound
#print axioms Erdos945.fourth_root_pairs
#print axioms Erdos945.order_bound
