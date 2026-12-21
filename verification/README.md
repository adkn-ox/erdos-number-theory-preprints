# Erdős 945 verification results

**Adam Henriksson** · [JSP-000786](https://github.com/TheJustinSunPrize/awards/blob/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e/problems/catalog-0701-0800.md#JSP-000786) · 21 December 2026

The clean build, statement checks, axiom audit and kernel replay passed for [proof commit `55b0df7fe15195a4302e24d91bdf1a61ada5054b`](https://github.com/adkn-ox/erdos-number-theory-preprints/commit/55b0df7fe15195a4302e24d91bdf1a61ada5054b). The [GitHub Actions job](https://github.com/adkn-ox/erdos-number-theory-preprints/actions/runs/50768629277/job/156665505533) checked out this exact commit and verified the Git tree identifier computed from the [Zenodo v2 archive](https://zenodo.org/records/25479876). This report records a contributor check. Independent mathematical review and prize assessment remain pending.

## Scope

If $F(X)$ is the maximum length of a run of consecutive positive integers up to $X$ with pairwise distinct divisor counts, then $F(X)\le (660\log X/\log\log X)^2$ for $\log X\ge 4400^2$.

The [two targets](https://github.com/adkn-ox/erdos-number-theory-preprints/blob/55b0df7fe15195a4302e24d91bdf1a61ada5054b/erdos-945/Integration/Beal.lean#L38-L43) give an exponent of 2 in both [reference formulations](https://github.com/google-deepmind/formal-conjectures/blob/280e5a84ca27025aa43f8cc96d3ff972b7f4a3d6/FormalConjectures/ErdosProblems/945.lean#L34-L67). The [checks](https://github.com/adkn-ox/erdos-number-theory-preprints/blob/55b0df7fe15195a4302e24d91bdf1a61ada5054b/erdos-945/Verify.lean#L5-L23) expand the supremum and interval statements. Neither target requires the separate fourth-power hypothesis.

## Checks

| Check | Result |
| --- | --- |
| Source integrity | All 816 project files match the public archive. The 778 bundled OpenAI files match [the upstream revision](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI). |
| Statement comparison | The definitions of `τ`, `F`, `Erdos945Prop` and `Erdos945Constant` and both target types match the cited Formal Conjectures version after whitespace normalization. |
| Lean | The [build script](https://github.com/adkn-ox/erdos-number-theory-preprints/blob/55b0df7fe15195a4302e24d91bdf1a61ada5054b/erdos-945/scripts/verify.sh) ran successfully with the pinned [toolchain](https://github.com/adkn-ox/erdos-number-theory-preprints/blob/55b0df7fe15195a4302e24d91bdf1a61ada5054b/erdos-945/lean-toolchain) and [manifest](https://github.com/adkn-ox/erdos-number-theory-preprints/blob/55b0df7fe15195a4302e24d91bdf1a61ada5054b/erdos-945/lake-manifest.json). |
| Axioms | All 19 declarations in [Verify.lean](https://github.com/adkn-ox/erdos-number-theory-preprints/blob/55b0df7fe15195a4302e24d91bdf1a61ada5054b/erdos-945/Verify.lean) report exactly `propext`, `Classical.choice` and `Quot.sound`. |
| Kernel replay | `leanchecker` replayed all 23 modules under `ErdosLean` and `Integration` against their compiled imports. |
| Supplement | Both rational calculation scripts passed, including the 3,157 local recursion checks. The supplementary calculations are separate from the formal proof. |

[Build and reproduction instructions](https://github.com/adkn-ox/erdos-number-theory-preprints/blob/55b0df7fe15195a4302e24d91bdf1a61ada5054b/VERIFICATION.md#reproduction) · [Project documentation](https://github.com/adkn-ox/erdos-number-theory-preprints/blob/55b0df7fe15195a4302e24d91bdf1a61ada5054b/erdos-945/README.md)

## Selected axiom output

```text
'Erdos945.erdos_945' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos945.erdos_945.variants.constant' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos945.quadratic_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

<details>
<summary>Build summary, statement checks and all axiom lists</summary>

The following excerpts omit timestamps, progress messages and runner setup.

```text
Lean (version 4.34.1, x86_64-unknown-linux-gnu, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)
Build completed successfully (5082 jobs).
OAI.NumberTheory.Beal.Spectral.inequality : OAI.NumberTheory.Beal.Spectral.SpectralInequality
Erdos945.large_prime_powers {n H r : ℕ} {X : ℝ} (hx : 4 ≤ log X) (hl : 1 ≤ log (log X)) (hn : ↑n + ↑H ≤ X)
(hs : log X ≤ ↑H) (hr : 2 ≤ r) :
∑ p ∈ Erdos945.tailPrimes n H (16 * √↑H), ↑(Erdos945.hits n H r p) ≤ 640 * √↑H * Erdos945.scale X
Erdos945.value_packing {n H B : ℕ} {X T : ℝ} (hx : 1 < log X) (hn : ↑n + ↑H ≤ X) (hB : 1 ≤ B) (ht : 0 ≤ T) :
↑(Erdos945.distinct n H) ≤
10 * Erdos945.scale X * ↑B ^ 2 + ↑H / ↑B + ↑B * T + ∑ p ∈ Erdos945.tailPrimes n H T, ↑(Erdos945.hits n H 2 p)
Erdos945.packing {X u : ℝ} {n H : ℕ} (hx : 1 < log X) (hn : ↑n + ↑H ≤ X) (hu : 1 ≤ u) :
u * ↑(Erdos945.distinct n H) ≤ u * Erdos945.inc n H 4 + Erdos945.inc n H 2 + 18 * u ^ 2 * Erdos945.scale X
Erdos945.finite_run_bound {X : ℝ} (hX : 0 < X) (hh : 4400 ^ 2 ≤ log X) : ↑(Erdos945.F X) ≤ (660 * Erdos945.scale X) ^ 2
Erdos945.quadratic_bound : ∀ᶠ (X : ℝ) in atTop, ↑(Erdos945.F X) ≤ (660 * Erdos945.scale X) ^ 2
Erdos945.subquadratic_log : (fun X => ↑(Erdos945.F X)) =o[atTop] fun X => log X ^ 2
Erdos945.pairs_in_short_intervals :
∀ᶠ (X : ℝ) in atTop,
∃ a b,
a ≠ b ∧
↑a ∈ Set.Icc X (X + (1321 * Erdos945.scale X) ^ 2) ∧
↑b ∈ Set.Icc X (X + (1321 * Erdos945.scale X) ^ 2) ∧ Erdos945.τ a = Erdos945.τ b
Erdos945.erdos_945 : Erdos945.Erdos945Prop
Erdos945.erdos_945.variants.constant : Erdos945.Erdos945Constant
Erdos945.erdos_945.variants.equivalence : Erdos945.Erdos945Prop ↔ Erdos945.Erdos945Constant
Erdos945.distinct_values {X : ℝ} {n H : ℕ} (hx : 4 ≤ log X) (hl : 1 ≤ log (log X)) (hn : ↑n + ↑H ≤ X)
(hs : log X ≤ ↑H) : ↑(Erdos945.distinct n H) / ↑H ≤ 18 / ↑H ^ (1 / 4) + 650 * Erdos945.scale X / √↑H
Erdos945.vanishing_fraction.{u_1} {α : Type u_1} {l : Filter α} (X : α → ℝ) (n H : α → ℕ) (hx : Tendsto X l atTop)
(hn : ∀ᶠ (i : α) in l, ↑(n i) + ↑(H i) ≤ X i) (hs : Tendsto (fun i => ↑(H i) / Erdos945.scale (X i) ^ 2) l atTop) :
Tendsto (fun i => ↑(Erdos945.distinct (n i) (H i)) / ↑(H i)) l (nhds 0)
Erdos945.match_values (s : Finset ℕ) :
∃ P, Erdos945.Matching s P ∧ s.card ≤ 2 * P.card + (Finset.image Erdos945.τ s).card
Erdos945.matching_bound {X : ℝ} {n H : ℕ} (hx : 4 ≤ log X) (hl : 1 ≤ log (log X)) (hn : ↑n + ↑H ≤ X) (hs : log X ≤ ↑H) :
∃ P,
Erdos945.Matching (Finset.Ioc n (n + H)) P ∧ 1 - 2 * ↑P.card / ↑H ≤ 18 / ↑H ^ (1 / 4) + 650 * Erdos945.scale X / √↑H
Erdos945.fourth_of_small_shift (htest : Erdos945.SmallShiftTest) : Erdos945.FourthPowerTest
Erdos945.fourth_root_bound (test : Erdos945.FourthPowerTest) :
∀ᶠ (X : ℝ) in atTop, ↑(Erdos945.F X) ≤ (1800 * Erdos945.scale X) ^ (4 / 3)
Erdos945.fourth_root_pairs (test : Erdos945.FourthPowerTest) :
∀ᶠ (x : ℝ) in atTop,
∃ a b,
a ≠ b ∧
↑a ∈ Set.Icc x (x + (3601 * Erdos945.scale x) ^ (4 / 3)) ∧
↑b ∈ Set.Icc x (x + (3601 * Erdos945.scale x) ^ (4 / 3)) ∧
Erdos945.τ a = Erdos945.τ b ∧ (3601 * Erdos945.scale x) ^ (4 / 3) ≤ log x ^ (4 / 3)
Erdos945.order_bound (hs : Erdos945.SmallShiftTest) :
∀ᶠ (X : ℝ) in atTop, ↑(Erdos945.F X) ≤ (12844 * Erdos945.scale X) ^ (4 / 3)
'OAI.NumberTheory.Beal.Spectral.inequality' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos945.large_prime_powers' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos945.value_packing' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos945.packing' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos945.finite_run_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos945.quadratic_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos945.subquadratic_log' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos945.pairs_in_short_intervals' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos945.erdos_945' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos945.erdos_945.variants.constant' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos945.erdos_945.variants.equivalence' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos945.distinct_values' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos945.vanishing_fraction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos945.match_values' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos945.matching_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos945.fourth_of_small_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos945.fourth_root_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos945.fourth_root_pairs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos945.order_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
Verified the axiom lists of 19 declarations.
```

</details>

<details>
<summary>Kernel replay</summary>

```text
replaying Integration.Metric
replaying Integration.Fourth
replaying Integration.Preprint945
replaying Integration.SquareBudget
replaying Integration.Quadratic
replaying Integration.Cost
replaying Integration.Density
replaying Integration.Vanishing
replaying Integration.Weights
replaying Integration.Flags
replaying Integration.PrimeCost
replaying Integration.Beal
replaying Integration.Matching
replaying Integration.Pair
replaying Integration.Stability
replaying ErdosLean
replaying ErdosLean.ScaleTest
replaying ErdosLean.Incidence
replaying ErdosLean.Packing
replaying ErdosLean.ValuePacking
replaying ErdosLean.Runs
replaying ErdosLean.Labels
replaying ErdosLean.SquareDivisors
```

</details>
