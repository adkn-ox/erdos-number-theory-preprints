# Erdős 451 verification results

**Adam Henriksson** · [JSP-000366](https://github.com/TheJustinSunPrize/awards/blob/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e/problems/catalog-0301-0400.md#JSP-000366) · 21 December 2026

The clean build, statement checks, axiom audit and kernel replay passed for [proof commit `b405c57aa48d55d9c86f7141d64426eedc28b659`](https://github.com/adkn-ox/erdos-number-theory-preprints/commit/b405c57aa48d55d9c86f7141d64426eedc28b659). The [GitHub Actions job](https://github.com/adkn-ox/erdos-number-theory-preprints/actions/runs/50768613090/job/156665451434) checked out this exact commit and verified the Git tree identifier computed from the [Zenodo v2 archive](https://zenodo.org/records/25479656). This report records a contributor check. Independent mathematical review and prize assessment remain pending.

## Scope

For every $\varepsilon>0$ and all sufficiently large $k$, the least admissible integer $n_k$ satisfies $n_k<\exp(\varepsilon k)$. The same bound holds for the gaps between consecutive admissible integers.

The [upper bound](https://github.com/adkn-ox/erdos-number-theory-preprints/blob/b405c57aa48d55d9c86f7141d64426eedc28b659/erdos-451/Integration/OpenAI.lean#L13-L16) is the open part of the [reference statement](https://github.com/google-deepmind/formal-conjectures/blob/280e5a84ca27025aa43f8cc96d3ff972b7f4a3d6/FormalConjectures/ErdosProblems/451.lean#L264-L286). The lower bound is due to van Doorn and Tang. The [witness check](https://github.com/adkn-ox/erdos-number-theory-preprints/blob/b405c57aa48d55d9c86f7141d64426eedc28b659/erdos-451/Verify.lean#L5-L13) expands the prime restriction and product.

## Checks

| Check | Result |
| --- | --- |
| Source integrity | All 564 project files match the public archive. The 522 bundled OpenAI files match [the upstream revision](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI). |
| Statement comparison | The definitions of `primeWindow`, `block`, `Admissible` and `least` and the type of the upper-bound theorem match the cited Formal Conjectures version after whitespace normalization. |
| Lean | The [build script](https://github.com/adkn-ox/erdos-number-theory-preprints/blob/b405c57aa48d55d9c86f7141d64426eedc28b659/erdos-451/scripts/verify.sh) ran successfully with the pinned [toolchain](https://github.com/adkn-ox/erdos-number-theory-preprints/blob/b405c57aa48d55d9c86f7141d64426eedc28b659/erdos-451/lean-toolchain) and [manifest](https://github.com/adkn-ox/erdos-number-theory-preprints/blob/b405c57aa48d55d9c86f7141d64426eedc28b659/erdos-451/lake-manifest.json). |
| Axioms | All 15 declarations in [Verify.lean](https://github.com/adkn-ox/erdos-number-theory-preprints/blob/b405c57aa48d55d9c86f7141d64426eedc28b659/erdos-451/Verify.lean) report exactly `propext`, `Classical.choice` and `Quot.sound`. |
| Kernel replay | `leanchecker` replayed all 25 modules under `ErdosLean` and `Integration` against their compiled imports. |
| Supplement | The regenerated integer trace matched the published trace byte for byte. All 98 parameter triples and the three coverage checks passed. The supplementary calculations are separate from the formal proof. |

[Build and reproduction instructions](https://github.com/adkn-ox/erdos-number-theory-preprints/blob/b405c57aa48d55d9c86f7141d64426eedc28b659/VERIFICATION.md#reproduction) · [Project documentation](https://github.com/adkn-ox/erdos-number-theory-preprints/blob/b405c57aa48d55d9c86f7141d64426eedc28b659/erdos-451/README.md)

## Selected axiom output

```text
'Erdos451.erdos_451.upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos451.gap_and_count' depends on axioms: [propext, Classical.choice, Quot.sound]
```

<details>
<summary>Build summary, statement checks and all axiom lists</summary>

The following excerpts omit timestamps, progress messages and runner setup.

```text
Lean (version 4.34.1, x86_64-unknown-linux-gnu, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)
Build completed successfully (4628 jobs).
Erdos451.release383_jacobian : OAI.NumberTheory.Vojta.Geometry.Boundary.RationalLogJacobianBound
Erdos451.gcd_bound : Erdos451.GcdBound
Erdos451.finite_lists (m B : ℕ) (hm : 3 ≤ m) :
∃ M A,
∀ (S : Finset ℕ),
(∀ p ∈ S, Nat.Prime p) →
∀ (c : ℕ → ℤ) (T : Finset ℤ) (t b : ℝ),
(∀ z ∈ T, |↑z| ≤ rexp (Erdos451.mass S - t)) →
(∀ z ∈ T, Erdos451.Fits B S c b z) →
3 * Erdos451.mass S + (↑m - 2) * (↑m * b) + A < (↑m + 1) * t → T.card ≤ M
Erdos451.proportional_lists (B : ℕ) (η : ℝ) (hη : 0 < η) :
∃ β,
0 < β ∧
∃ M s₀,
∀ (S : Finset ℕ),
(∀ p ∈ S, Nat.Prime p) →
s₀ ≤ Erdos451.mass S →
∀ (c : ℕ → ℤ) (T : Finset ℤ),
(∀ z ∈ T, |↑z| ≤ rexp ((1 - η) * Erdos451.mass S)) →
(∀ z ∈ T, Erdos451.Fits B S c (β * Erdos451.mass S) z) → T.card ≤ M
Erdos451.weighted_lists (A η : ℝ) (hη : 0 < η) :
∃ M s₀,
∀ (S : Finset ℕ),
(∀ p ∈ S, Nat.Prime p) →
s₀ ≤ Erdos451.mass S →
∀ (c : ℕ → ℤ) (T : Finset ℤ),
(∀ z ∈ T, |↑z| ≤ rexp ((1 - η) * Erdos451.mass S)) →
(∀ z ∈ T,
∃ a,
(∀ p ∈ S, z ≡ c p * a p [ZMOD ↑p]) ∧ ∑ p ∈ S, log ↑p * log (1 + |↑(a p)|) ≤ A * Erdos451.mass S) →
T.card ≤ M
Erdos451.Sieve.nonvanishing {S : Finset ℕ} {R L N B M j : ℕ} {C U t b δ : ℝ}
(s : Erdos451.Sieve S R L N B M j C U t b δ) (a : ℕ) : ∑ f, Erdos451.term L R a N f ≠ 0
Erdos451.Sieve.translated_hit {S : Finset ℕ} {R L N B M j : ℕ} {C U t b δ : ℝ}
(s : Erdos451.Sieve S R L N B M j C U t b δ) {k : ℕ} (hr : 0 < R) (wide : ∀ p ∈ S, k + 7 * L < p)
(other : ∀ p ∈ Erdos451.primeWindow k, p ∉ S → p ∣ R) (x : ℕ) :
∃ n, x < n ∧ n ≤ x + R * (2 * k + N) ∧ Erdos451.Admissible k n
Erdos451.split_scale {η : ℝ} (hη : 0 < η) :
∃ C,
2 ≤ C ∧
∀ᶠ (k : ℕ) in atTop,
∃ L, 0 < L ∧ ↑(Erdos451.modulus (Erdos451.bot k L)) ≤ rexp (η * ↑k) ∧ ∀ p ∈ Erdos451.top k L, ↑p ≤ C * ↑L
Erdos451.erdos_451.upper_bound (ε : ℝ) : 0 < ε → ∃ K, ∀ (k : ℕ), K ≤ k → ↑(Erdos451.least k) < rexp (ε * ↑k)
Erdos451.log_little_o : (fun k => log ↑(Erdos451.least k)) =o[atTop] fun k => ↑k
Erdos451.log_ratio_tendsto_zero : Tendsto (fun k => log ↑(Erdos451.least k) / ↑k) atTop (nhds 0)
Erdos451.subexponential_witness (ε : ℝ) (hε : 0 < ε) :
∀ᶠ (k : ℕ) in atTop,
∃ n,
2 * k < n ∧ ↑n < rexp (ε * ↑k) ∧ ∀ (p : ℕ), Nat.Prime p → k < p → p < 2 * k → ¬p ∣ ∏ i ∈ Finset.Icc 1 k, (n - i)
Erdos451.uniform_gaps (ε : ℝ) (hε : 0 < ε) :
∀ᶠ (k : ℕ) in atTop, ∃ D, 0 < D ∧ ↑D < rexp (ε * ↑k) ∧ ∀ (x : ℕ), ∃ n, x < n ∧ n ≤ x + D ∧ Erdos451.Admissible k n
Erdos451.gap_and_count (ε : ℝ) (hε : 0 < ε) :
∀ᶠ (k : ℕ) in atTop,
∃ D,
0 < D ∧
↑D < rexp (ε * ↑k) ∧
(∀ (x : ℕ), ∃ n, x < n ∧ n ≤ x + D ∧ Erdos451.Admissible k n) ∧ ∀ (x N : ℕ), N / D ≤ Erdos451.hitCount k x N
Erdos451.uniform_count (α δ : ℝ) (hα : 0 < α) (hδ : 0 < δ) :
∀ᶠ (k : ℕ) in atTop, ∀ (x N : ℕ), rexp (α * ↑k) ≤ ↑N → ↑N / rexp (δ * ↑k) < ↑(Erdos451.hitCount k x N)
'Erdos451.release383_jacobian' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos451.gcd_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos451.finite_lists' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos451.proportional_lists' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos451.weighted_lists' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos451.Sieve.nonvanishing' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos451.Sieve.translated_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos451.split_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos451.erdos_451.upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos451.log_little_o' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos451.log_ratio_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos451.subexponential_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos451.uniform_gaps' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos451.gap_and_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos451.uniform_count' depends on axioms: [propext, Classical.choice, Quot.sound]
Verified the axiom lists of 15 declarations.
```

</details>

<details>
<summary>Kernel replay</summary>

```text
replaying Integration.Preprint451
replaying Integration.Limit
replaying Integration.Uniform
replaying Integration.Germs
replaying Integration.Local
replaying Integration.Global
replaying Integration.Release
replaying Integration.Alignment
replaying Integration.OpenAI
replaying Integration.Charts
replaying Integration.Intervals
replaying Integration.WeightedLists
replaying ErdosLean
replaying ErdosLean.Asymptotic
replaying ErdosLean.PrimeSplit
replaying ErdosLean.ShortLists
replaying ErdosLean.Phase
replaying ErdosLean.Expansion
replaying ErdosLean.Sieve
replaying ErdosLean.Upper
replaying ErdosLean.Window
replaying ErdosLean.Support
replaying ErdosLean.Separation
replaying ErdosLean.Kernel
replaying ErdosLean.Frequencies
```

</details>
