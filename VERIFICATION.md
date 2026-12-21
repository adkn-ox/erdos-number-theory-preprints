# Verification of Erdős problem 945

[Adam Henriksson](https://github.com/adkn-ox) · [ORCID](https://orcid.org/0009-0008-9510-3630) · [Zenodo v2](https://zenodo.org/records/25479876) · 21 December 2026

## Mathematical statement

If $F(X)$ is the maximum length of a run of consecutive positive integers up to $X$ with pairwise distinct divisor counts, then $F(X)\le (660\log X/\log\log X)^2$ for $\log X\ge 4400^2$.

Theorem 1.1 (p. 2) of the [preprint](erdos-945/Preprint/Erdos945.pdf) gives the result. The [definitions](erdos-945/ErdosLean/Runs.lean#L33-L48) and the targets in the [proof](erdos-945/Integration/Beal.lean#L38-L43) match the [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/280e5a84ca27025aa43f8cc96d3ff972b7f4a3d6/FormalConjectures/ErdosProblems/945.lean#L34-L67) after whitespace normalization.

The declarations [`Erdos945.erdos_945` and `Erdos945.erdos_945.variants.constant`](erdos-945/Integration/Beal.lean#L38-L43) give the power bound and a pair of distinct integers with equal divisor counts in $[x,x+(\log x)^2]$ for every sufficiently large real $x$. Both use exponent 2. The [finite estimate](erdos-945/Integration/Preprint945.lean#L17) specifies the threshold.

The main results are unconditional. The extra fourth-power hypothesis in Theorem 4.1 concerns a stronger exponent. The equivalence of the two formulations follows [Jonathan Kleid’s proof](https://github.com/jkleid/erdos945-equivalence/blob/a8ec707e749946646455ecd749afd45169098840/Erdos945Equivalence.lean).

## Reproduction

The [Lean toolchain](erdos-945/lean-toolchain) is 4.34.1. The [Lake manifest](erdos-945/lake-manifest.json) pins Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612` and eight transitive dependencies. Starting at the root of a fresh checkout of the [erdos-945-lean branch](https://github.com/adkn-ox/erdos-number-theory-preprints/tree/erdos-945-lean), run

```sh
cd erdos-945
export LEAN_NUM_THREADS=2
lake exe cache get
bash scripts/verify.sh
lake env leanchecker -v ErdosLean Integration
```

The [script](erdos-945/scripts/verify.sh) verifies the source inventory, builds the project and runs [Verify.lean](erdos-945/Verify.lean). The file checks the types of the results and prints the axioms of 19 declarations. The script rejects a missing report or any axiom outside `propext`, `Classical.choice` and `Quot.sound`. The last command replays the 23 project modules against their compiled imports.

## Source and attribution

| Contribution | Credit |
| --- | --- |
| Mathematical proof and Lean formalization of the polylogarithmic bound and interval result | Adam Henriksson ([adkn-ox](https://github.com/adkn-ox)) |
| Statement and definitions | [The Formal Conjectures Authors](https://github.com/google-deepmind/formal-conjectures/blob/280e5a84ca27025aa43f8cc96d3ff972b7f4a3d6/FormalConjectures/ErdosProblems/945.lean) |
| Equivalence proof | [Jonathan Kleid](https://github.com/jkleid/erdos945-equivalence/tree/a8ec707e749946646455ecd749afd45169098840) |
| Spectral inequality | [OpenAI, release 385](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean) |

The [preprint](erdos-945/Preprint/Erdos945.pdf) discloses AI assistance in the research, programs and drafting, principally GPT-6.3 Astra for the proof. [NOTICE](erdos-945/NOTICE) identifies the external sources and adaptations. Independent review is pending.

## Source integrity

The directory [erdos-945](erdos-945/) contains the unchanged contents of `Erdos945/` in the [published archive](https://zenodo.org/records/25479876/files/Erdos945.zip). All 778 bundled OpenAI files match their Git objects in the specified release.

| File or directory | Digest |
| --- | --- |
| Archive (SHA-256) | `f9b30ff99574ef9bda3f906bbee3f0645e9db60c64ff24c00f43919080d4548a` |
| Preprint (SHA-256) | `730c8a8b73e0e2d5c2e0f6efda7d7556195825886d4fa85fddffa563d0daf033` |
| Extracted project (Git tree) | `216fd962c59c45e155611c7e1713cf0da33436e6` |

Run `git rev-parse HEAD:erdos-945` from the repository root to reproduce the project tree identifier. The [supplement](erdos-945/Supplement/) has separate numerical checks and is outside the Lean proof.
