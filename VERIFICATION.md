# Verification of Erdős problem 451

[Adam Henriksson](https://github.com/adkn-ox) · [ORCID](https://orcid.org/0009-0008-9510-3630) · [Zenodo v2](https://zenodo.org/records/25479656) · 21 December 2026

## Mathematical statement

For every $\varepsilon>0$ and all sufficiently large $k$, the least admissible integer $n_k$ satisfies $n_k<\exp(\varepsilon k)$. The same bound holds for the gaps between consecutive admissible integers.

Theorem 1.1 and Corollary 1.2 (pp. 1–2) of the [preprint](erdos-451/Preprint/Erdos451.pdf) give the result. The [definitions](erdos-451/ErdosLean/Window.lean#L40-L125) and the target in the [proof](erdos-451/Integration/OpenAI.lean#L13-L16) match the [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/280e5a84ca27025aa43f8cc96d3ff972b7f4a3d6/FormalConjectures/ErdosProblems/451.lean#L264-L286) after whitespace normalization.

The declaration [`Erdos451.erdos_451.upper_bound`](erdos-451/Integration/OpenAI.lean#L13-L16) concerns the least integer strictly above $2k$ for which no prime strictly between $k$ and $2k$ divides the product of the preceding $k$ integers. The [witness version](erdos-451/Integration/Limit.lean#L24) expands these conditions. The [gap and count theorem](erdos-451/Integration/Preprint451.lean#L37) uses one interval length for all starting points.

The superpolynomial lower bound is due to [Wouter van Doorn and Quanyu Tang](https://arxiv.org/abs/2606.19863v2). The upper bound and the uniform interval estimate are the new results. The Fourier argument builds on [mrigankswork, §§1–2](https://github.com/mrigankswork/erdos451/blob/a0d017156fee5f64ae3ab5c01c41d0d86395721e/451_retry/451_reduction.md).

## Reproduction

The [Lean toolchain](erdos-451/lean-toolchain) is 4.34.1. The [Lake manifest](erdos-451/lake-manifest.json) pins Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612` and eight transitive dependencies. Starting at the root of a fresh checkout of the [erdos-451-lean branch](https://github.com/adkn-ox/erdos-number-theory-preprints/tree/erdos-451-lean), run

```sh
cd erdos-451
export LEAN_NUM_THREADS=2
lake exe cache get
bash scripts/verify.sh
lake env leanchecker -v ErdosLean Integration
```

The [script](erdos-451/scripts/verify.sh) verifies the source inventory, builds the project and runs [Verify.lean](erdos-451/Verify.lean). The file checks the types of the results and prints the axioms of 15 declarations. The script rejects a missing report or any axiom outside `propext`, `Classical.choice` and `Quot.sound`. The last command replays the 25 project modules against their compiled imports.

## Source and attribution

| Contribution | Credit |
| --- | --- |
| Mathematical proof and Lean formalization of the upper bound and uniform gap estimate | Adam Henriksson ([adkn-ox](https://github.com/adkn-ox)) |
| Statement and definitions | [The Formal Conjectures Authors](https://github.com/google-deepmind/formal-conjectures/blob/280e5a84ca27025aa43f8cc96d3ff972b7f4a3d6/FormalConjectures/ErdosProblems/451.lean) |
| Logarithmic Jacobian inequality | [OpenAI, release 383](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean) |

The [preprint](erdos-451/Preprint/Erdos451.pdf) discloses AI assistance in the research, programs and drafting, principally GPT-6.3 Astra for the proof. [NOTICE](erdos-451/NOTICE) identifies the external sources and adaptations. Independent review is pending.

## Source integrity

The directory [erdos-451](erdos-451/) contains the unchanged contents of `Erdos451/` in the [published archive](https://zenodo.org/records/25479656/files/Erdos451.zip). All 522 bundled OpenAI files match their Git objects in the specified release.

| File or directory | Digest |
| --- | --- |
| Archive (SHA-256) | `454ae65464be8724fe71491b385ad1f17b04520d70aa673549696ef391bd2a2e` |
| Preprint (SHA-256) | `d48529b871b8fbb4e4d05ce19612e83423080a7834c1f8b215cd09da1c78662f` |
| Extracted project (Git tree) | `c4d2f53804917d02408ecf38f34d405b940bcb24` |

Run `git rev-parse HEAD:erdos-451` from the repository root to reproduce the project tree identifier. The [supplement](erdos-451/Supplement/) has separate numerical checks and is outside the Lean proof.
