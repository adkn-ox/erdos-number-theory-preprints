# Erdős #187 · Admissible progression lengths

Adam Henriksson's 8 December 2026 manuscript characterizes the functions that prescribe a monochromatic arithmetic progression for one colour and infinitely many positive differences in every two-colouring. The Lean source was produced with OpenAI Codex. The original paper discloses its separate use of AI. [Zenodo v1](https://doi.org/10.5281/zenodo.24974745)

The main theorem is `Erdos187.erdos_187_set_answer`. It identifies the admissible functions by an explicit finite computation for each pair of bounds. `Erdos187.positive_iff_integer` proves that colouring the positive integers gives the same admissible set as colouring all integers. `Erdos187.no_maximal_slow_rate` proves that an admissible nondecreasing, unbounded, slowly varying rate has a majorant in the same class that exceeds it by unbounded factors.

The proposed Google DeepMind target takes a set-valued answer. `Erdos187Review.exact_set` checks the same mathematical quantifiers in a separate file with finite progression indices. The project is standalone and uses the cofinal quantifier on natural numbers in place of Mathlib's frequency notation. [Proposed statement, pinned revision](https://github.com/google-deepmind/formal-conjectures/blob/7d311c6839095529a272b2c18b842f478e0f5d1f/FormalConjectures/ErdosProblems/187.lean)

## Reproduction

From this directory, with Elan installed, run

```sh
lean --version
mkdir -p .build
lean --trust=0 -o .build/Erdos187.olean Erdos187.lean
LEAN_PATH=.build lean --trust=0 CheckStatement.lean
```

The pinned version is Lean 4.12.0. No third-party Lean packages are required. The output lists the transitive axiom dependencies of the seven main audit targets and the independent restatement. The recorded output is in `verification.txt`.

## Coverage

The Lean criterion exhausts finite binary colour words. The manuscript also gives a compressed parity-matrix test and a restricted Π⁰₂-hardness argument. Those additional proofs are outside the Lean development. Whether some fixed positive multiple of log d is universally guaranteed infinitely often remains open here. The project therefore seeks review of the admissible-set interpretation of the original question.
