# On Erdős Problem 945

A polylogarithmic upper bound for runs of distinct divisor counts  
Adam Henriksson

- [Preprint](Preprint/Erdos945.pdf) and [LaTeX source](Preprint/Erdos945.tex)
- [Supplement](Supplement/Erdos945-supplement.pdf) and [LaTeX source](Supplement/Erdos945-supplement.tex)
- [Formal statements and axiom checks](Verify.lean)

## Verifying the main paper

From the extracted `Erdos945` directory, use Git, [Elan](https://github.com/leanprover/elan), Bash, Python 3 and either `sha256sum` or `shasum`. The first run downloads the specified Lean toolchain and Mathlib dependencies.

```sh
lake exe cache get
bash scripts/verify.sh
LEAN_NUM_THREADS=2 lake env leanchecker -v ErdosLean Integration
```

The first command downloads the Mathlib cache. The script checks the hashes of 778 OpenAI source files, runs `lake build` and elaborates `Verify.lean`. It checks that the 19 listed declarations use only `propext`, `Classical.choice` and `Quot.sound`. The last command replays the 23 project modules against their compiled imports. To reduce memory usage, run `export LEAN_NUM_THREADS=2` before building.

The project uses Lean 4.34.1 and Mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612`. The files required from [OpenAI release 385](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md) are included under `OAI`. See [NOTICE](NOTICE) for the source revisions and credits.

## Locating the statements

Use the prefix `Erdos945.` for the declarations in this table. Run `lake env lean Verify.lean` after building to see the statements and their hypotheses.

| Problem 945 | Lean declarations |
| --- | --- |
| Theorem 1.1 | `finite_run_bound`, `quadratic_bound`, `subquadratic_log`, `pairs_in_short_intervals`, `erdos_945`, `erdos_945.variants.constant` |
| Theorem 1.2 | `distinct_values`, `vanishing_fraction`, `match_values`, `matching_bound` |
| Proposition 2.1 | `large_prime_powers` |
| Lemma 3.1 | `value_packing` |
| Theorem 4.1, conditional | `fourth_root_bound`, `fourth_root_pairs` |

Theorems 1.1 and 1.2 hold unconditionally. The two results in Theorem 4.1 take `FourthPowerTest` as a hypothesis. The corresponding example in `Verify.lean` writes out the sum over primes and the allowed range of interval lengths.

## Checking the supplement

*Fourth powers and repeated divisor counts*

The supplementary proofs are outside the Lean formalization. The calculations below check their finite steps.

The supplementary bound with constant 2.014 assumes the full absolute spectral height inequality over the rationals. Use Python 3.9 or later. Both programs use only the standard library.

```sh
python3 Supplement/verify945.py
python3 Supplement/check_pivots.py
```

The first program uses rational bounds for the integrals, the constant 2.014 and the deletion estimate in Corollary 5.2. The second compares 3,157 cases of the local recursion with the determinant formula. The general argument for that identity is in Section 2 of the supplement.

## Rebuilding the PDFs

With TeX Live and latexmk installed, run the following from the project directory.

```sh
(cd Preprint && latexmk -pdf -interaction=nonstopmode -halt-on-error Erdos945.tex)
(cd Supplement && latexmk -pdf -interaction=nonstopmode -halt-on-error Erdos945-supplement.tex)
```
