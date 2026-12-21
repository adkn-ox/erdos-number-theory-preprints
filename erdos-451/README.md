# Short Intervals in Erdős Problem 451

Subexponential gaps between consecutive admissible integers  
Adam Henriksson

- [Preprint](Preprint/Erdos451.pdf) and [LaTeX source](Preprint/Erdos451.tex)
- [Supplement](Supplement/Erdos451-supplement.pdf) and [LaTeX source](Supplement/Erdos451-supplement.tex)
- [Formal statements and axiom checks](Verify.lean)

## Verifying the main paper

From the extracted `Erdos451` directory, use Git, [Elan](https://github.com/leanprover/elan), Bash, Python 3 and either `sha256sum` or `shasum`. The first run downloads the specified Lean toolchain and Mathlib dependencies.

```sh
lake exe cache get
bash scripts/verify.sh
LEAN_NUM_THREADS=2 lake env leanchecker -v ErdosLean Integration
```

The first command downloads the Mathlib cache. The script checks the hashes of 522 OpenAI source files, runs `lake build` and elaborates `Verify.lean`. It checks that the 15 listed declarations use only `propext`, `Classical.choice` and `Quot.sound`. The last command replays the 25 project modules against their compiled imports. To reduce memory usage, run `export LEAN_NUM_THREADS=2` before building.

The project uses Lean 4.34.1 and Mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612`. The files required from [OpenAI release 383](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md) are included under `OAI`. See [NOTICE](NOTICE) for the source revisions and credits.

## Locating the statements

Use the prefix `Erdos451.` for the declarations in this table. Run `lake env lean Verify.lean` after building to see the statements and their hypotheses.

| Problem 451 | Lean declarations |
| --- | --- |
| Theorem 1.1 | `gap_and_count` |
| Corollary 1.2 | `uniform_count`, `erdos_451.upper_bound`, `log_ratio_tendsto_zero` |
| Proposition 2.1 | `release383_jacobian`, `gcd_bound` |
| Theorem 3.1 | `finite_lists` |
| Corollary 3.2 | `proportional_lists` |
| Lemma 4.1 | `split_scale` |
| Lemma 4.2 | `Sieve.nonvanishing`, `Sieve.translated_hit` |
| Corollary 6.1 | `weighted_lists` |

Theorem 1.1 uses one value of `D` for every starting point and interval length. In `Verify.lean`, division by `D` in the inequality for the count is natural number division, so the quotient is rounded down.

## Checking the supplement

*Error terms for prime avoidance in short intervals*

The supplementary proofs are outside the Lean formalization. The calculations below check their finite steps.

Use Python 3.9 or later and a C++17 compiler supporting signed 128-bit integers. Run the following in a subshell from the project directory.

```sh
(
  set -e
  cd Supplement
  python3 verify_aux.py
  g++ -O3 -std=c++17 verify451.cpp -o verify451
  ./verify451 > regenerated.txt
  cmp trace.txt regenerated.txt
  python3 check_trace.py regenerated.txt
)
```

The Python scripts use only the standard library. The first checks rational estimates and density parameters. The C++ program recomputes the local inequalities. The four columns of a certificate row give the sample index, the sum of the cell exponents, the certified radius and the right endpoint. A successful `cmp` produces no output.

The last script checks all 98 triples in Appendix A against the C++ source, reads the sample table in Section 4, and verifies the bounds and coverage for the three ranges. It checks 992 samples for existence, 467 for counting and 289 for the mean square. Run the C++ program as well as both Python scripts to verify the finite calculation in Theorem 1.1 of the supplement.

## Rebuilding the PDFs

With TeX Live and latexmk installed, run the following from the project directory.

```sh
(cd Preprint && latexmk -pdf -interaction=nonstopmode -halt-on-error Erdos451.tex)
(cd Supplement && latexmk -pdf -interaction=nonstopmode -halt-on-error Erdos451-supplement.tex)
```
