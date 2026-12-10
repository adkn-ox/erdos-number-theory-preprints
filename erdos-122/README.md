# A first-descent criterion for Erdős problem 122

Adam Henriksson, *Clustering in shifted arithmetic sequences*, v1, 8 December 2026.
Theorem 1 characterizes every natural-valued shift in the formulation proposed
in Formal Conjectures PR #6654. A shift has the property exactly when its spectrum
of obstructed first-descent slopes is unbounded. The criterion is defined from
the shift alone. The target quantifies over every real-valued width tending to
infinity and small relative to the shift on one set of natural density one.
[Manuscript and source, Zenodo v1](https://doi.org/10.5281/zenodo.24964066) · [Proposed statement and discussion](https://github.com/google-deepmind/formal-conjectures/pull/6654)

The Lean target is `Erdos122.erdos_122`. Its complete transitive axiom list is
`propext`, `Classical.choice`, and `Quot.sound`. The paper also gives a sharp
minimax value and an attaining width. The PR integration presented here proves
the classification part of Theorem 1. Its four sibling arithmetic variants retain
the upstream placeholders. The classification is independent of them.
[Problem file](patched/FormalConjectures/ErdosProblems/122.lean) · [First-descent proof](patched/Erdos122Proof.lean) · [Density and count equivalences](patched/Erdos122Proof/Bridge.lean) · [Type and axiom check](patched/Verify6654.lean)

## Reproduction

Run these commands from this directory on a machine with Git, Bash, and elan.
They build the changed problem and verification target on Lean 4.33.1 with the
original dependency manifest, check the exact equality, and replay the compiled
declarations. The separate audit expands the quantifiers and checks the constant-one shift.

```bash
bundle="$PWD"
git init formal-conjectures
cd formal-conjectures
git remote add origin https://github.com/google-deepmind/formal-conjectures.git
git fetch --depth 1 origin 4626aa830337c431b4440326bb6a557b83aa6b46
git checkout --detach FETCH_HEAD
git apply --check "$bundle/erdos122-pr6654.patch"
git apply "$bundle/erdos122-pr6654.patch"
lake exe cache get
bash "$bundle/verify.sh"
cp "$bundle/verification/PrizeStatementAudit.lean" .
cp "$bundle/verification/lakefile.audit.toml" .
lake -f lakefile.audit.toml --wfail build +PrizeStatementAudit
```

[Fresh compilation and kernel-replay transcript](verification/clean-build.log) · [Expanded statement and example](verification/PrizeStatementAudit.lean) · [Supplemental audit transcript](verification/statement.log)

## Scope and attribution

Formal Conjectures PR #6654 is a proposed interpretation. The 1997 New Zealand
paper, Problem 2, pp. 155–156, discusses the existence of intervals and compares
their width with a normal-order scale. The Lean proposition quantifies over all
admissible widths, with no existence premise. For the constant-one shift it holds
vacuously even though every nonnegative-width window contains at most its width in
shifted values. The proof of this example is included in the supplemental audit.
A related Lean density criterion by Plasma AI was public on 1 December 2026.
[Primary source](https://web.archive.org/web/20231014023058id_/https://www.thebookshelf.auckland.ac.nz/docs/NZJMaths/nzjmaths026/nzjmaths026-02-001.pdf) · [Reviewer’s scope question](https://github.com/google-deepmind/formal-conjectures/pull/6654) · [Earlier proof by Plasma AI](https://github.com/plasma-ai/erdos-122/tree/42262e6487c1194663435bba37e844311d397395)

Adam Henriksson is the named author of the manuscript, which identifies itself as
an AI-generated draft. OpenAI Codex produced the Lean formalization of this criterion
and the supplemental checks in collaboration with Henriksson. AItoBit proposed
the upstream statement. The recorded checks were part of submission preparation.

The upstream project license is included in [UPSTREAM-LICENSE](UPSTREAM-LICENSE).
