# Erdős problems in number theory

**Adam Henriksson**

## Short Intervals in Erdős Problem 451

*Subexponential gaps between consecutive admissible integers* · [Zenodo v2](https://zenodo.org/records/25479656) · 21 December 2026

[Preprint](erdos-451/Preprint/Erdos451.pdf) · [Lean proof](erdos-451/Integration/OpenAI.lean#L13-L16) · [Project and build instructions](erdos-451/README.md) · [Verification](VERIFICATION.md)

For every $\varepsilon>0$ and all sufficiently large $k$, the least admissible integer $n_k$ satisfies $n_k<\exp(\varepsilon k)$. The same bound holds for the gaps between consecutive admissible integers.

The superpolynomial lower bound is due to [Wouter van Doorn and Quanyu Tang](https://arxiv.org/abs/2606.19863v2). The upper bound and the uniform interval estimate are the new results. The Fourier argument builds on [mrigankswork, §§1–2](https://github.com/mrigankswork/erdos451/blob/a0d017156fee5f64ae3ab5c01c41d0d86395721e/451_retry/451_reduction.md).

## Earlier preprints

| Erdős problem | Revised preprint, v1.1 | Source and verification | Earlier version |
| --- | --- | --- | --- |
| 856 | [Finite formulas for harmonic sums avoiding equal least common multiples](erdos-856/Erdos-856-harmonic-lcm.pdf) | [Proof and verification ZIP](erdos-856/Erdos-856-proof-and-verification.zip) | [Public v1](https://zenodo.org/records/24963758/files/Erdos-856-harmonic-lcm.pdf) |
| 450 | [Worst intervals for divisors between n and 2n](erdos-450/Erdos-450-divisor-windows.pdf) | [Proof and verification ZIP](erdos-450/Erdos-450-proof-and-verification.zip) | [Public v1](https://zenodo.org/records/24964119/files/Erdos-450-divisor-windows.pdf) |
| 538 | [Reciprocal mass with bounded prime multiplicities](erdos-538/Erdos-538-reciprocal-mass.pdf) | [Proof and verification ZIP](erdos-538/Erdos-538-proof-and-verification.zip) | [Public v1](https://zenodo.org/records/24963655/files/Erdos-538-reciprocal-mass.pdf) |
| 1143 | [Minimum coverage by prime multiples](erdos-1143/Erdos-1143-prime-coverage.pdf) | [Proof and verification ZIP](erdos-1143/Erdos-1143-proof-and-verification.zip) | [Public v1](https://zenodo.org/records/24964491/files/Erdos-1143-prime-coverage.pdf) |
| 361 | [Forbidden subset sums and periodic approximation](erdos-361/Erdos-361-forbidden-subset-sums.pdf) | [Proof and verification ZIP](erdos-361/Erdos-361-proof-and-verification.zip) | [Public v1](https://zenodo.org/records/24966433/files/Erdos-361-forbidden-subset-sums.pdf) |
| 36 | [A finite approximation to the Erdős minimum overlap constant](erdos-36/Erdos-36-minimum-overlap.pdf) | [Proof and verification ZIP](erdos-36/Erdos-36-proof-and-verification.zip) | [Public v1](https://zenodo.org/records/24968110/files/Erdos-36-minimum-overlap.pdf) |

Each ZIP contains the preprint and its LaTeX source, the finite certificates, verification programs and instructions. Run the following in the extracted directory with Python 3.10 or later.

```sh
python3 -I -B verification/verify.py
python3 -I -B verification/independent.py
```

The main results in these papers are unconditional. Supplementary results for Erdős #856, #450, #538 and #1143 assume the extended Riemann hypothesis for number fields as stated in `ExtendedRiemannHypothesis.lean` in the archive of Levent Alpöge and his collaborator. Those four papers indicate the particular theorem where that assumption enters. [Statements only, 7 December 2026](http://alpo.ge/statements_only.tar.gz)

These are computer-assisted proofs and require further verification and independent review. The research, the programs and a draft of each paper were developed with the assistance of AI models. The main AI contributions to the proofs came from GPT-6.2 Astra. The author is responsible for the content.
