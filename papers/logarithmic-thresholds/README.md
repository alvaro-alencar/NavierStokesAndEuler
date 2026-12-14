# Sharp logarithmic thresholds for weighted quasiperiodic averages

Álvaro Coelho de Alencar Neto · [ORCID](https://orcid.org/0009-0007-6971-5935) · Working paper 0.2 · 14 December 2026

[Read the paper (PDF)](Thresholds.pdf) · [LaTeX source](Thresholds.tex) · [Lean lemmas](Endpoint.lean)

This preliminary manuscript studies continuous linear flows on a torus with a smooth compactly supported time weight of integral one. The full analytic argument awaits independent review.

## Main question

How does the rate change if the observable is fixed before choosing the velocity? For a fixed mean-zero $C^r$ observable and almost every velocity, Theorem 1 proposes the rate $o(T^{-P}(\log(eT))^b)$ uniformly in the initial angle for $P=(r+d/2)/(d-1)\ge 1$ and $b>P-1/2$. Section 5 constructs a single observable with divergent normalized limsup at equality. Section 6 gives the proposed critical upper estimate for $d=2r+2$, starting at $d=4$, $r=1$.

The exceptional set may depend on the observable. Theorem 2 treats uniform estimates with different exponents. The fixed-observable upper bound for $P<1$ remains outside this paper. No conclusion about PDE regularity is claimed.

## Reproduce the checks

Run from this directory with Lean 4.34.0-rc2 (Std only), Python 3 with NumPy, and a full TeX Live installation.

```sh
sha256sum -c SHA256SUMS
lean -DwarningAsError=true Endpoint.lean
python3 stress_endpoint.py
pdflatex -halt-on-error Thresholds.tex
pdflatex -halt-on-error Thresholds.tex
```

The checksum manifest covers the distributed files. Check it **before rebuilding** the PDF because TeX embeds build metadata.

- [Lean output](checks/lean.txt) lists dependencies for 16 lemmas on arithmetic, dyadic ranges and integer geometry. The Gram bound assumes a permutation exhibiting a nonzero minor. The pair inequality is over integers. The integration, lattice counts, limiting arguments and full theorems are not formalized.
- [Finite checks](checks/stress.txt) compare the Gram determinant with the sum of squared minors for four selected rows per shell at radii 4, 8 and 16 in dimension four. These tests cannot certify a uniform angular estimate.

This directory is self-contained and independent of the main Lean build. The manuscript discloses the role of AI assistance.
