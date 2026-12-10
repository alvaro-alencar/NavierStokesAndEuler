# Three-order integration-by-parts bounds

## Scope / Escopo

Based on merged PR #3 (`014a008f6bb27e77af8a9337a7c4426ceaab86e3`). The existing two-derivative torus inverse plus one radial derivative reduces the finite-jet budget from m + 6p to m + 3p for p repeated integration-by-parts steps. The four-order mean-subtraction allowance is unchanged, giving m + 3p + 4 for the physical and moving compact aliases. Old theorem names and statements remain compatibility corollaries. The all-order alias and local band-jet arguments consume the sharper estimates.

This is a strengthening of auxiliary estimates in the Lean implementation, not a new final PDE theorem, not a relaxation of the smoothness hypotheses, and not a claim of optimality or priority in the mathematical literature. The proof of the repeated IBP identity and the induction mechanism were already present; the change propagates the previously verified inverse estimate. In particular, equation (8.10) of the original manuscript already treats powers of the inverse directly and gives a budget m + 2p + 3 in its stated setting. A comparison must respect the norms, parameter dependence, and hypotheses; m + 3p is not uniformly sharper than m + 2p + 3.

Em português: a contribuição fortalece estimativas auxiliares do código Lean e preserva os enunciados antigos. Não modifica a conclusão da EDP nem reivindica ineditismo científico. A comparação com o artigo, especialmente (8.10), exige atenção às normas e às hipóteses.

## Reproducible verification / Verificação

All runs below completed successfully on 10 December 2026:

- [Isolated nine-estimate Lean audit, run 48438729340](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48438729340).
- [Integrated full build and independent original-target regression, run 48535568138](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48535568138), exact code commit `158eb1f9bd22f5d608cb08fedddca1d7ea2f0dac`: `lake build` succeeded (11,429 jobs); twelve strengthened estimates, two consumers and two original targets passed the explicit axiom allowlist (`propext`, `Classical.choice`, `Quot.sound`). The pinned Comparator accepted both original challenge targets using the Lean and Nanoda kernels. Final verification finished at 13:43 UTC.
- [Independent replay of the three downstream estimates, run 48535949624](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48535949624), commit `903641460789884b76db4773f8ac989600aeb8a9`. Relative to the integration commit, this branch adds only an audit workflow and documentation, with identical solution sources. The separate reference signatures exclude the solution module from their import closure. See [the independent workflow](https://github.com/alvaro-alencar/NavierStokesAndEuler/blob/903641460789884b76db4773f8ac989600aeb8a9/.github/workflows/three-order-ibp-independent.yml).

The twelve strengthened estimates and two consumers are listed in `audit/ThreeOrderIBPIntegrationAudit.lean`. The two original challenge statements and pinned dependencies were unchanged. Only the three downstream estimates received the separate-reference independent replay; the remaining estimates were checked by Lean and the axiom audit. These checks do not establish external peer review or acceptance by Clay.

## Further research (not certified)

1. Centering: differentiate the normalized torus average directly. For each fixed slow fiber the lifted mean should have a joint jet bound at the same order, and the centered field a bound with constant 2. This would remove the fixed +4.
2. Powers of the inverse: for p >= 1, the separated-symbol argument suggests a reciprocal 2p-power shell sum O(R^(2p)); weighting at order p+1 leaves a summable O(R^-2) bound. Together with p radial derivatives this suggests m + 2p + 1. Formalize the power multiplier identity, mixed jets, and uniform constants before claiming the result.
3. Investigate sharpness and the endpoint m + 2p; compare with classical small-divisor estimates and the manuscript before asserting originality.

These are separate research targets, not results of the certified patch. No second email has been sent as part of this integration.
