# Combined IBP: zero-loss mean and direct inverse powers

## Scope and exact budget

The two separately certified modules are copied byte-for-byte from commits a0fad820a33176a8c97c7fef62812e82d81e38d7 (13 declarations) and c0f9140ec96297dd7514be5f6a9c58a548f25051 (17 declarations). They are not yet integrated into existing production call sites.

The new combined budget is `m + 2*p + min p 1`. For positive p this is m + 2p + 1; for p=0 it is m. The endpoint p=0 is handled using the old exact zero-integration estimate, rather than imposing an unnecessary derivative. For p>=1 the multiplier-power proof uses the already certified first-power square bound and pointwise order-one bound. The zero-loss torus average supplies the remaining mean-subtraction estimate. All operators, source hypotheses, slow-fiber locality, and inverse-frequency gain remain unchanged.

## Verification

- [Zero-loss centering, 13/13](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48585774502).
- [Direct inverse powers, 17/17](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48585764106).
- New combined research module: 14 new declarations; 44 total explicit axiom checks; strict Lean and independent replay pending.
- Independent challenge: 12 statements derived separately from the merged PR #4 baseline signatures, changing only the theorem names and derivative budgets, with namespace/type qualification as needed. The challenge imports the unchanged baseline GaugeAliasDecay module and checks its full local import closure; it cannot import the research solution. The temporary placeholders exist only in the generated challenge. Comparator and Nanoda must accept the actual solution.

The module also tests the existing all-order mean and local band-jet conclusions with the sharper bounds. Their conclusions are not strengthened. No claim of lower regularity of the final PDE result or of priority in the literature is made. Comparison with the paper's (8.10) requires matching its actual norms and assumptions. Full production integration and original-target regression remain separate steps after the combined proof passes.

## Em português

As duas provas já aprovadas são combinadas com orçamento m + 2p + min(p,1). Quando p>0, chega-se à meta m + 2p + 1; quando p=0, não há perda de derivadas. O código de produção e a main ficam intactos. A nova combinação e a verificação independente ainda estão pendentes. Não se reivindica novidade matemática na literatura nem mudança na conclusão da EDP.
