# Production integration of the combined IBP bounds

Based on merged PR #4 (4b56cc183a0e4e1971463c4e5efa72dd42e498bc). The research branch at ef3be4cd42b999f552df0f6ce87ee83ce2b4f141 proved all 44 declarations in [strict Lean run 48600517708](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48600517708). The separate-reference replay [48605259456](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48605259456) subsequently passed all twelve selected statements. Its predecessor detected a point-type representation mismatch, not a failed Lean proof.

The new budget is m + 2p + min(p,1), i.e. m + 2p + 1 for p>=1 and m at p=0. The actual torus inverse and translated integrals, physical chart, cutoffs, locality, frequency gain and every pre-existing theorem statement are preserved. The direct Fourier power lemmas live below UniformFourierAlias in the import graph, the radial source and zero-loss real mean lemmas live in UniformFourierAlias, and the sharper fixed-fiber and moving physical estimates live in GaugeAliasDecay. Older three-order estimates are compatibility corollaries, and the all-order consumers use the new budgets. This avoids importing the research module from its own dependencies.

The integration candidate at d04073eb6af0acbe0a5e464fdb83176714cb507e passed its complete CI on 10 December 2026: [48614098957](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48614098957). The workflow runs targeted compilation, the complete README lake build, an explicit audit of 52 declarations against the three standard axioms, and the pinned Comparator with genuine Landrun and Nanoda for both unchanged original Clay targets. The original challenge, dependencies and toolchain are unchanged. The independent replay on the separate research branch is not a substitute for this integration regression.

No stronger final PDE theorem, reduced final smoothness assumptions, literature priority, or optimality is claimed. The proof of the new bound in the exact code setting is established in the research branch, but the comparison with the manuscript's (8.10) still requires matching hypotheses and seminorms.

## Português

Integração candidata da perda m + 2p + min(p,1), preservando os enunciados anteriores e sem dependências circulares. As duas frentes de pesquisa foram combinadas e validadas em Lean. A certificação independente da referência, o build integral, a auditoria de axiomas e a regressão Comparator/Nanoda dos dois alvos originais foram aprovados na revisão d04073eb6af0acbe0a5e464fdb83176714cb507e. A main permanece intacta até a revisão. Nenhum novo e-mail foi enviado.

## Final integration verification (10 December 2026)

- [Integrated build and axiom audit, job 149394069517](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48614098957/job/149394069517): success, including the full README build and the original target declarations.
- [Independent original-target Comparator/Nanoda regression, job 149464941747](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48614098957/job/149464941747): success, including the genuine Landrun sandbox and both unchanged Clay target statements.
- [Independent research statement audit 48605259456](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48605259456): success.

These results certify the integration revision above, not a new PDE result or the stronger m+2p endpoint. The latter is a separate research branch. No merge or upstream PR is authorized by this status update.

## Endpoint integration, stage 1: analytic core relocation (11 December 2026)

The stronger endpoint m+2p and its sharpness were strictly checked on the separate research branch, and all nine selected exact statements passed independent kernel replay [48700479999](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48700479999) at cff382b87b66c96aee43dbf70d781990061a0478. This stage relocates only its five analytic core modules (Oscillatory, Dyadic, Scalar, Reconstruction, Jet) into NavierStokes/Endpoint. Their proof bodies and mathematical statements are copied from that exact revision, with local imports and namespace names adjusted and the 79 print-axiom commands moved to a separate audit file. The proof code is not a new derivation. No older production statement, original challenge, dependency or toolchain is changed. In particular the existing m+2p+min(p,1) consumer chain still runs unchanged.

The integration workflow now explicitly builds the relocated core, re-elaborates each of the five modules with warningAsError=true, checks all 79 declarations with the same three-axiom allowlist, and retains all earlier targeted, full-build, 52-declaration and original-target Comparator/Nanoda checks. This is a candidate integration commit, not a passed regression. The ambient slow-fiber proof currently imports GaugeAliasDecay for its fiberShell definition; it must be moved without creating a cycle before the physical endpoint is wired into the existing consumers. Centering lemmas already present in this branch should be reused, not duplicated. No new sharpness or scientific priority assertion is made.
