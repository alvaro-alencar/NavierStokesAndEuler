# Production integration of the combined IBP bounds

Based on merged PR #4 (4b56cc183a0e4e1971463c4e5efa72dd42e498bc). The research branch at ef3be4cd42b999f552df0f6ce87ee83ce2b4f141 proved all 44 declarations in [strict Lean run 48600517708](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48600517708). The separate-reference replay [48605259456](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48605259456) was in progress when this integration candidate was prepared. Its predecessor detected a point-type representation mismatch, not a failed Lean proof.

The new budget is m + 2p + min(p,1), i.e. m + 2p + 1 for p>=1 and m at p=0. The actual torus inverse and translated integrals, physical chart, cutoffs, locality, frequency gain and every pre-existing theorem statement are preserved. The direct Fourier power lemmas live below UniformFourierAlias in the import graph, the radial source and zero-loss real mean lemmas live in UniformFourierAlias, and the sharper fixed-fiber and moving physical estimates live in GaugeAliasDecay. Older three-order estimates are compatibility corollaries, and the all-order consumers use the new budgets. This avoids importing the research module from its own dependencies.

The integration candidate has not yet passed its CI. The workflow runs targeted compilation, the complete README lake build, an explicit audit of 52 declarations against the three standard axioms, and the pinned Comparator with genuine Landrun and Nanoda for both unchanged original Clay targets. The original challenge, dependencies and toolchain are unchanged. The independent replay on the separate research branch is not a substitute for this integration regression.

No stronger final PDE theorem, reduced final smoothness assumptions, literature priority, or optimality is claimed. The proof of the new bound in the exact code setting is established in the research branch, but the comparison with the manuscript's (8.10) still requires matching hypotheses and seminorms.

## Português

Integração candidata da perda m + 2p + min(p,1), preservando os enunciados anteriores e sem dependências circulares. As duas frentes de pesquisa foram combinadas e validadas em Lean; a certificação independente da referência e o novo CI integral ainda são necessários. A main permanece intacta até a revisão. Nenhum novo e-mail foi enviado.
