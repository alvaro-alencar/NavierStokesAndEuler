# Navier–Stokes proof audit

## Comece aqui / Start here

- [Caderno didático em português](CADERNO.md): narrativa matemática, figuras, provas elementares e mapa do código.
- [Laboratório interativo (HTML offline)](lab/index.html): baixe e abra no navegador. O visualizador do GitHub não executa JavaScript.
- [Primeiro candidato Lean](WeightInvThree.lean): majorante e seminorma verificados no [run #2](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48219769373); variante completa de quatro derivadas aguardando nova compilação.
- [Entrada de auditoria dos axiomas](ProofAudit.lean).

Os arquivos originais permanecem inalterados.

Base: upstream `main` at [f9e8bc5b](https://github.com/openai/NavierStokesAndEuler/commit/f9e8bc5b38b6e212696e8a30e3e91517af887bbd). The original statements and library files are unchanged. This is an independent research branch, not an assertion that the proof is correct or incorrect.

## Reproducible baseline

Use the repository's pinned Lean/Mathlib version (4.34.0-rc2).
```sh
lake exe cache get
lake build NavierStokes ComparatorChallenges
lake env lean audit/ProofAudit.lean
lake exe comparator ComparatorChallenges/NavierStokes.json
```
Comparator also requires landrun, lean4export and nanoda_bin on PATH, as documented upstream. Record exact commit, toolchain, command, exit status and output before and after any refactor. No added axioms, sorry/admit, weaker target statements, or stronger hypotheses in the final challenge are acceptable. The only permitted axioms in the challenge JSON are propext, Quot.sound, Classical.choice.

## NS-001 — Auxiliary torus inverse (paper Lemma 8.6, Eq. 8.19)

**Confirmed source-level discrepancy:** the paper uses a loss of m+4 derivatives; [inverse_finiteJets](../NavierStokes/SmoothFamilyTorusInverse.lean#L865) uses n+5. The generic `applyMultiplier_finiteJets` bound uses n+l+4; directional inversion has multiplier growth l=1. [SmoothFourierData.summable_weight_inv_four](../NavierStokes/SmoothFourierData.lean#L343) proves summability with exponent 4. This difference is not a counterexample to the final theorem.

Proposed isolated refactor: write and check a sharp lattice estimate with weight w(k)=1+|k₁|+|k₂|. For integer j≥1, exactly 4j lattice points satisfy |k₁|+|k₂|=j. Thus
```
Σ_k w(k)^(-3) = 1 + Σ_{j≥1} 4j/(1+j)^3
              ≤ 1 + 4 Σ_{j≥1} 1/(1+j)^2 < ∞.
```
With a Fourier multiplier growing like w(k)^l, n output derivatives and n+l+3 input derivatives yield exponent -3. For l=1 this gives n+4. The first isolated candidate uses a product of one-dimensional p-series, as explained in the Portuguese notebook. Check summability and the candidate seminorm estimate first; then inspect all coefficient moment and full-tensor jet estimates (including parameter derivatives) before sharpening the generic estimate. Preserve the old lemma as a compatibility wrapper until all callers pass. This is a proof strategy, not yet a Lean proof.

## NS-002 — Pressure flux (paper Eq. 10.19, p. 123)

Compare the paper's bound C_T R^(-1)[(B_R+1)B_R^(1/2)+R^(-3/4)B_R^(3/4)] with [canonicalCutoffFlux_bound](../NavierStokes/R3/PressureFlux.lean#L516) and [exists_uniform_actual_pressure_flux_bound](../NavierStokes/R3/PressureFlux.lean#L576). The formal code uses a different expression involving the weighted dissipation root A_R, and the same R^(-7/4) B_R^(3/4) commutator term.

Next check: reconstruct the estimates independently, show that all powers of A_R in the formal bound are below 2 after weighted Sobolev, and compare the hypotheses used by the final uniqueness proof. Different intermediate bounds can be valid; equivalence is not assumed.

## NS-003 — Correction cycle (paper Proposition 9.6, Lemmas 9.7–9.8)

Start with [ActualIterationLedger](../NavierStokes/ActualIterationLedger.lean), [ActualCyclePreservation](../NavierStokes/ActualCyclePreservation.lean#L817) and [ActualCycleResidualBounds](../NavierStokes/ActualCycleResidualBounds.lean). The arithmetic ledger explicitly does NOT prove existence of the correction cycles. The actual induction theorem `state_runInvariant` uses fixed B, N0 and a single threshold assumption, with j arbitrary; its induction advances sigma by 1/10. Verify initialization, preservation of every invariant, the existence and compatibility of the fields, common-domain and derivative-loss bounds, then summation. Do not mistake correct exponent arithmetic for an analytic existence proof.

## Acceptance criteria

- Baseline and modified formal challenge pass under the same permitted axioms.
- Every altered lemma has its original hypotheses or an explicitly documented stronger result.
- Each mathematical claim is tied to source locations and reproducible evidence.
- A failed build or unverified candidate remains marked as such; no claimed refutation or validation by inspection alone.

Current status: source inspection, paper-to-code mapping, a didactic notebook, an offline interactive lab, and an isolated Lean candidate are recorded. The Stage I Lean candidate passed on run 48219769373; the new Stage II candidate is pending. Comparator has not been executed. No core theorem has been changed.

## Automated checks / Testes automatizados

- [Workflow isolado](../.github/workflows/proof-audit.yml): runs the interactive lab smoke test, validates SVG XML, and checks the isolated Lean candidate. Run 48219769373 completed successfully for both jobs at commit d66f2911. The expanded Stage II is awaiting CI.
- [Lab smoke test](lab/smoke-test.mjs): run with `node audit/lab/smoke-test.mjs`. The actual embedded JavaScript passed eight equivalent checks with a minimal DOM; the committed Node smoke test also passed in CI. This is not a full browser-rendering test.
- See the [verification log](CADERNO.md#8-registro-de-verificações-iniciais). The original Comparator challenge has not been executed.

## Stage II: full joint jet estimate

The same isolated file now includes `ProofAudit.FourDerivativeInverse.inverse_finiteJets_four`, a candidate with the same statement as the original `inverse_finiteJets` except for `n + 4` replacing `n + 5`. The implementation adapts the original joint-jet induction, retains the same inverse, and is not yet compiler-verified. See [the proof narrative and verification record](CADERNO.md#9-marco-formal-etapa-i-validada-etapa-ii-implementada).
