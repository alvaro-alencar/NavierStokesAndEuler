# A two-derivative bound for the directional torus inverse
## Uma estimativa com perda de duas derivadas para o inverso direcional no toro

**Álvaro Coelho de Alencar Neto** — Independent researcher / Pesquisador independente  
Montes Claros, Minas Gerais, Brazil / Brasil  
9 December 2026 | AI-assisted formalization and independent proof audit

**Status:** technical research note, not peer reviewed. The central estimate is machine-checked. No claim of mathematical priority or of a new solution of the Millennium Prize Problem.

## 1. English

### Result and scope

For the fixed directions in OpenAI's Navier–Stokes Lean library, the same directional inverse admits a uniform finite-jet estimate with two extra derivative orders rather than five. Let \(P\) be a finite-dimensional real normed space, \(S\subset P\), and \(F:P\times\mathbb R^2\to\mathbb C\) be jointly smooth and unit-periodic in the torus variables. Write \(J_m(F;S)\) for the supremum of the norms of the full joint Fréchet derivatives of orders \(0,\ldots,m\) on \(S\times\mathbb R^2\). The actual Lean theorem is a bound with a finite input constant \(C\ge0\), not an assertion that all these suprema are finite on arbitrary sets.

For each of the two original directions \(d\) and each \(m\), there is \(K\ge0\), independent of \(F,S,C\), such that

\[
J_{m+2}(F;S)\le C \implies J_m(N_d^{-1}F;S)\le KC.
\]

The original formal theorem, at commit [f9e8bc5](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/SmoothFamilyTorusInverse.lean#L865), uses \(m+5\). The smoothness assumption remains \(C^\infty\). The zero Fourier mode is set to zero; for the equation \(N_d u=F\) one needs zero torus mean. This estimate concerns the auxiliary inverse, not the regularity of Navier–Stokes solutions themselves.

### Proof mechanism

Use \(w(k)=1+|k_1|+|k_2|\), \(\sigma_d(k)=v_d\cdot k\) and the multiplier \(a_d(k)=(2\pi i\sigma_d(k))^{-1}\) for \(k\ne0\), with \(a_d(0)=0\). The existing library proves \(|1/\sigma_d(k)|\le6w(k)\) for nonzero integer \(k\). Its two directions are \((1,1-\sqrt2)\) and \((\sqrt2-1,1)\).

1. **Separation.** For a finite set of nonzero frequencies with \(w(k)\le R\), the symbol values are separated from zero and from each other by at least \(\delta=(12R)^{-1}\), since \(\sigma_d(k)-\sigma_d(l)=\sigma_d(k-l)\) and \(w(k-l)\le w(k)+w(l)\).
2. **Quadratic small-divisor bound.** Split by sign, order the positive magnitudes, and bound the \(j\)-th magnitude on each side by \(j\delta\) from below. Thus \(\sum |\sigma_d(k)|^{-2}\le2\delta^{-2}\sum_{j\ge1}j^{-2}=O(R^2)\). The Lean proof uses an injective floor map rather than an ordering construction.
3. **Dyadic shells.** Multiplying by \(w(k)^{-4}\) on the shell \(R\le w(k)\le2R\) gives an \(O(R^{-2})\) bound. Summing dyadically proves \(B_d^2:=\sum |a_d(k)|^2w(k)^{-4}<\infty\).
4. **Fourier moments.** Parseval and the coefficient identities for pure spatial derivatives control \(\sum w(k)^{2(m+2)}|\widehat F(k)|^2\) by a constant times the squared finite-jet bound. Cauchy–Schwarz then yields
\[
\sum_k w(k)^m|a_d(k)\widehat F(k)|
\le B_d\left(\sum_k w(k)^{2(m+2)}|\widehat F(k)|^2\right)^{1/2}.
\]
5. **Joint jets.** The fixed multiplier commutes with parameter derivatives; torus derivatives multiply each mode by its corresponding frequency. The certified square-budget induction covers all joint Fréchet derivatives, with constants uniform in the source and the parameter set. Real, family and fiberwise bounds follow.

The separation and quadratic small-divisor technique is classical, with antecedents in Rüssmann (1975, 1976); we make no priority claim. The contribution is the stronger bound and its formal integration into this particular public library.

### Verification and reproducibility

- [Consolidated PR #2](https://github.com/alvaro-alencar/NavierStokesAndEuler/pull/2), merged into the author's fork. Clean code commit: [f7fb509](https://github.com/alvaro-alencar/NavierStokesAndEuler/commit/f7fb509cef12be620afae7c4c35da864bbdc9f0c).
- [Integrated regression audit](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48371577304): the Lean build and original two challenge targets passed Comparator and Nanoda. The new estimates' axiom checks reported only propext, Classical.choice and Quot.sound.
- [Independent central-theorem audit](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48396861225): the new theorem was compared against a separately specified statement, with 36 reference dependency modules checked by the workflow; both Lean's default kernel and Nanoda accepted the solution.
- The clean submission's non-audit/non-workflow files (2,674 files) matched the tested branch by Git blob hashes. The clean commit was not separately recompiled in these recorded runs.

**Limits.** The validation establishes the specified formal estimate under its stated hypotheses, not a human peer review of the entire original manuscript. The original forced breakdown claims are not replaced, the unforced problem is not resolved here, and no runtime or simulation-accuracy gains are asserted. Repeated integration-by-parts improvements are a separate research stage. No claim is made that two derivatives is optimal.

## 2. Português brasileiro

### Resultado e escopo

Para as duas direções fixas da biblioteca Lean de Navier–Stokes da OpenAI, o mesmo inverso direcional admite uma estimativa uniforme de jatos finitos com perda de duas ordens de derivação, em vez das cinco exigidas pelo teorema formal original. Seja \(P\) um espaço normado real de dimensão finita, \(S\subset P\) e \(F:P\times\mathbb R^2\to\mathbb C\) uma função conjuntamente suave e unitariamente periódica nas variáveis do toro. Denotamos por \(J_m(F;S)\) o supremo das normas das derivadas completas de Fréchet de ordem zero até \(m\), sobre \(S\times\mathbb R^2\). O teorema Lean formula esse controle mediante uma constante de entrada finita \(C\ge0\).

Para cada direção original \(d\) e cada \(m\), existe uma constante \(K\ge0\), independente de \(F,S,C\), tal que

\[
J_{m+2}(F;S)\le C \implies J_m(N_d^{-1}F;S)\le KC.
\]

A hipótese de suavidade infinita permanece. O modo de Fourier zero é removido; a identidade \(N_du=F\) exige média nula no toro. A estimativa é de um operador auxiliar, não de regularidade das soluções de Navier–Stokes.

### Demonstração resumida

Com o peso \(w(k)=1+|k_1|+|k_2|\), o símbolo \(\sigma_d(k)=v_d\cdot k\) e o multiplicador \(a_d(k)=(2\pi i\sigma_d(k))^{-1}\) nos modos não nulos, a desigualdade diofantina original garante \(|1/\sigma_d(k)|\le6w(k)\). A linearidade do símbolo implica que, numa bola \(w(k)\le R\), valores distintos estão separados entre si e do zero por pelo menos \((12R)^{-1}\). Separando os sinais, a soma dos quadrados dos recíprocos é dominada por uma série de expoente dois, dando \(O(R^2)\). Em cada coroa diádica, o peso \(w^{-4}\) reduz essa estimativa para \(O(R^{-2})\), cuja soma converge.

O controle quadrático dos coeficientes de Fourier por Parseval, combinado com Cauchy–Schwarz, permite controlar a série do inverso com derivadas espaciais até \(m+2\). A comutação das derivadas paramétricas e a indução sobre os jatos completos estendem o resultado às famílias suaves de dimensão finita. A técnica de pequenos divisores é clássica; a contribuição é a estimativa fortalecida e a integração formal verificada no projeto específico.

### Evidências e limites

O [PR nº 2](https://github.com/alvaro-alencar/NavierStokesAndEuler/pull/2) está mesclado ao fork pessoal. A [auditoria integrada](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48371577304) preservou os dois enunciados originais; a [auditoria independente do novo teorema central](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48396861225) foi aceita pelo Lean e pelo Nanoda, com os axiomas permitidos. Os arquivos matemáticos e dependências da versão consolidada foram conferidos por hash em relação à versão testada; não houve nova compilação específica desse commit nos testes citados.

Não reivindicamos ineditismo matemático, perda ótima, revisão por pares, nova solução do Problema do Milênio ou melhoria de desempenho em simulações. O estudo das estimativas subsequentes de integração por partes permanece separado.

## References / Referências

1. OpenAI, [On the Navier–Stokes Millennium Prize Problem](https://openai.com/index/navier-stokes-solution/), 8 September 2026. [Original Lean library](https://github.com/openai/NavierStokesAndEuler).
2. H. Rüssmann, “On optimal estimates for the solutions of linear partial differential equations of first order with constant coefficients on the torus,” Lecture Notes in Physics 38 (1975), 598–624. [DOI](https://doi.org/10.1007/3-540-07171-7_19).
3. H. Rüssmann, “Note on sums containing small divisors,” Communications on Pure and Applied Mathematics 29 (1976), 755–758. [DOI](https://doi.org/10.1002/CPA.3160290615).
4. J.-B. Bost, [Tores invariants des systèmes dynamiques hamiltoniens](https://archive.numdam.org/item/SB_1984-1985__27__113_0/), Séminaire Bourbaki, 1984–1985.
5. Lean FRO, [Comparator](https://github.com/leanprover/comparator/tree/19e111e2141cf333c7daff0f64c5f24acc91dd2e); [Nanoda independent kernel](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25).

**Contact for review:** the author's public GitHub repository and the merged PR linked above. AI assistance was used for research, exposition, formalization and audit; formal verification is documented in the linked logs.
