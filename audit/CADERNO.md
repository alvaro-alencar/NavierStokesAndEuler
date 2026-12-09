# Navier–Stokes: da intuição à prova

**Caderno de pesquisa independente • NS-001, NS-002 e NS-003**

[Índice técnico e protocolo de auditoria](README.md) · [Laboratório interativo](lab/index.html) · [Código da primeira hipótese de refatoração](WeightInvThree.lean)

> Objetivo: reconstruir a lógica do artigo de forma verificável, mapear cada passo para o Lean e buscar simplificações sem alterar o problema original. Os desenhos e os experimentos ajudam a pensar; não constituem prova.

Referência principal: [Finite Time Blowup for Navier–Stokes, OpenAI, 166 páginas](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf). Versão de código preservada: [f9e8bc5b](https://github.com/openai/NavierStokesAndEuler/commit/f9e8bc5b38b6e212696e8a30e3e91517af887bbd). As páginas citadas são as páginas impressas no artigo.

## 1. O problema: pode um fluido desenvolver velocidade infinita?

O campo vetorial $u(x,t)$ descreve a velocidade do fluido. A pressão $p$, a viscosidade positiva $\nu$ e a força externa $f$ obedecem a

$$
\partial_t u+(u\cdot\nabla)u-\nu\Delta u+\nabla p=f,
\qquad \nabla\cdot u=0.
$$

| Termo | Intuição |
|---|---|
| $\partial_t u$ | mudança de velocidade num ponto fixo |
| $(u\cdot\nabla)u$ | transporte da velocidade pelo próprio fluido; não linear |
| $-\nu\Delta u$ | contribuição viscosa, que combate variações espaciais |
| $\nabla p$ | pressão, vinculada à condição de incompressibilidade |
| $f$ | força externa |

A questão não é se a solução pode ficar muito rápida. É se pode deixar de ser suave num tempo finito, mesmo a partir de dados suaves.

O Teorema 1.1 afirma a existência, para cada $\nu>0$, de uma força $f$ suave e compactamente suportada no espaço-tempo, e de uma solução suave até $t=1$, com velocidade inicial zero, tal que

$$
\sup_{0\le t<1}\|u(t)\|_{L^2}<\infty,\qquad
\limsup_{t\uparrow1}\|u(t)\|_{L^\infty}=\infty.
$$

O artigo afirma resolver as alternativas C e D do [enunciado oficial de Fefferman](https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf). Essas alternativas permitem força externa suave. Isso não é uma demonstração de singularidade para $f=0$.

**Estado:** enunciado identificado; prova integral ainda não auditada neste projeto.

## 2. Paradoxo aparente: velocidade infinita, energia limitada

![Três estágios de concentração de um vórtice: o raio e a altura diminuem enquanto a velocidade aumenta](assets/vortex.svg)

*Figura própria, inspirada na Figura 1 e nas escalas da página 4. Geometria exagerada para facilitar a leitura; não é uma simulação.*

Defina o tempo restante $\tau=1-t$ e fixe $0<h<1/100$. O artigo usa duas escalas espaciais e uma escala de velocidade tangencial:

$$
\ell_r\asymp\tau^{1/2},\qquad
\ell_z\asymp\tau^{1/2-h},\qquad
U\asymp\tau^{-1/2-h}.
$$

O raio diminui mais rapidamente que a altura, pois $\ell_r/\ell_z\asymp\tau^h\to0$. A região se concentra no espaço; ela não precisa acompanhar as mesmas partículas do fluido, portanto isso não viola incompressibilidade.

O volume do núcleo obedece à escala

$$
V\asymp\ell_r^2\ell_z=\tau^{3/2-h}.
$$

Logo, sua energia característica tem ordem

$$
E_{\rm núcleo}\asymp VU^2=\tau^{1/2-3h}.
$$

Como $h<1/100<1/6$, o expoente é positivo. A velocidade cresce ilimitadamente, mas a energia do núcleo tende a zero. A dissipação radial característica também é compatível com energia finita:

$$
D_{\rm núcleo}\asymp V(U/\ell_r)^2=\tau^{-1/2-3h},
\qquad
\int_0^{\tau_0}\tau^{-1/2-3h}\,d\tau
=\frac{\tau_0^{1/2-3h}}{1/2-3h}<\infty.
$$

**Experimente:** no [laboratório, seção 1](lab/index.html#scales), altere $h$ e a proximidade da singularidade. Os valores são grandezas adimensionais de escala, com constantes unitárias. A escala local não demonstra existência de uma solução, nem substitui o controle global de energia do Lema 10.4 (p. 121).

## 3. O verdadeiro obstáculo: a força não pode explodir

Para qualquer par suave $(u,p)$ com $\nabla\cdot u=0$, podemos definir o resíduo

$$
\mathcal R(u,p)=\partial_tu+(u\cdot\nabla)u-\nu\Delta u+\nabla p.
$$

Escolher $f=\mathcal R(u,p)$ resolve a equação por definição **antes** do instante singular. A dificuldade inteira é construir $u,p$ de modo que $u$ exploda mas $f$ permaneça infinitamente diferenciável até e depois de $t=1$.

A estratégia é construir um vórtice de base, representar seu desbalanceamento por uma tensão no anel que o circunda e introduzir ondas de média angular zero. Embora a média de uma onda seja zero, a média de seu quadrado não é: $\langle\cos^2\theta\rangle=1/2$. A interação quadrática das ondas pode transportar momento e compensar o resíduo do vórtice.

**Atenção:** o cancelamento médio é apenas a primeira etapa. A equação precisa valer ponto a ponto, incluindo modos oscilatórios e erros de localização.

![Mapa lógico do artigo, da construção do vórtice à força suave](assets/proof-flow.svg)

| Etapa do artigo | Resultado a auditar | Código de partida |
|---|---|---|
| pp. 24–45 | Teorema 4.6: perfis e cone de tensões | diretório [NavierStokes](../NavierStokes) |
| pp. 45–62 | Proposição 5.5: campo de base | [ActualBaseResidual.lean](../NavierStokes/ActualBaseResidual.lean) |
| pp. 73–88 | Proposição 7.5: covariância das ondas | [ActualPrimaryCovariance.lean](../NavierStokes/ActualPrimaryCovariance.lean) |
| pp. 88–100 | Lema 8.6: inversão auxiliar | [SmoothFamilyTorusInverse.lean](../NavierStokes/SmoothFamilyTorusInverse.lean#L865) |
| pp. 100–116 | Proposição 9.6: ciclo e somação | [ActualCyclePreservation.lean](../NavierStokes/ActualCyclePreservation.lean#L817), [ActualCycleResidualBounds.lean](../NavierStokes/ActualCycleResidualBounds.lean) |
| pp. 116–126 | extensão da força, energia e unicidade | [R3/PressureFlux.lean](../NavierStokes/R3/PressureFlux.lean), [ComparatorSolution.lean](../NavierStokes/ComparatorSolution.lean) |

O mapeamento acima é um ponto de entrada para a leitura do código, não uma equivalência um-a-um certificada entre cada lema e cada arquivo.

## 4. NS-001: uma derivada a menos

### 4.1. Por que aparece uma variável auxiliar periódica?

O artigo utiliza um toro auxiliar $\mathbb T^2$ para organizar oscilações e separar suportes (seções 6–8). A variável auxiliar é independente das coordenadas físicas antes da avaliação numa função de fase. A operação que precisamos inverter é uma derivada direcional:

$$
N\phi=v_t\cdot\nabla_y\phi=F,\qquad \langle F\rangle=0.
$$

O requisito de média zero é necessário: a integral de uma derivada periódica é zero. Na série de Fourier,

$$
F(y)=\sum_{k\in\mathbb Z^2}\widehat F(k)e^{2\pi i k\cdot y},
\qquad
\widehat\phi(k)=\frac{\widehat F(k)}{2\pi i(v_t\cdot k)}\quad(k\ne0).
$$

A frequência zero da solução é escolhida como zero. O artigo demonstra em (6.7) um controle diofantino $|v_t\cdot k|\ge c/(1+|k|)$ para frequências não nulas. Dividir pelo símbolo custa, no pior caso, uma potência da frequência.

### 4.2. A diferença encontrada

No artigo (Lema 8.6, p. 95, Eq. 8.19), basta controlar $m+4$ derivadas:

$$
\|N^{-1}F\|_{C^m}\le C_m\|F\|_{C^{m+4}}.
$$

No Lean, [inverse_finiteJets](../NavierStokes/SmoothFamilyTorusInverse.lean#L865) exige:

~~~lean
JetBound f S (n + 5) C
~~~

O contexto formal é um pouco mais geral: famílias suaves com parâmetros e jatos completos. Ainda assim, a origem da perda adicional pode ser localizada: [summable_weight_inv_four](../NavierStokes/SmoothFourierData.lean#L343), seguida da estimativa genérica de multiplicador $n+l+4$, com $l=1$ para a inversão direcional. Uma diferença quantitativa não invalida automaticamente a existência da solução suave.

### 4.3. Prova elementar por camadas da malha

Defina $w(k)=1+|k_1|+|k_2|$.

![Malha de frequências inteiras com três camadas de distância Manhattan](assets/lattice.svg)

Se $j\ge1$, a camada $|k_1|+|k_2|=j$ contém quatro vértices nos eixos e $4(j-1)$ pontos fora deles. Assim há exatamente $4j$ pontos.

$$
\begin{aligned}
\sum_{k\in\mathbb Z^2}w(k)^{-3}
&=1+\sum_{j=1}^\infty\frac{4j}{(1+j)^3}\\
&\le1+4\sum_{j=1}^\infty\frac1{(1+j)^2}<\infty.
\end{aligned}
$$

Essa demonstração é analítica, não numérica. A contagem explica por que o limiar de convergência é expoente maior que 2, e por que 3 é suficiente.

**Experimente:** no [laboratório, seção 2](lab/index.html#lattice), altere o raio da malha e o expoente. A soma parcial com expoente 2 cresce sem limite (compare a série harmônica), enquanto com 3 converge. Uma sequência de amostras finitas sozinha não prova convergência.

### 4.4. Uma prova alternativa, mais econômica para o Lean

Ponhamos $a=1+|k_1|$ e $b=1+|k_2|$. Como $a,b\le w$, temos $ab\le w^2$. Elevando à potência $3/2$ e invertendo:

$$
w^{-3}\le a^{-3/2}b^{-3/2}.
$$

Cada uma das duas séries unidimensionais $\sum_{n\in\mathbb Z}(1+|n|)^{-3/2}$ converge. Seu produto majoriza a série bidimensional. A vantagem é reaproveitar o teorema de p-séries da Mathlib, sem precisar formalizar a combinatória das camadas primeiro.

A primeira tentativa está em [audit/WeightInvThree.lean](WeightInvThree.lean): contém a somabilidade unidimensional, a desigualdade produto, o majorante bidimensional e um candidato para a estimativa de seminorma dos coeficientes com perda 3, reaproveitando a estimativa polinomial original.

**Estado da implementação:** os dois lemas da Etapa I foram aceitos pelo Lean 4.34.0-rc2 no [workflow #2](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48219769373), no commit d66f2911. Ambos dependem exclusivamente de propext, Classical.choice e Quot.sound. A Etapa II foi escrita separadamente no mesmo arquivo e ainda requer sua própria validação.

### 4.5. Como isso pode produzir a perda de quatro derivadas?

Para um multiplicador de crescimento $w(k)^l$, a diferenciação de ordem $n$ introduz $w(k)^n$. Controlar $n+l+3$ derivadas da fonte fornece decaimento $w(k)^{-n-l-3}$. Logo

$$
w^n\,w^l\,w^{-n-l-3}=w^{-3}.
$$

Para $l=1$, obtemos a perda proposta $n+4$. A Etapa II transporta essa prova para a estimativa completa de jatos das famílias paramétricas, reutilizando a indução original com um novo majorante. O código está escrito; falta verificar sua elaboração pelo Lean.

| Passagem no código | Próxima ação |
|---|---|
| [coefficient_polynomial_bound](../NavierStokes/SmoothFourierData.lean#L264) | reutilizar a desigualdade existente |
| [coefficient_moment_bound](../NavierStokes/SmoothFamilyTorusInverse.lean#L689) | adaptar para o novo majorante |
| [norm_jet_applyMultiplier_le](../NavierStokes/SmoothFamilyTorusInverse.lean#L726) | refazer indução de jatos com constantes próprias |
| [inverse_finiteJets](../NavierStokes/SmoothFamilyTorusInverse.lean#L865) | construir variante com $n+4$; manter a versão antiga até verificar os chamadores |

Não há alegação de otimalidade absoluta de quatro derivadas; estamos buscando uma estimativa suficiente, mais forte que a atualmente formalizada.

## 5. NS-002: o fluxo de pressão na prova de unicidade

Na Eq. (10.19), p. 123, o artigo controla o termo de pressão de uma identidade de energia localizada. O arquivo [PressureFlux.lean](../NavierStokes/R3/PressureFlux.lean#L576) usa uma expressão diferente, com a raiz da dissipação ponderada e um termo com fator $R^{-7/4}$.

Se $A_R$ denota a raiz da dissipação ponderada e $B_R$ uma norma $L^6$ localizada, a desigualdade de Sobolev da Eq. (10.17) fornece $B_R\lesssim A_R+R^{-1}\|w\|_2$. O teste algébrico da estimativa é verificar que a potência de $A_R$ fica abaixo de 2. Isso permite a absorção por Young, e a comparação pode terminar por Gronwall quando $R\to\infty$.

**Pendente:** comparar as definições de corte, hipóteses de integrabilidade e constantes uniformes, e reconstruir a cadeia completa do código até a unicidade. Não confundir uma diferença de expressão com um erro.

## 6. NS-003: a engrenagem da iteração

Se o estado após a etapa $j$ tem acurácia $\sigma_j$, o artigo afirma

$$
\sigma_j=\frac15+\frac{j}{10},\qquad
\sigma_{j+1}=\sigma_j+\frac1{10}.
$$

A estimativa física tem a estrutura $C_{j,m}q^{h\sigma_j-K_m}$, à parte fatores logarítmicos e resíduos planos. É crucial que $K_m$ não dependa de $j$; aumentar $j$ pode então vencer uma perda fixa de derivadas. As constantes $C_{j,m}$ podem crescer, o que exige a construção cuidadosa por cortes do Lema 5.4, não uma soma ingênua de séries formais.

No [laboratório, seção 3](lab/index.html#iteration), altere a etapa, $h$ e uma perda ilustrativa $K_m$ para visualizar a diferença entre o ganho e o custo de derivação. Os valores de $K_m$ ali são apenas parâmetros de demonstração, não valores extraídos do artigo.

O código separa duas tarefas que não devem ser confundidas:

- [ActualIterationLedger](../NavierStokes/ActualIterationLedger.lean): aritmética dos expoentes. Seu próprio cabeçalho esclarece que não prova existência dos ciclos.
- [state_runInvariant](../NavierStokes/ActualCyclePreservation.lean#L826): indução analítica sobre estados concretos. Precisamos verificar a inicialização, os invariantes, as hipóteses fixas e como a somação preserva a solução.

**Pendente:** auditoria integral da Proposição 9.6 e da passagem ao limite.

## 7. Evidência, status e reprodução

| Resultado | Estado |
|---|---|
| Compatibilidade das escalas e energia do núcleo | derivação algébrica verificada |
| Discrepância quantitativa entre PDF e Lean (NS-001) | localizada no código |
| Prova por camadas e por produto para o majorante | demonstrada neste caderno |
| Lemas Lean da Etapa I | compilados; axiomas permitidos confirmados |
| Redução completa de perda para famílias paramétricas | primeira CI falhou; reparo explícito submetido; revalidação pendente (seção 9.2) |
| Auditoria de pressão e ciclos | pendente |
| Certificação dos teoremas C e D nesta branch | não executada |

Reproduzir a investigação:

~~~bash
git clone https://github.com/alvaro-alencar/NavierStokesAndEuler.git
cd NavierStokesAndEuler
git checkout research/proof-audit
lake exe cache get
lake build +NavierStokes.SmoothFamilyTorusInverse
lake env lean audit/WeightInvThree.lean
# Para a auditoria integral, com os módulos necessários já compilados:
lake build NavierStokes ComparatorChallenges
lake env lean audit/ProofAudit.lean
lake exe comparator ComparatorChallenges/NavierStokes.json
~~~

A ferramenta Comparator exige dependências externas listadas no [README original](../ComparatorChallenges/README.md). O [arquivo de desafio](../ComparatorChallenges/NavierStokes.json) permanece inalterado. Não são permitidos novos axiomas, hipóteses fortalecidas no desafio final ou provas com lacunas.

**Laboratório:** o GitHub renderiza Markdown, equações e SVGs, mas não executa JavaScript dos arquivos HTML no visualizador do repositório. Para usar o laboratório, baixe [index.html](lab/index.html) pelo botão de download do GitHub e abra no navegador, ou abra o arquivo após clonar a branch. Ele funciona offline, sem dependências. Não foi implantado no GitHub Pages.

A pesquisa progride separando três níveis: intuição, prova matemática e verificação formal. Cada novo resultado deve deixar claro em qual nível está.

## 8. Registro de verificações iniciais

- **Laboratório:** o JavaScript gravado em `audit/lab/index.html` (blob `4500c44acf4ccba70fe2620436f987bf262eb82c`) foi executado contra um DOM mínimo em um ambiente JavaScript. Passaram oito verificações: contagem inicial da camada, limiar da iteração, tendências opostas de velocidade e energia, quantidade de pontos desenhados, ausência de limite de cauda em p=2, limite de cauda em p=3, expoente negativo antes do ganho e expoente positivo sem perda. Isso é um teste funcional, não uma revisão visual em navegador.
- **Reprodução:** o arquivo [smoke-test.mjs](lab/smoke-test.mjs) contém uma suíte equivalente que pode ser executada com `node audit/lab/smoke-test.mjs`. O teste do arquivo Node ainda não foi executado separadamente neste ambiente.
- **CI:** [workflow de auditoria isolada](../.github/workflows/proof-audit.yml) configurado somente para esta branch. O job do laboratório testa a interação e o XML das figuras; o job Lean compila a dependência mínima, verifica o lema candidato e registra a lista de axiomas. A execução inicial ainda não apareceu na consulta ao GitHub Actions. Por ser um fork, pode ser necessário habilitar Actions na interface do GitHub. Nenhuma aprovação de CI ou certificação pelo Comparator foi registrada.
- **Próximo marco:** obter uma compilação real do candidato, corrigir erros de elaboração se houver, e somente depois transportar a estimativa de perda 3 para os jatos paramétricos. As provas originais e o desafio Comparator permanecem intactos.

[Consultar GitHub Actions](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions).

## 9. Marco formal: Etapa I validada; Etapa II implementada

**9 de dezembro de 2026.** A execução [#2 do GitHub Actions](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48219769373) foi conferida diretamente, inclusive os logs dos dois jobs. Commit: d66f29114a888ea5c71443703d891709b0332129.

~~~text
Lean (version 4.34.0-rc2, x86_64-unknown-linux-gnu, ...)
Build completed successfully (3006 jobs).
'ProofAudit.WeightInvThree.summable_weight_inv_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProofAudit.WeightInvThree.coefficient_seminorm_bound_three' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

Os dois jobs concluíram com sucesso. O job do laboratório também executou a suíte Node e confirmou XML válido nos três diagramas. Isso encerra a Etapa I: o majorante e a estimativa de seminorma deixaram de ser candidatos não compilados. O Comparator integral não foi executado.

### 9.1. A propagação da melhoria (Etapa II)

Em [WeightInvThree.lean](WeightInvThree.lean), a nova namespace **ProofAudit.FourDerivativeInverse** adapta o argumento original das linhas 688–875 de SmoothFamilyTorusInverse.lean. A função inversa é exatamente a mesma; somente o orçamento quantitativo de derivadas e as constantes de estimativa mudam.

Se $n$ é o número de derivadas da saída e $l$ a ordem de crescimento do multiplicador, a afirmação é controlar os jatos até $n$ por jatos da entrada até $n+l+3$.

- **Base $n=0$:** a seminorma de Fourier validada na Etapa I fornece o limite com $l+3$ derivadas.
- **Passo em uma direção paramétrica:** derivar a fonte gasta uma derivada. A ordem $l$ do multiplicador permanece a mesma. O orçamento para o problema reduzido é $n+l+3$; o problema de ordem $n+1$ dispõe de $(n+1)+l+3$.
- **Passo em uma direção do toro:** a derivada multiplica os coeficientes de Fourier por uma frequência, de modo que a ordem do multiplicador sobe de $l$ para $l+1$. O orçamento torna-se $n+(l+1)+3$, igual ao disponível.
- **Jatos mistos:** a decomposição original em uma base finita de direções paramétricas e duas direções do toro, seguida das desigualdades de norma, reúne os dois casos. A constante recursiva depende de $n,l$ e do espaço de parâmetros, não da fonte nem do conjunto de parâmetros.

Por isso, as duas ramificações da indução são compatíveis com uma derivada a menos em todos os níveis:

$$
\underbrace{n+l+3}_{\text{ordem reduzida}}+1
=\underbrace{(n+1)+l+3}_{\text{orçamento do próximo jato}}
=n+(l+1)+3.
$$

Para a inversão direcional, $l=1$. Portanto, a nova declaração candidata é:

~~~lean
theorem inverse_finiteJets_four (d : Direction) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : Source P) (S : Set P) (C : ℝ),
      ContDiff ℝ ∞ f → Periodic f → 0 ≤ C →
      JetBound f S (n + 4) C → JetBound (inverse d f) S n (K * C)
~~~

As hipóteses da versão original permanecem, exceto pela redução da ordem requerida no JetBound de $n+5$ para $n+4$. O teorema ainda **não está validado nesta revisão**; as quatro novas declarações de inspeção de axiomas foram adicionadas ao arquivo. Após uma execução bem-sucedida, poderemos distinguir a melhoria formal do Lema 8.6 de uma refatoração integrada a todos os chamadores.

**Decisão de engenharia:** manter a versão original e a nova lado a lado nesta branch até a validação. Não alterar a biblioteca principal nem o enunciado do desafio.


### 9.2. Primeira falha da Etapa II e reparo explícito

Na [execução 48220439523](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48220439523), o laboratório passou, mas a checagem Lean falhou na linha 159: a tática `positivity` não conseguiu demonstrar a não negatividade da constante de jatos no caso base da indução.

A obrigação matemática é
$$
0\le 3^{l+3}\sum_{k\in\mathbb Z^2} w(k)^{-3}.
$$
Como $w(k)>0$, cada termo da série é não negativo. A soma é não negativa (e a somabilidade já foi provada na Etapa I); o fator $3^{l+3}$ também é positivo. Não é necessário modificar o enunciado ou acrescentar hipóteses.

O [commit de reparo 5db841f](https://github.com/alvaro-alencar/NavierStokesAndEuler/commit/5db841f29a4b931714c74ba01b39e83f47e4370c) explicita essa cadeia com `mul_nonneg`, `tsum_nonneg`, `inv_nonneg` e `pow_nonneg`. A execução anterior já havia listado exclusivamente os três axiomas permitidos para a estimativa de momentos e a estimativa de cada jato; porém, os dois teoremas que as empacotam ainda dependiam de `sorryAx` devido à falha de positividade. Assim, o resultado completo continua candidato até uma nova execução limpa.

**Critério de aceitação:** código de saída zero, nenhum `sorryAx`, e somente os três axiomas permitidos nas declarações-alvo. Depois, comparar os chamadores e executar a verificação integral antes de propor integração ao projeto original.

**Escopo científico:** a estimativa com quatro derivadas já aparece no Lema 8.6 do artigo. Nossa meta é alinhar e fortalecer a formalização, não reivindicar a descoberta inédita dessa desigualdade ou a resolução independente do problema do milênio.


### 9.3. Etapa II validada

A [execução 48285052058](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48285052058), referente ao reparo 5db841f, concluiu os jobs laboratory e lean-candidate com sucesso. A inspeção dos logs confirmou a aceitação de inverse_finiteJets_four com os três axiomas autorizados: propext, Classical.choice e Quot.sound. A estimativa de quatro derivadas está validada isoladamente; a integração com os chamadores e o Comparator integral continuam pendentes. O registro anterior da falha é mantido como histórico.

## 10. Etapa III: três derivadas por controle quadrático

**Estado:** argumento analítico; três lemas candidatos em [ThreeDerivativeInverse.lean](ThreeDerivativeInverse.lean), ainda sujeitos à primeira compilação. O operador e os enunciados originais são preservados. A melhoria não constitui uma nova solução de Navier–Stokes, e sua novidade na literatura de pequenos divisores não foi estabelecida.

### 10.1. Por que mudar a estratégia?

A estimativa pontual anterior majorava cada frequência separadamente. Com uma derivada a menos, ela deixaria a série de peso $w^{-2}$ na malha bidimensional, que diverge. A informação desperdiçada é que os coeficientes das derivadas provêm da mesma função e seus quadrados têm soma controlada por Parseval.

Seja $w(k)=1+|k_1|+|k_2|$ e $a(k)=\widehat F(k)$. Para $p\ge0$, Cauchy–Schwarz fornece, primeiro em qualquer conjunto finito $S$,

$$
\sum_{k\in S}w(k)^p|a(k)|
\le
\left(\sum_{k\in S}w(k)^{2(p+2)}|a(k)|^2\right)^{1/2}
\left(\sum_{k\in S} w(k)^{-4}\right)^{1/2}.
$$

O segundo fator é uniformemente limitado pela série convergente já demonstrada na biblioteca original. Portanto, basta controlar o primeiro fator por um orçamento de $p+2$ derivadas, em vez de $p+3$.

### 10.2. Fechando a estimativa quadrática no papel

Para $q=p+2$, a desigualdade $w(k)\le3\max(1,|k_1|,|k_2|)$ dá

$$
w(k)^{2q}\le 3^{2q}\left(1+|k_1|^{2q}+|k_2|^{2q}\right).
$$

Pela identidade de Fourier da derivada $\widehat{\partial_i^qF}(k)=(2\pi i k_i)^q\widehat F(k)$ e Parseval (medida de Haar normalizada),

$$
\sum_k w(k)^{2q}|\widehat F(k)|^2
\le 3^{2q}\left(\|F\|_2^2+(2\pi)^{-2q}
\big(\|\partial_1^q F\|_2^2+\|\partial_2^q F\|_2^2\big)\right).
$$

Cada norma $L^2$ é limitada pela correspondente norma uniforme, pois o toro tem medida um. Se essas três normas uniformes são no máximo $C$, o fator quadrático é limitado por $3^q\sqrt{1+2(2\pi)^{-2q}}\, C$.

A condição diofantina (6.7) do artigo limita o multiplicador da inversão direcional por $O(w)$. Para controlar $m$ derivadas da saída, usamos $p=m+1$ na desigualdade acima. Logo $q=m+3$ e, para fontes suaves de média zero,

$$
\|N^{-1}F\|_{C^m}\le C_m\|F\|_{C^{m+3}}.
$$

Trata-se da mesma inversa do Lema 8.6 (Eq. 8.19), não de uma aproximação numérica. Para famílias paramétricas, cada derivada paramétrica comuta com o multiplicador fixo, enquanto cada derivada no toro eleva sua ordem em um. A meta é reaproveitar a indução de jatos da Etapa II, agora com orçamento $n+l+2$, em que $l$ é a ordem do multiplicador. Para $l=1$, resulta $n+3$.

### 10.3. Marcos formais e critérios de aceitação

| Marco | Estado |
|---|---|
| Cauchy–Schwarz ponderada para somas finitas | Candidato Lean escrito |
| Parseval para os coeficientes efetivos do toro | Candidato Lean escrito |
| Bessel: soma finita dos quadrados limitada pela norma uniforme | Candidato Lean escrito |
| Transporte de funções periódicas do plano ao toro e controle dos coeficientes das derivadas | Pendente |
| Estimativa de jatos mistos com $n+l+2$ | Pendente |
| Inversa direcional com $n+3$, sem hipóteses adicionais | Pendente |
| Integração e Comparator | Pendentes |

A primeira compilação desta etapa deve testar separadamente os três lemas auxiliares, com os mesmos axiomas permitidos. Nenhum resultado deve ser marcado como formalizado antes da execução limpa. Não confundir uma estimativa intermediária que recebe uma hipótese quadrática com a prova de que essa hipótese decorre dos jatos da entrada. O passo seguinte deve estabelecer precisamente essa ponte.

A demonstração usa ferramentas clássicas de análise harmônica. Uma contribuição ao projeto poderá ser a formalização reutilizável e a redução do orçamento de derivadas; qualquer alegação de novidade matemática exige revisão bibliográfica independente.


### 10.4. Primeira compilação e correção da normalização de Haar (09/12/2026)

A [execução 48287399484](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48287399484) terminou com sucesso no laboratório e falha no arquivo ThreeDerivativeInverse.lean. Os logs reconfirmam os seis resultados das etapas anteriores, inclusive inverse_finiteJets_four, exclusivamente com propext, Classical.choice e Quot.sound. Os três lemas da etapa III ainda dependiam de sorryAx devido aos erros de elaboração; portanto, nenhum deles é contabilizado como validado.

Diagnóstico exato: (1) tsum_le_of_sum_le' recebe a não negatividade do limite superior, não a não negatividade termo a termo; (2) AddCircleMulti usa uma instância local de medida de Haar normalizada, diferente da instância de volume padrão em termos definicionais; (3) a integral da constante requer a medida total igual a um. O [reparo 244a70f](https://github.com/alvaro-alencar/NavierStokesAndEuler/commit/244a70f22433d84c97e292d6bac6a5f000f78202) fornece a não negatividade correta e reproduz as instâncias locais de AddCircleMulti, sem alterar o enunciado pretendido de Parseval nem os coeficientes efetivos do toro. A [nova execução 48290760563](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48290760563) foi iniciada; a validação permanece pendente.

O próximo passo após a verificação desses auxiliares é a descida de uma função suave unitariamente periódica do plano para o toro e a aplicação de Bessel a f, xJet q f e xJet q (swapFunction f). Podemos reaproveitar coefficient_xJet, coefficient_swap, weight_le_dominant e coefficient_lift_eq_torus. Uma partição de frequências entre zero, primeiro eixo dominante e segundo eixo dominante evita uma nova desigualdade de pesos. Cada parcela é majorada pela soma quadrática de uma das três funções, com a troca de coordenadas reindexando a terceira parcela. Isso dá um limite 3^(2q) * 3 * C^2, suficiente para a etapa de jatos. A prova formal dessa ponte ainda não foi submetida.


### 10.5. Lemas quadráticos validados (09/12/2026)

A [execução 48290760563](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48290760563), referente ao commit [244a70f](https://github.com/alvaro-alencar/NavierStokesAndEuler/commit/244a70f22433d84c97e292d6bac6a5f000f78202), concluiu ambos os jobs com sucesso. Os logs confirmam a aceitação de `coefficient_seminorm_le_of_square_bound`, `torus_coefficient_squares_hasSum` e `torus_coefficient_square_sum_le`, com os três axiomas permitidos (`propext`, `Classical.choice`, `Quot.sound`), sem `sorryAx`. A estimativa anterior de quatro derivadas também passou novamente. A ponte entre jatos de funções periódicas no plano e o controle quadrático dos coeficientes continua pendente, assim como a estimativa final com três derivadas, a integração e o Comparator. O resultado validado nesta etapa é auxiliar, não o teorema final.


### 10.6. Etapa IIIb: dos jatos reais ao controle quadrático (09/12/2026)

No [commit 51f1c8e](https://github.com/alvaro-alencar/NavierStokesAndEuler/commit/51f1c8ec8a99b782d09491ee926cb656004ed445) foram acrescentadas seis declarações ao arquivo [ThreeDerivativeInverse.lean](ThreeDerivativeInverse.lean). Elas estão submetidas à compilação, **não certificadas ainda**. O resultado anterior com quatro derivadas e os três lemas auxiliares já aprovados são preservados.

1. `exists_continuous_torus_lift`: desce uma função periódica do plano ao toro, escolhendo representantes no intervalo [0,1). A composição com o produto das duas projeções quocientes recupera exatamente a função original pela periodicidade inteira. A continuidade é deduzida da propriedade de aplicação quociente aberta, não da continuidade dos representantes, que não são contínuos globalmente.
2. `plane_coefficient_square_sum_le`: aplica Bessel às funções reais no sentido de funções efetivamente definidas no plano (com valores complexos), usando somente seu limite uniforme no quadrado fundamental e a identificação de coeficientes existente na biblioteca.
3. `first_frequency_moment_le_jet`: retém a norma do coeficiente da derivada na desigualdade de integração por partes, sem substituí-la prematuramente por um limite uniforme.
4. `coefficient_weighted_square_le`: considera a frequência zero e os dois casos de coordenada dominante, majorando o quadrado ponderado pela soma dos quadrados de três coeficientes, da fonte e de suas duas derivadas puras de ordem q.
5. `coefficient_square_moment_bound`: soma em subconjuntos finitos, troca os índices do segundo eixo por uma bijeção e aplica Bessel três vezes. Escolhemos a constante conveniente 2·3^q (em lugar de √3·3^q), pois a meta é a perda de regularidade, não otimizar a constante.
6. `coefficient_seminorm_bound_two`: aplica o Cauchy–Schwarz já certificado com q = p+2, obtendo uma estimativa da seminorma Fourier com duas derivadas adicionais e **sem hipótese quadrática nova**.

A próxima etapa é reutilizar a indução de jatos validada na Etapa II, trocando seu caso base pela nova estimativa e o orçamento n+l+3 por n+l+2. Para a inversão direcional l=1, isso daria n+3. A formalização dos jatos, sua integração e a verificação integral pelo Comparator permanecem pendentes.

[Acompanhar a compilação 48292338529](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48292338529).


### 10.7. Primeira compilação da ponte e reparo algébrico (09/12/2026)

Na [execução 48292338529](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48292338529), os logs confirmaram três novas declarações sem sorryAx e somente com propext, Classical.choice e Quot.sound: `exists_continuous_torus_lift`, `plane_coefficient_square_sum_le` e `first_frequency_moment_le_jet`. Os três auxiliares anteriores e a estimativa de quatro derivadas também passaram novamente. A compilação global falhou: os outros três resultados ainda não estão certificados.

Os seis erros nas linhas 209–230 vieram da ordem das obrigações geradas pela tática apply: a desigualdade de quadrados apareceu antes da desigualdade de momentos. O sétimo erro, na linha 262, foi a fatoração da soma finita. O [reparo 83d607c](https://github.com/alvaro-alencar/NavierStokesAndEuler/commit/83d607c912e561f5d5e42d59df8301b293f2cbe3) usa refine com dois argumentos explícitos e reescritas dirigidas das somas. Nenhuma hipótese ou enunciado foi alterado. A nova compilação permanece sujeita a confirmação. [Execução 48295653099](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48295653099).


### 10.8. Ponte quadrática completa validada (09/12/2026)

A [execução 48295653099](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48295653099), relativa ao reparo 83d607c, concluiu com sucesso os jobs laboratory e lean-candidate. Os logs confirmam as seis declarações da etapa IIIb, incluindo `coefficient_weighted_square_le`, `coefficient_square_moment_bound` e `coefficient_seminorm_bound_two`, exclusivamente com `propext`, `Classical.choice` e `Quot.sound`. Nenhum `sorryAx` aparece nessas declarações. A perda de duas derivadas na seminorma Fourier da função periódica efetiva está formalmente validada. Restam a propagação aos jatos mistos, o teorema completo de inversão direcional com n+3, a integração e o Comparator. O código original permanece preservado.


### 10.9. Etapa IIIc: inversão direcional com três derivadas (09/12/2026)

O [commit bb7c4df](https://github.com/alvaro-alencar/NavierStokesAndEuler/commit/bb7c4dffcda742e72487c2dd7b49f1540c2b0887) acrescenta a namespace `ProofAudit.ThreeDerivativeJets` ao arquivo [ThreeDerivativeInverse.lean](ThreeDerivativeInverse.lean). O candidato completo reutiliza a indução de jatos já certificada na Etapa II, mas substitui a base pelo lema `coefficient_seminorm_bound_two`, validado na execução 48295653099. São cinco novos teoremas e uma constante recursiva, com quatro inspeções de axiomas das declarações principais.

**Enunciado candidato:** para cada direção d da biblioteca original, cada espaço real de parâmetros P de dimensão finita e cada n natural, existe K ≥ 0, independente de f, S e C, tal que

~~~lean
theorem inverse_finiteJets_three (d : Direction) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : Source P) (S : Set P) (C : ℝ),
      ContDiff ℝ ∞ f → Periodic f → 0 ≤ C →
      JetBound f S (n + 3) C → JetBound (inverse d f) S n (K * C)
~~~

A estimativa genérica agora requer n+l+2 derivadas para multiplicadores limitados por B*w^l. No caso base, o controle da norma da série usa a seminorma quadrática já certificada, com constante 2*3^(l+2)*sqrt(sum w^(-4)). No passo indutivo, derivar um parâmetro consome uma derivada da fonte; derivar uma coordenada do toro aumenta l em um. A identidade (n+1)+l+2 = n+(l+1)+2 mantém a mesma contabilidade. A constante recursiva permanece não negativa, agora explicitamente pela não negatividade da raiz quadrada no caso base. Somar as constantes dos jatos de ordem j≤n dá uma constante uniforme para JetBound. Como a inversa direcional tem crescimento de ordem l=1, obtemos n+3. Mantêm-se o operador original, a classe de funções suaves, a periodicidade e o conjunto arbitrário de parâmetros. Para a solução de Nφ=F, a condição de média zero continua necessária; não é exigida para a estimativa de norma do multiplicador que zera a frequência zero.

**Estado:** candidato completo enviado, ainda não certificado. Não há alegação de otimalidade nem de novidade na literatura. A biblioteca original, a versão de quatro derivadas e o desafio Comparator continuam intactos. [Execução 48302692128](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48302692128).


### 10.10. Inversão direcional com três derivadas validada (09/12/2026)

A [execução 48302692128](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48302692128), relativa ao commit [bb7c4df](https://github.com/alvaro-alencar/NavierStokesAndEuler/commit/bb7c4dffcda742e72487c2dd7b49f1540c2b0887), concluiu ambos os jobs com sucesso. A inspeção direta dos logs confirmou `ProofAudit.ThreeDerivativeJets.coefficient_moment_bound_two`, `norm_jet_applyMultiplier_le_two`, `applyMultiplier_finiteJets_two` e `inverse_finiteJets_three`, cada qual dependendo somente de `propext`, `Classical.choice` e `Quot.sound`. A estimativa de perda de três derivadas para a inversão direcional de famílias suaves periódicas, com jatos mistos, está formalmente validada. Trata-se de um fortalecimento quantitativo da estimativa de quatro derivadas do Lema 8.6 e de cinco da formalização original, mantendo as mesmas hipóteses e o operador. Isso não demonstra otimalidade nem novidade na literatura. A integração na biblioteca original e a verificação integral pelo Comparator ainda estão pendentes; o resultado foi certificado isoladamente pelo Lean.


## 11. Integração da estimativa certificada (09/12/2026)

Checkpoint anterior à integração: [a379f2e](https://github.com/alvaro-alencar/NavierStokesAndEuler/commit/a379f2e784e0d6040a5681bd33465280a7a61bd1). A prova de três derivadas foi aceita no commit bb7c4df; a versão isolada permanece intacta.

A implementação transporta os nove lemas de Fourier para `NavierStokes/QuadraticFourierData.lean` e o argumento de jatos para `SmoothFamilyTorusInverse.lean`. As versões anteriores de cinco derivadas de `applyMultiplier_finiteJets` e `inverse_finiteJets` mantêm seus enunciados e passam a delegar às versões de perda reduzida por monotonicidade da ordem do jato. As interfaces de inversão real, em faixa radial e em fibra ganham variantes explícitas com três derivadas. `UniformFourierAlias`, `PhysicalMeanDomain` e `VariableGaugeMean` usam a variante forte para o controle de classes médias. As perdas conservadoras de inversões repetidas (por exemplo, 6p na estimativa de alias) permanecem nesta etapa, ainda que as interfaces de compatibilidade passem a usar a nova prova. As declarações anteriores de constantes e estimativas pontuais são preservadas para compatibilidade.

O workflow [integration-audit.yml](../.github/workflows/integration-audit.yml) compila a cadeia original até os dois teoremas-alvo e os módulos de integração. Confere que os arquivos do desafio, o manifesto e o toolchain não mudaram e inspeciona as dependências axiomáticas das declarações selecionadas. Um job separado, depois da compilação, utiliza checkout independente, Landrun real, Nanoda e o Comparator/exportador fixados pelo manifesto. Não desativa o sandbox nem o kernel adicional. O ambiente do runner precisa suportar o isolamento exigido pelo README do Comparator; se não suportar, o job deve falhar de forma explícita. Nenhuma aprovação integral é alegada antes dos logs.

Os arquivos `ComparatorChallenges/` permanecem inalterados; nenhuma mudança de enunciado do problema de Navier–Stokes é proposta. Não há PR aberto para upstream nesta etapa.


### 11.1. Integração aprovada pelo Lean (09/12/2026)

A [execução 48304977150](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48304977150), no commit [0adfb38](https://github.com/alvaro-alencar/NavierStokesAndEuler/commit/0adfb386043fa7fe681e5e300104699fd7592e1a), concluiu o job `integrated` com sucesso. Os logs registram 9373 tarefas de build concluídas e as sete declarações inspecionadas, incluindo `NavierStokes.Comparator.navier_stokes_breakdown_R3` e `NavierStokes.Comparator.navier_stokes_breakdown_periodic`, exclusivamente com `Classical.choice`, `Quot.sound` e `propext`. O teste de integridade dos arquivos do desafio, manifesto e toolchain passou. A [verificação isolada 48304977051](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48304977051) também passou. O job independente Comparator foi iniciado e, na consulta atual, ainda estava preparando o ambiente Lean. Portanto, não há ainda certificação independente por Comparator/Nanoda. O artefato de integração está disponível [aqui](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48304977150/artifacts/16288336003).
