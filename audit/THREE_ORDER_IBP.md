# Three-order integration by parts / Integração por partes com três ordens

Status: candidate, pending Lean and axiom checks.

The inverse estimate certified in [run 48396861225](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48396861225) uses two joint derivative orders. The existing identity applies one additional slow derivative per integration by parts. For p repetitions, the source budget is therefore m+(2+1)p=m+3p rather than m+6p. The inverse-frequency gain |M|^(-p), support, smoothness and zero-mean assumptions are unchanged. Where only integrated mean zero is available, the current centering estimate still adds four orders, giving m+3p+4. The original interfaces remain unchanged in this candidate. No claim of faster computation or stronger final PDE result.

**Português:** Cada aplicação do inverso consome duas ordens de controle e a derivada lenta acrescenta uma. Em p integrações por partes, o orçamento passa de m+6p para m+3p. A subtração de média ainda conserva o custo anterior de quatro ordens nas variantes correspondentes. Nove enunciados candidatos foram isolados, preservando as interfaces originais. A aprovação depende da compilação e auditoria de axiomas.

Research / Pesquisa: Álvaro Coelho de Alencar Neto, Montes Claros, Minas Gerais, Brasil. AI-assisted formalization.
