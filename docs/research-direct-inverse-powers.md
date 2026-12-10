# Direct inverse powers: reuse the two-derivative estimate

## Analytic observation

Let w(k) be the project's positive frequency weight, and a(k) the actual inverse multiplier. The certified first-power bounds give, for every finite frequency set F,

    sum_{k in F} |a(k)|^2 / w(k)^4 <= A^2,
    |a(k)| <= D w(k).

For every integer r >= 1, multiply the first estimate termwise by (|a(k)|/w(k))^(2r-2) <= D^(2r-2). Thus

    sum_{k in F} |a(k)|^(2r) / w(k)^(2r+2) <= A^2 D^(2r-2).

The existing joint Fréchet-jet multiplier theorem with l=r-1 then gives an n+r+1 input budget for the direct multiplier a^r. This avoids establishing separate dyadic shell bounds for every power. The p=0 case is not covered by this positive-power bound and can be treated by the identity.

## Remaining bridge

The p-fold IBP source is (partial_R J)^p f with J the torus inverse. To obtain the proposed m+2p+1 bound for p>=1, still prove, in the actual parameter-family setting, that J^p equals the multiplier a^p and that the radial derivative commutes with J; control the p radial derivatives on the same slow fiber. Propagate through the exact translated integrals and physical/local/moving alias. Zero-loss centering is an independent obligation on its own research branch.

This is an elementary consequence of the previous small-divisor estimates, not evidence of new mathematical priority. The candidate only proves the direct multiplier bound, not the complete stronger IBP result. Its comparison with manuscript equation (8.10) must retain the original hypotheses and norms. Strict Lean/axiom certification is pending.

## Em português

Uma única estimativa quadrática já certificada controla todas as potências positivas do inverso. A meta é trocar a perda de 2p da aplicação iterada pela perda de p+1 da potência direta. Somando p derivadas radiais, o orçamento pretendido é m+2p+1. A identidade com a fonte efetivamente utilizada, a integração e o ineditismo ainda precisam ser verificados.

## Verification and second stage

The five initial declarations passed strict Lean compilation and the axiom allowlist in [run 48579157001](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48579157001), commit d5807c0c1a86d687b048f631f84a730c8efabe02. The separate [centering audit 48578665340](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48578665340) also passed ten declarations.

The new stage adds genuine Fourier coefficient recovery for a rapid series, multiplier composition, the actual sourceJet identity via toProduct, a fixed-fiber derivative bound and the resulting complex and real translated integral estimates with m + 2p + 1. These twelve additional declarations are pending CI. The p=0 statement uses a harmless one-order slack; the exact no-integration bound has no loss. No change to production code and no assertion of external priority. The mass-zero and physical moving alias extensions still need the centering bridge and independent verification.
