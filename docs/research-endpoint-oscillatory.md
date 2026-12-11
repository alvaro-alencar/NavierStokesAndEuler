# Endpoint oscillatory integral: m + 2p and optimal integer loss

Research note, 10 December 2026. **Analytic candidate, not yet formally certified.**
This is about the actual translated full-line integral, not a claim that the isolated
directional inverse has a C^p -> C^0 endpoint bound.

## 1. Exact statement to formalize

Fix a compact radial support interval [a,b] with a<b, a finite-dimensional slow
parameter space S, and one of the manuscript directions v. Let F(U,s,Y) be smooth,
periodic in Y in T^2, radially supported in [a,b], and let the integrated torus
mean vanish for every s. Define

    J_M F(U,s,Y) = integral_R F(U+u,s,Y+M*u*v) du.

For every m,p >= 0, conjectured/formalization target: a constant K, chosen before
F, s, M != 0 and the output point, such that on each fixed slow fiber

    max_{j<=m} ||D^j J_M F|| <= K |M|^(-p) max_{j<=m+2p} ||D^j F||.

The input supremum is over [a,b] and the full auxiliary torus on that fiber;
the output supremum is over the full radial line and torus on the same fiber.
All derivatives are the full joint Fréchet tensors used by the Lean project.
The previous checked estimate has m+2p+min(p,1). No assumptions on the final
Navier-Stokes theorem are changed by this proposed estimate.

## 2. Analytic argument for the upper bound

The zero-frequency contribution vanishes by the integrated-mean assumption.
Alternatively subtract the torus mean using the already certified zero-loss
centering bound. For p=0 or 0<|M|<=1, the direct integral bound is sufficient.

Put L=|M|>=1, w(k)=1+|k1|+|k2|, lambda_k=2*pi*(v dot k). On a dyadic shell
R<=w(k)<2R, R=2^j, k!=0, the bound (6.7) and its application to k-l imply
|lambda_k|>=c/R and |lambda_k-lambda_l|>=c/R for distinct k,l, with a fixed
0<c<=1. Write delta=c/R. On either sign, the ordered absolute values are
delta-separated. Consequently:

- sum_shell |lambda_k|^(-2q) <= C_q R^(2q) for integers q>=1,
  by the reciprocal-square bound and the pointwise lower bound.
- # {k in shell: |lambda_k|<=T} <= 2(1+T/delta).
- sum_{shell, |lambda_k|>T} |lambda_k|^(-2)
  <= 2[T^(-2)+1/(delta*T)].
  To see the last estimate, compare the ordered positive values to T+n*delta
  and sum the decreasing reciprocal squares by an integral, then treat the
  negative sign separately.

For a scalar slice G with C^(2p) jet bound B, let g_k(U) be its Fourier
coefficients. For nonnegative integers q,r with q+r<=2p, Parseval and the
coordinate pure derivatives imply uniformly in U

    (sum_shell |partial_U^q g_k(U)|^2)^(1/2) <= C_{q,r} B R^(-r).

Use the fixed shift identity from (8.9). At any output U0,Y, the k-th integral
coefficient is, up to a unit-modulus factor,

    I_k = integral_a^b g_k(t) exp(i M lambda_k t) dt.

Integration by parts q times has no boundary terms and gives absolute factor
(L |lambda_k|)^(-q) times the corresponding integral of g_k^(q). The finite
sum estimate is Cauchy-Schwarz at each t followed by integration over [a,b].
All constants may depend on p and the support length, never on M, the source,
the finite frequency set, or the fixed slow point.

**Low shells R<=sqrt(L).** Take q=2p,r=0. The bound on the absolute sum of
I_k in this shell is C B L^(-2p) R^(2p). Summing a geometric series over low
shells gives <= C B L^(-p).

**High shells R>sqrt(L).** Put T=R/L, so T>=delta. Split each shell further:
near |lambda_k|<=T, and far |lambda_k|>T.

Near: take q=0,r=2p. By packing and Cauchy-Schwarz the shell bound is

    C B R^(-2p) sqrt(1+R^2/L) <= C B L^(-1/2) R^(1-2p).

Far: take q=1,r=2p-1. The tail reciprocal-square bound gives

    C B L^(-1) R^(-(2p-1)) sqrt(R/T)
      = C B L^(-1/2) R^(1-2p).

Since p>=1, 1-2p<=-1, and summing the high shells geometrically gives
<= C B L^(-p). This includes the potentially problematic p=1 endpoint.
No logarithmic factor is needed. This uses more radial differentiations on
low shells and fewer on high shells, not a stronger inverse bound.

For j<=m, commute D^j with J_M using the existing fixed-translation derivative
identity. Evaluate D^j F on arbitrary j-tuples of unit vectors. That scalar
smooth periodic function has the same compact radial support; its derivatives
of total order <=2p are bounded by the original joint jets of order <=m+2p.
The integrated mean still vanishes (differentiate the zero mean-integral
identity). Taking the operator norm yields the desired full joint bound.
The same argument applies to real/complex scalars. Smoothness gives absolute
Fourier convergence, permitting the passage from finite sums to the full
series. This last passage and the derivative/mean commutations must be
formalized, not assumed.

## 3. Sharpness candidate: one moving resonant Fourier mode

For the actual directions v_r=(1,-(sqrt(2)-1)), v_t=(sqrt(2)-1,1), write
a_n+b_n*sqrt(2)=(1+sqrt(2))^n (positive integers for n>=1).
Use k_n=(a_n-b_n,b_n) for v_r, or (b_n,b_n-a_n) for v_t.
Their symbols are +/- (1-sqrt(2))^n. Thus with N_n=w(k_n), N_n->infty,
|lambda_{k_n}| is comparable to N_n^(-1).

Choose M_n=N_n/|v dot k_n|, comparable to N_n^2, and a fixed real nonnegative
smooth bump psi supported in (a,b) with nonzero integral. Let

    F_n(U,s,Y) = psi(U) cos(2*pi*(k_n dot Y - M_n*(v dot k_n)*U)).

F_n is independent of s, smooth, periodic and has zero torus mean.
Every joint input derivative through order r is O(N_n^r).
Direct substitution cancels the u-phase:

    J_{M_n}F_n(U,s,Y) = (integral psi) *
       cos(2*pi*(k_n dot Y - M_n*(v dot k_n)*U)).

The supremum of its m-th angular derivative is bounded below by c_m*N_n^m
(use the larger coordinate of k_n and choose Y to realize the amplitude).
An estimate with only m+2p-1 input derivatives and the same uniform |M|^(-p)
gain would bound this by O(N_n^(m-1)), a contradiction for p>=1.
Hence m+2p would be optimal among integer total derivative budgets for this
uniform full-line integral estimate. This does not yet prove an optimality
result for the particular downstream physical aliases or their restricted
source classes; those require separate transfer.

## 4. Formalization plan and status

The isolated file audit/EndpointOscillatory.lean contains eight arithmetic
candidate declarations: bin bounds/injectivity, one-sign packing, a reciprocal
square telescoping inequality, finite tail sum, and one-sign separated tail.
No deliberate admits. The strict Lean/axiom test is pending. Next prove signed
versions and actual shell inequalities from the pinned symbol separation,
formalize the frequency-dependent finite sums and radial integration by parts,
geometric sums, full jet commutation, and the Pell family lower bound.

The main branch and the already certified combined IBP result are untouched.
The separate full integration run remains pending. The analytic argument is
a candidate for independent review, not a claim of formal validation.

## 5. Literature and manuscript comparison

OpenAI, Finite Time Blowup for Navier-Stokes, (6.2),(6.7),(8.9),(8.10),
pp. 63-64, 91-92:
https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf
Equation (8.10) is an isolated inverse-power estimate with m+p+3 torus
derivatives. The following full-line identity adds p radial derivatives.
The candidate above is instead a direct mixed joint-derivative estimate for
the integral. The comparison must not confuse inverse and integral norms.

Known prior art includes H. Rüssmann (1975), On optimal estimates for the
solutions of linear partial differential equations of first order with constant
coefficients on the torus; Rüssmann (1976), Note on sums containing small
divisors; and K. Matthies (2008), Exponential Averaging under Rapid
Quasiperiodic Forcing. These establish classical small-divisor/averaging
methods. The initial search did not establish priority for this exact
full-line finite-order endpoint plus sharpness statement. No assertion of
literature novelty is justified yet.

## 6. Second arithmetic stage

The first run [48609533217](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48609533217) failed in the elaboration of the bin offset and the explicit summand for Finset.sum_image; the bin bounds and telescoping tail inequalities themselves compiled with the standard axioms. The correction is 75e5cba6b9eeb0ca9690144361474266bc9a3795. The new stage adds the two-sign packing and tail estimates and derives actual frequency-ball estimates using the existing Diophantine difference bound. These six additional declarations, plus the eight original declarations, are pending strict CI. No change to the analytic endpoint or sharpness target is claimed. The fully combined bound m+2p+min(p,1) has separately passed Comparator/Nanoda in [48605259456](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48605259456).

## 7. Finite-shell Fourier bridge

The preceding arithmetic run failed only in the proof of bin injectivity because the equality of the bin indices had not been rewritten before linear arithmetic. Commit 2eabe027d197884df01356eb0989fd36f6e64556 corrects this; its replay was still running at the time of this stage.

Six new lemmas now transfer quadratic coefficient moments to finite shells: a weighted-to-unweighted square estimate, a shell Cauchy–Schwarz bridge, separate near/far estimates for the actual symbols, the ball square bound for positive reciprocal powers, and the low-frequency coefficient estimate. All are candidates pending strict Lean and axiom checking. This is the pointwise-in-radial-variable part of the analytic argument in Section 2. The remaining steps are choosing the thresholds and summing dyadic shells, the actual radial integration identities and finite-sum/series passage, then full joint jets and the lower-bound example. No assertion of optimality or external novelty is made yet.

## 8. Critical scale and geometric summation

The arithmetic module passed all 14 declarations in [run 48617568326](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48617568326). Four additional shell estimates were individually axiom-clean in [48617929818](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48617929818); the only error was a rewrite of the reciprocal power, which also affected its dependent low-shell estimate. This commit fixes that rewrite.

For the endpoint argument put H=sqrt(|M|), so |M|=H^2. The near/far split on a high shell of radius R>=H uses T=R/H^2. The packing and tail square roots are bounded respectively by 8R/H and 8H. With r=2p-1>=1 the near estimate spends r+1 torus derivatives and the far estimate spends r torus derivatives plus one radial derivative. Both have majorant 8B H^(-1) R^(-r) (up to the fixed Fourier normalization factor for the radial IBP). For R=H*2^j this is at most 8B H^(-(r+1)) 2^(-j). The entire finite high-shell sum is bounded by 16B H^(-(r+1)), independent of its length. The low frequencies can be treated as one ball of radius H, not a dyadic sum; the existing reciprocal power ball estimate applies directly. The eight new declarations implement these high-shell simplifications and finite geometric majorants; they are awaiting CI. Actual radial integrations and shell partitioning of arbitrary finite sets remain to be proved.

## 9. Actual oscillatory integral identities

Run [48620070042](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48620070042) reported standard axioms for all eight new high-shell scale and geometric estimates, but failed the strict check because of two redundant tactics and a remaining reciprocal-square rewrite (also affecting its dependent low-shell estimate). Those defects have been corrected. The rewrite now uses an explicit equality for the squared reciprocal, not an unrestricted rewrite of inverse powers.

The next isolated stage defines the actual scalar complex oscillatory interval integral, proves the exponential kernel derivative, norm, and nonzero phase slopes for nonzero torus symbols and M, and proposes the exact one-step and arbitrary-order integration by parts identities with explicit zero boundary terms. It also connects actual torus translation of a Fourier mode to that kernel. Ten new declarations await strict checking. Next discharge the endpoint premises for actual coefficient curves and use finite-sum integration, arbitrary finite dyadic shell partitions and passage to the full Fourier series. The endpoint m+2p and the Pell sharpness example remain unproved in Lean. The previous certified m+2p+min(p,1) integration has passed its targeted build; full project and original-target replay are still pending.

## 10. Independent sharpness arithmetic (unvalidated)

Both the integral CI [48623029564](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48623029564) and the integration CI [48614098957](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48614098957) are in progress. No duplicate CI is dispatched in this round. The previous integral run [48621730193](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48621730193) failed at inverse-square normalization, real-vs-complex normed-space elaboration of the exponential derivative, the boundary product rewrite, and the implicit integration measure; commit 258d6b783425b74bf76c97b74584a4009aafcc82 addresses those diagnosed errors, with replay pending. Independent certification of twelve combined estimates remains green in [48605259456](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48605259456).

The new isolated file audit/EndpointPell.lean constructs the integer recurrence A_0=1, B_0=0, A_(n+1)=A_n+2B_n, B_(n+1)=A_n+B_n. It proposes 12 declarations for positivity, growth, the two real embeddings, nonzero frequency, exact radial and temporal symbols, weight growth and the uniform upper comparison |symbol(k_n)| w(k_n)<=2. The lower comparison follows from reciprocal_symbol_bound for n>0; it remains to formalize the scaling of M_n=w(k_n)/|symbol(k_n)| and the analytic moving-mode witness. The file is intentionally not included in the active endpoint workflow's path filters; it must undergo strict checking in a later round before any of its declarations count as certified. No production code, active workflow or mathematical target is altered.

## 11. Actual coefficient curves and finite radial integration

Run [48623029564](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48623029564) confirms standard axioms for 35 of the 38 declarations, including all 28 arithmetic/shell lemmas. The remaining failures concern the function-level exponential derivative equality and explicit interval integrands, with the repeated identity depending on them. This patch addresses those two diagnosed errors without changing the target statements.

Nine additional declarations connect the actual ParametricTorusInverse coefficients to their actual repeated radial derivatives, prove support inheritance and zero boundary values, carry the exact Fourier normalization through the IBP estimate, and transfer a pointwise weighted finite sum to a sum of oscillatory coefficient integrals. They await strict CI. The previously staged Pell file at ab14de9dae27960f3360fcfa3b89b7d941b86b79 is preserved byte-for-byte and now has a separate strict audit job so a failure in one proof does not mask the other. The current full endpoint module contains 47 audited declarations, plus 12 Pell declarations. The endpoint theorem and the analytic sharpness transfer remain pending. The integration of the earlier certified bound continues in [48614098957](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48614098957).

## 12. Finite frequency partition (independent candidate)

The new file audit/EndpointDyadic.lean proposes six standalone statements: enclosing ball, geometric sum, inductive disjoint dyadic filters, uniform high-shell sum, and combination with a low ball. If the low-ball bound is D and shell j has bound C*2^(-j), every finite set of nonzero frequencies has sum <= D+2C. Neither integrals nor the prior endpoint candidate are imported. Its dedicated strict CI is independent of the already executing integral/Pell audit. The scalar endpoint still requires instantiating D and C using actual coefficient integrals and mixed quadratic moments, then passing to the full Fourier series and joint jets. Analytic sharpness remains open in Lean.

## 13. Exact moving-mode resonance

The Pell arithmetic job passed all 12 declarations in [48629176346](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48629176346). The integral job in that run reported 42/47 axiom-clean declarations; one parameterJet successor rewrite affected five declarations and two lint errors prevented strict acceptance. Commit 29b4901be6c3482ee7645f1dda766f8ffeb74349 corrects the diagnosed issues; its strict replay is [48629849130](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48629849130).

The independent new file audit/EndpointResonance.lean proposes 11 statements for the complex moving source psi(U)*mode_k(Y-MU*v). It is smooth, supported and periodic, with zero torus mean for k != 0. In the actual TransportPrimitive.totalIntegral its translated phase cancels exactly; the output modulus is the modulus of integral_a^b psi for all M and output points. This is an exact operator identity rather than a bound assumed as a premise. Strict verification is pending. To obtain the full sharpness result still construct the real source transfer, the scaling M_n=w(k_n)/|symbol(k_n)| between w(k_n)^2/2 and 6*w(k_n)^2 for n>0, upper input jets and lower output jets of arbitrary order, and the contradiction to a uniform m+2p-1 estimate. No full sharpness or literature priority claim.

## 14. Scalar finite-sum assembly

All 47 integral declarations and the 12 Pell declarations passed strict Lean/axiom checking in [48629849130](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48629849130). All six dyadic-partition declarations passed in [48629720663](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48629720663). These are distinct from the not-yet-complete endpoint theorem.

The new audit/EndpointScalar.lean module imports those two checked audit modules and proposes 7 declarations. It proves the weighted quadratic moment of order r using actual joint jets of order r, even for r=0 or 1; the actual q-fold radial derivative consumes exactly q orders. This yields the mixed-moment budget from a bound of total order q+r. The low ball and the high near/far shell are then integrated using the actual coefficient-level IBP estimates, retaining the factor norm(omega^-1). The proposed finite sum theorem bounds any finite nonzero-frequency sum by (lowConstant(r)+16*(1+norm(omega^-1)))*B*(b-a)*H^(-(r+1)), H^2=|M| and r>=1. Taking r=2p-1 gives |M|^-p with 2p source orders. Strict CI remains pending; the infinite Fourier reconstruction, joint-jet transfer, physical downstream transfer and full sharpness remain separate obligations.

## 15. Strict resonance audit correction

Run [48630301637](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48630301637) printed only the three allowed axioms for all 11 resonance declarations, including the exact totalIntegral identity, but exited with failure because warnings are errors: the deprecated if_neg and two unused simp arguments (fourier_zero and norm_mul). Commit 5832c37ff9b3c9d85191bb0af7477ae1051df48c addresses exactly those diagnostics, preserving every statement and all verification settings. Strict replay [48631195516](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48631195516) is pending. The separate scalar assembly [48631093919](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48631093919) and production integration [48614098957](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48614098957) were already running and were not restarted. No additional sharpness claim is made.

## 15. Fourier reconstruction and certified resonance

All 11 exact moving-mode declarations passed in [48631195516](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48631195516), for 76 certified declarations across the prior four audit modules. The initial scalar assembly run [48631093919](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48631093919) failed before elaborating its candidate, because prepending the source directory shadowed Lake's compiled module path. Commit b6dce734d18300f4583ec8e949470cc4368e270d writes local audit oleans under Lake's existing library path instead; no theorem statements were changed.

The independent EndpointReconstruction module adds 8 candidate statements proving the exact translated Fourier term integral, summability of integral norms on the compact radial interval, exchange of the infinite series with the actual integral, and the transfer of a uniform nonzero-frequency finite-sum estimate to the full actual integral. The smoothness majorant is used only for convergence, not in the quantitative endpoint constant. Strict CI is pending. Once these and the scalar finite-sum assembly pass, the remaining upper-bound work is the substitution H^2=|M|, the p=0 case, full joint jets (and slow fibers), real and physical transfer. No optimality or literature priority claim yet.

## 16. Resonant scale and the exact algebraic contradiction

The independent EndpointPellScale module adds 6 candidate statements using the already certified Pell frequencies. For W_n=weight(k_n) and M_n=W_n/|symbol(k_n)|, n>0, it proposes the exact inequalities W_n^2/2 <= M_n <= 6 W_n^2 and M_n*|symbol(k_n)|=W_n. The final algebraic theorem shows that uniform constants A,K>=0 and B>0 cannot satisfy B W_n^m <= K A W_n^(m+2p-1) M_n^(-p) for all n>0 and p>=1. Multiplying by M_n^p and cancelling the positive powers forces B W_n <= K A 2^p, contradicting W_n>=1+n. Strict CI is pending. This theorem deliberately keeps the analytic moving-source jet comparisons as premises. To claim sharpness we must prove these comparisons for actual sources, choose a nonzero bump, and discharge the complex/real distinction. This does not claim a lower bound for a restricted physical alias source class.

## 17. Final diagnostics for the three assembly modules

As of 10 December 2026, [scalar 48633756397](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48633756397) printed permitted axioms for six of seven declarations; [reconstruction 48633385835](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48633385835) for four of eight; [Pell scale 48633635924](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48633635924) for five of six. The three directly diagnosed errors were a redundant/fragile conversion in the geometric bound, the named argument identifying the wrong summable sequence, and an unavailable multiplication-cancellation lemma name. This patch replaces them with an explicit calculation, the correct summable target, and a proof by contradiction using multiplication by a positive power. The 76 previously certified declarations are untouched. Strict replay remains pending. The earlier combined IBP integration's full build and axiom audit passed in [48614098957](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48614098957); its original-target Comparator/Nanoda regression was still running.

## 18. Actual scalar and joint-jet endpoint candidates

This stage adds 11 declarations in audit/EndpointJet.lean. It assembles the finite coefficient bound and reconstruction into an actual zero-order totalIntegral estimate using precisely 2p source derivatives; the constant is chosen before the source and M, with H=sqrt(|M|). For p=0 the direct integral bound suffices. It then evaluates full Fréchet tensors in arbitrary fixed direction tuples, preserves support, periodicity and zero torus mean (by differentiating the actual translated slice mean), and uses the existing fixedDeriv_totalIntegral identity. Taking the operator norm gives the candidate totalIntegral_endpoint_finiteJets with m+2p input orders for m output orders in the radial and two torus variables. All statements concern the real operator on complex-valued smooth sources with pointwise zero torus mean. The proof is pending strict CI, and depends on the corrected scalar/reconstruction modules, also awaiting replay. Extra slow fibers, integrated-mean-only sources, real source transfer, physical/local/moving alias estimates, independent reference certification and the full lower-bound jet construction are still required. No claim of final PDE strengthening, sharpness in a restricted source class or scientific priority.

## 19. Scalar finite sums certified; final replay corrections

All seven scalar finite-sum declarations passed strict Lean and the axiom allowlist in [48635035411](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48635035411), including the full finite_oscCoeff_endpoint statement. The six Pell-scale declarations printed only allowed axioms in [48635035414](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48635035414), but two unused-parameter lint diagnostics prevented strict acceptance; the parameters remain in the statement and are renamed with underscores. The reconstruction run [48635035418](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48635035418) identified the inferred summable majorant as (b-a)*(C*w^-4); its remaining diagnostics are a redundant tactic and the exact association of the product. This patch fixes both without altering the statements. The combined joint-jet candidate has not yet been accepted; replay its existing workflow on the corrected revision if its current dependency build fails.

## 20. Sharpness through the radial output derivative

The new independent EndpointResonantPhase module proposes 9 statements. For the actual moving-mode source its real-linear complex phase L has norm at most 3*norm(omega)*weight(k) whenever |M|*|symbol(k)|=weight(k); its evaluation on the unit radial direction has norm exactly norm(omega)*weight(k). The exact derivative tensor of exp(Lx) evaluates to exp(Lx) times the product of L on the direction tuple. This gives the upper bound for the phase jets and a lower bound for the integrated source's m-th joint derivative of |integral psi|*(norm(omega)*weight(k))^m, using only the repeated unit radial direction. It avoids selecting a large angular coordinate. The claims are candidate proofs awaiting strict CI. The product with the compact bump still requires a uniform input jet bound and the actual nonzero bump and real-source transfer. Those are necessary before applying the Pell-scale obstruction to a sharpness theorem. The final PDE statement is not changed.

## 21. Certified reconstruction and Pell obstruction; endpoint replay corrections

The seven scalar finite-sum declarations passed [48635035411](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48635035411), all eight Fourier reconstruction declarations passed [48635856219](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48635856219), and all six Pell scale/obstruction declarations passed [48635856142](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48635856142). Together with the 76 earlier declarations this is 97 strictly audited declarations in the endpoint research modules. The actual scalar totalIntegral theorem (2p source orders) printed only the three allowed axioms in [48636259823](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48636259823), as did seven other declarations in EndpointJet; the strict job nevertheless failed because fixedDeriv_zeroMean had two elaboration errors, affecting the two dependent statements. The correction explicitly exposes the translated slice and its translation parameter, and supplies the affine path derivative and the normalized base point before applying the chain rule. No hypotheses or statements have changed. The joint endpoint is not certified until strict replay succeeds.

The independent moving-phase job [48636163082](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48636163082) failed on a heartbeat timeout at the operator norm bound, two deprecated names, and positivity of the phase bound constant. This patch supplies nonnegativity using weight_pos rather than blind positivity at those diagnosed sites and uses the replacement lemma names. The sharpness construction still needs strict replay, the compact-bump product jet bound and the actual real-source witness; no full sharpness claim is made. The production integration at d04073eb6af0acbe0a5e464fdb83176714cb507e passed its full build and axiom audit, with original-target Comparator/Nanoda still running when checked [48614098957](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48614098957). No duplicate production workflow is dispatched.

## 22. Actual complex sharpness candidate

The previous scalar, reconstruction and Pell-scale audits are all strictly certified (97 distinct declarations in the seven completed audit modules). The current joint endpoint [48641603060](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48641603060) and phase jet [48641602922](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48641602922) replays are running at ee2cbd8a27c6e5780201414dcb5338137ffb4505. This new independent module does not change their inputs or dispatch duplicate runs.

EndpointSharpness proposes 5 declarations: existence of a smooth compactly supported bump with nonzero integral for a<b; bounded derivatives on the compact interval; the norm bound for pulling the bump back by the radial projection; a full input jet bound uniform in k, M and direction; and the no_smaller_budget_complex theorem. The latter has the actual operator, support, periodicity, mean and jet conditions of EndpointJet, but with m+2p-1 input orders, p>=1. Its contradiction uses the same real-linear phase and the certified Pell scale, not an assumed bound on a hypothetical source. It awaits strict CI, including its actual phase dependencies. This establishes no claim about real-source sharpness or downstream physical aliases until the real/physical transfer is checked. Literature priority remains unestablished.

## 23. Certified scalar joint endpoint and ambient slow-fiber transfer

The full eleven-declaration joint-jet endpoint passed strict Lean and the axiom allowlist in [48641603060](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48641603060), bringing the strictly certified endpoint declarations to 108. The latest phase job [48641602922](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48641602922) timed out in movingPhase_norm_le; the dependent upper phase jet could not be checked. Commit bc4210cdade360124bdd099f247d914feda49bb6 raises only that theorem's finite heartbeat budget, not the kernel or axiom policy. The actual complex sharpness candidate is submitted, but depends on this correction and remains uncertified.

The new independent EndpointFiber module proposes 13 declarations, transferring the certified scalar endpoint to the original ambient radial/slow/torus derivative tensor with a fixed slow fiber. It evaluates all directions before restricting to the fiber, proves the mean and periodicity identities for these derivatives, and bounds the affine slice norm by the ambient norm. It then invokes the certified scalar theorem, with the same m+2p budget, including the real-valued pointwise-zero-mean version by the existing isometric complexification. The integrated-mean-only case, physical reconstruction and independent reference audit remain pending. No priority, optimality or final PDE claim is made on the basis of the candidate. Strict CI pending.

## 24. Integration regression certified; sharpness dependency replay

The earlier integrated bound m+2p+min(p,1) passed the entire build, axiom audit and both original Clay target checks using the genuine Landrun sandbox and independent Nanoda kernel in [48614098957](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48614098957), revision d04073eb6af0acbe0a5e464fdb83176714cb507e. The log states that Nanoda accepted the solution. This does not independently certify the new m+2p theorem, which passed its strict Lean audit separately in [48641603060](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48641603060).

The complex sharpness job [48642302178](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48642302178) failed while compiling its imported EndpointResonantPhase module at the old 200000-heartbeat limit, before checking EndpointSharpness itself. The local budget was already corrected in bc4210cdade360124bdd099f247d914feda49bb6, but the sharpness workflow did not track changes to that dependency. This patch adds all four audited local dependencies to its path filters so that a new dependency revision replays the downstream check. The proof statements, kernel, warning policy, and axiom allowlist are unchanged. The standalone phase and ambient-fiber workflows already underway are not restarted by this patch. The new sharpness replay is not a certification until completed successfully.

## 25. Focused phase and ambient fiber replay fixes

At revision 0a983311dc5dfe77fa58ea11a1996013f3568b78 the strict phase job [48643195340](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48643195340) failed only at line 91: positivity of norm(omega)*weight(k) was not inferred. Seven of nine statements printed only the allowed axioms, including the output-jet lower bound. The downstream sharpness job [48643195296](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48643195296) stopped at the same imported proof, before elaborating EndpointSharpness. The fix explicitly uses norm_nonneg and the existing weight_pos. The ambient fiber job [48643195173](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48643195173) failed at the product-translation identity (an undestructured product variable prevented Prod.mk_add_mk from matching) and one unused simp argument. The fix destructures the product and removes that unused argument. All theorem statements and audit settings remain unchanged. All three latest jobs had completed before this patch; their automatic replays remain unverified. The earlier joint endpoint and integration certifications remain valid for their certified revisions. Full sharpness, ambient real transfer and independent endpoint certification are not asserted yet.

## 26. Strict phase and ambient fiber certification; sharpness elaboration

At revision 4e5d0816ac64e048d61c9afd068d92c359344736, the nine moving-phase declarations passed strict Lean and the axiom allowlist [48654133742](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48654133742), as did the thirteen ambient fiber declarations, including the real-valued pointwise-zero-mean transfer [48654133738](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48654133738). These bring the distinct strictly audited endpoint declarations to 130 (108+9+13). They certify the phase derivative upper/lower comparisons and the ambient endpoint, not the full counterexample. The complex sharpness workflow [48654133740](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48654133740) reached EndpointSharpness for the first time after all imported dependencies compiled, but failed in its five declarations. The actual diagnostics concern the smooth-order coercion in the bump existence lemma, an incorrectly specialized product-domain derivative lemma applied to a line function, the base-case order rewrite, an unavailable norm_fst name, two ambiguous bilinear norm applications, and an unproved nonnegativity of the input bound constant. The patch follows the pinned Mathlib bump-existence example and the now-certified fiber norm composition argument, with explicit constants and base-case rewriting. All theorem statements and workflow policies are preserved. The new sharpness replay is pending; neither complex nor real sharpness is certified. The earlier integration regression and independent research audit remain green at their unchanged revisions.

## 27. Compact bump: explicit integration measure

The strict complex sharpness replay [48664992821](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48664992821) at a18e21535351923e782f61c347c37ac74133f0dc has a single elaboration error at EndpointSharpness.lean:44:9. The measure argument of ContinuousLinearMap.intervalIntegral_comp_comm is unconstrained in the standalone have, leaving IsLocallyFiniteMeasure stuck. The exact signature was checked in pinned Mathlib 85e3a25e006c35636f0e53b0e9296caca2685bc0 (Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean). The patch supplies IntervalIntegrable g volume a b and explicitly selects volume. All three intermediate compact bump jet, radial pullback, and full resonance input jet declarations printed only permitted axioms in the failing run. Only the bump existence proof and its dependent no_smaller_budget_complex declaration reported sorryAx from the failed elaboration. Thus the strict complex sharpness audit has not passed; the patch does not alter any statement or verification setting. The 130 previously strictly certified endpoint declarations remain unchanged. Independent real sharpness and physical transfer remain separate obligations. No duplicate runs on the earlier integrated or independent combined branches are dispatched.

## 28. Certified complex sharpness; real projection replay

At revision e6a104bbb8e80de37c3a5dfb6b8e7aeaaa7f8b73 all five EndpointSharpness declarations passed the strict Lean and axiom allowlist check [48679845043](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48679845043), including no_smaller_budget_complex. The actual smooth compact bump, upper input jets and lower output jets therefore prove failure of a uniform m+2p-1 derivative budget for every m>=0, p>=1, either direction and every strip a<b, in the complex pointwise-zero-torus-mean class. Together with the certified upper endpoint this proves optimality among integer total derivative budgets in that class; no restricted physical-source sharpness or literature priority is asserted. The count is 135 distinct strictly audited endpoint declarations (130+5).

The new real projection audit [48680198754](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48680198754) at 1f143da6d443525870d1ef379d76b1bdf1135b1a compiled the five complex dependencies and four of its six new declarations with allowed axioms. The two remaining diagnostics at EndpointRealSharpness.lean:68 and :73 are type mismatches: the coordinate-composition identity was rewritten in the le_opNorm proof, but not in the goal's right-hand tensor norm. This patch rewrites the same identity in both the proof and goal, retaining the same tensor evaluation and all hypotheses. The real sharpness theorem and the independent Comparator/Nanoda audit of the new endpoint remain pending strict verification. The earlier combined integration and independent audit remain certified at their unchanged revisions. No verification settings or production modules are modified.

## 29. Certified real sharpness and physical transfer candidate

All six real sharpness declarations passed strict Lean and the three-axiom allowlist in [48683767633](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48683767633), revision 9a5e0e96791258df55c4fbf00848813a8b851302, including no_smaller_budget_real. Thus 141 distinct endpoint declarations are now strictly certified (135+6), and the uniform loss m+2p is optimal among integer budgets for the smooth real and complex periodic pointwise-zero-torus-mean radial-strip sources for p>=1 and a<b. The result is not an optimality assertion for a restricted physical class. The previous real-sharpness failure 48680198754 had precisely the two tensor norm type mismatches recorded in Section 28; both are resolved by the successful replay.

The new audit/EndpointPhysical.lean module reuses the zero-loss centering argument from the certified combined-IBP branch at ef3be4cd42b999f552df0f6ce87ee83ce2b4f141 (not a new independent invention) and replaces the older integral budget with the now-certified EndpointFiber.real_totalIntegral_endpoint_fiber. Its four new endpoint transfer statements cover integrated radial mean zero on each slow fiber, physicalTotal on fixed and local slow fibers, and compactAlias on the actual moving gauge. The proof preserves the previous physical hypotheses and operators, and uses the same chart, localization and cutoff bounds. Its separate strict workflow checks all 17 theorem declarations in the new module, including the reused centering lemmas; those are not counted as new certified results before CI succeeds. The prior combined build and original-target Comparator/Nanoda remain successful. No duplicate runs were dispatched, no production file changed, and the independent new endpoint certification and any literature-priority or restricted physical-class sharpness claims remain separate obligations.

## 30. Strict physical transfer certified; independent endpoint replay staged

All 17 EndpointPhysical declarations passed the strict Lean check and three-axiom allowlist in [48692285594](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48692285594), revision 9ee8ad97ec771619a83cda45cea6abddc05661ac, job 149670479325. This includes the four m+2p transfers to integrated mass zero, fixed physical fibers, local physical domains and the actual moving compactification alias. There are now 158 distinct certified declarations in the endpoint modules (141+17), including 13 reused centering declarations, not 158 independent new mathematical results. The prior real and complex optimality theorems apply to the general radial-strip class, not automatically to the restricted physical source class.

This patch prepares a separate Comparator/Nanoda audit of nine central results: the joint endpoint, two ambient fiber endpoints, complex and real sharpness, and the four physical transfers. It uses the frozen strict-proof revision 9ee8ad97ec771619a83cda45cea6abddc05661ac as a reference, adds nine explicitly restated type-checking examples against baseline operators, and stages a separate copy of the current solution with only local import paths relocated. The reference is a frozen proof snapshot, not an independently derived proof; its purpose is exact statement comparison and regression. No unproved reference placeholders, new axioms, or changes to original modules are needed. Comparator uses genuine pinned Landrun, its builtin Lean kernel and the pinned independent Nanoda kernel with the same three-axiom allowlist. The two module trees are not imported into each other. The workflow has not yet passed; no independent endpoint certificate is claimed. Earlier independent combined audit [48605259456](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48605259456) and original-target integrated regression [48614098957](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48614098957) remain successful at their respective revisions. No duplicate previous jobs, no changes to production code, no priority or stronger PDE claim.

## 31. Independent endpoint replay certified (11 December 2026)

The nine-statement Comparator replay [48700479999](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48700479999), job [149698511332](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48700479999/job/149698511332), completed successfully at cff382b87b66c96aee43dbf70d781990061a0478. The staging script verified the unchanged baseline and disjoint reference/solution module imports; the genuine Landrun sandbox ran the pinned Comparator with Nanoda enabled and the three-axiom allowlist. The actual job log ends with "nanoda kernel accepts the solution" and "Lean default kernel accepts the solution". The nine selected statements include the joint and ambient endpoints, real and complex no-smaller-budget results, and all four integrated-mean/physical transfers. This is independent kernel and exact-statement verification against a frozen certified proof snapshot, not an independent mathematical derivation or an additional nine distinct theorem declarations. The count remains 158 audited declarations.

The earlier combined research audit [48605259456](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48605259456) and full integrated build and original-target regression [48614098957](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48614098957) remain successful at their original revisions. The next integration stage belongs on research/combined-ibp-integration, not this frozen-baseline research branch: first relocate the certified analytic core and audit it against the combined production baseline, then adapt the fiber and physical consumer chain without changing older statements. No new final PDE theorem, restricted-class optimality or literature priority is asserted.

## Finite-order consumer audit (11 December 2026)

The integration branch at a12e03ed2dbe2368b58862fb43fee658ecdeb64c is still running its full build and original-target regression [48707951087](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48707951087); the relocated 79-declaration core audit already passed its step. This independent round does not alter that branch or dispatch another integration run.

In the actual consumer NavierStokes/GaugeAliasDecay.lean, localBandJets_compactAlias_gain chooses p before obtaining a quantitative bound from PhysicalMeanDomain.LocalBandJets. The earlier integrated version extracts order m+2p+min(p,1); the baseline research branch uses m+3p+4. LocalBandJets itself quantifies over every order and is not a finite regularity assumption. The new isolated EndpointBand module proposes compactAlias_bandJets_endpoint: for fixed m,p and beta <= alpha+kappa*p, a single uniform input jet bound through m+2p with weight epsilon^alpha L^k implies an output jet bound through m with weight epsilon^beta L^(k+q*p), using the actual moving compactAlias and inverse-frequency bound. Its all-order corollary selects p before extracting the seminorm. Constants and exponent bookkeeping reuse the original consumer argument and the independently checked physical endpoint. Both declarations await a dedicated strict CI; they do not assert that the smoothness hypotheses can be weakened, that the final PDE construction needs only finitely many derivatives, or that the physical restricted class has sharp loss. No new originality claim. The next integration step remains relocation of the fiber proof below GaugeAliasDecay and reuse of the existing zero-loss centering lemmas, without cycles.

## Finite-order band audit: namespace disambiguation (11 December 2026)

The strict band workflow [48711375047](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48711375047) at 1b730e9f8b834e9d60db539b70f74b36fc367c02 failed after building its dependencies. The actual diagnostics at lines 29 and 70 concern overloaded Point and Plane: LocalSignedRequest.Point is already a Type and LocalSignedRequest.Plane and TorusInverse.Plane are both in scope. The patch qualifies the two source domain annotations as GaugeAliasDecay.Point TorusInverse.Plane, exactly as in the previously certified compactAlias_endpoint_local in EndpointPhysical.lean. The unqualified annotation was introduced in the prior round; no proof body, intended mathematical hypothesis or audit policy is changed. The reported sorryAx and missing declaration are consequences of failed elaboration, not permitted axioms. Both band declarations remain uncertified until a successful strict replay. The repeated independent nine-statement endpoint audit [48711374916](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48711374916) succeeded at 1b730e9f8b834e9d60db539b70f74b36fc367c02. The integration run [48707951087](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48707951087) remains in its full README build after passing the relocated core audit and targeted changed-module/Clay build; no duplicate integration run is requested. The 158 previously audited endpoint declarations remain certified. Finite differentiability itself, restricted physical sharpness and literature priority remain open.

## Finite band gain certified; scalar finite differentiability candidate (11 December 2026)

At a1810c0f725fb4198c3f582a8ff230ef3edbd74b both new band-gain declarations passed strict Lean and the three-axiom allowlist in [48715128974](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48715128974), job 149747660506. Its actual log reports OK for compactAlias_bandJets_endpoint and localBandJets_compactAlias_endpoint_gain. The distinct strictly audited endpoint count is now 160 (158+2). The repeated nine-statement independent replay [48715129062](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48715129062) also passed at that revision; it does not independently certify the two new band statements. The integration job 149723757404 in [48707951087](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48707951087) passed the relocated 79-declaration core audit, targeted build, full README build and original-target Lean checks at a12e03ed2dbe2368b58862fb43fee658ecdeb64c; its separate original-target Comparator/Nanoda job 149756396655 remains in progress. No duplicate integration job is started here.

The new isolated EndpointFiniteLine module takes a small next step toward genuine finite differentiability (as opposed to finite quantitative seminorm control). It uses the same oscIntegral and oscIntegral_ibp_once as the certified smooth analysis. The three candidate statements establish closed-strip support of iterated scalar derivatives, exact repeated IBP for a C^q source with closed-strip support, and its inverse-frequency norm estimate for purely imaginary nonzero slope. The boundary terms are derived from support and continuity rather than assumed. The pinned Mathlib revision 85e3a25e006c35636f0e53b0e9296caca2685bc0 provides support_deriv_subset and contDiff_nat_succ_iff_contDiff_one_iteratedDeriv; the project already has RadialAlias.endpoint_zero_of_support. All three new statements await strict CI. This does not yet prove the finite-regularity joint torus endpoint C^(m+2p) -> C^m: finite-order coefficient differentiation, Fourier reconstruction and output jet commutation or an approximation/density argument are still required. All older statements and verification workflows are unchanged. No final PDE strengthening or literature priority is claimed.

## Scalar finite differentiability certified; actual coefficient candidate (11 December 2026)

At a7f7c40f813aa49c67bcf2189eed50cdc4c85469 [48722683894](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48722683894), job 149772669866, printed OK for all three scalar finite-line declarations with precisely Classical.choice, Quot.sound and propext. The distinct strictly audited research count remains 163. The repeated nine-statement replay [48722683752](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48722683752) passed. Stage-1 integration [48707951087](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48707951087) succeeded. Stage 2 at b5ec73f98a469ee55d65d945196ef833454cb0df [48730374734](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48730374734) passed core and 13-declaration fiber audits and targeted build including the original Clay targets. Full build and independent regression remain pending. No duplicate integration run is requested.

EndpointFiniteCoefficient proposes seven finite-regularity declarations, using the original weightedSource and double Fourier integral. The continuous base case uses intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' in pinned Mathlib 85e3a25e006c35636f0e53b0e9296caca2685bc0. Higher orders adapt the existing TransportPrimitive argument. The actual coefficient scalar IBP norm bound uses iteratedDeriv of the coefficient curve; identification with coefficients of parameterJet, finite mixed moments, reconstruction and output jet commutation remain separate tasks. All seven declarations await strict CI. No joint finite-regularity or stronger PDE theorem is claimed. All prior proofs and verification policies remain unchanged.

## Coefficient differentiability certified; finite radial jet commutation candidate (11 December 2026)

All seven finite-coefficient statements at 351fd03c6776e4c0c65aa1653bd623b674080ad6 passed strict Lean and the three-axiom allowlist [48738823632](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48738823632), job 149825739992. The distinct strictly audited endpoint count is 170 (163+7). The repeated independent nine-statement replay [48738823432](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48738823432) passed, without independently certifying the seven new declarations. Stage 2 integration at b5ec73f98a469ee55d65d945196ef833454cb0df [48730374734](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48730374734) now passed both integrated and original-target Comparator jobs (149797960159 and 149832857505). The production physical consumers still retain their earlier budgets; no final PDE strengthening follows.

This round adds six candidate declarations to EndpointFiniteCoefficient. The existing first-derivative coefficient proof is adapted to C^1 using the already certified finite parameter integral lemmas. The q-order identity uses induction on the source with exactly q joint derivatives, and the actual parameterJet, not a surrogate source. The final inequality replaces iteratedDeriv of the coefficient curve by the coefficient of the differentiated source. All previous statements and proof bodies remain intact; the strict audit list is extended, not replaced. This candidate still requires CI, including verification of the finite-order derivative/iteration rewrites. Mixed moments, finite joint reconstruction, finite-regularity physical transfer, and literature priority remain open. No integration run is duplicated.

## Finite radial coefficient commutation certified; finite scalar sums candidate (11 December 2026)

At 46e134df060028575ef111df213aae0a41b90348, all 13 EndpointFiniteCoefficient statements passed strict Lean and the three-axiom allowlist [48747104679](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48747104679). The six additions bring the distinct research count to 176 (170+6). The separate nine-statement independent replay [48747104634](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48747104634) passed, without independently certifying the six new statements. Stage 3 of integration at 186eecaab5252f9a69e46b8ae9d24ba1703e3697 [48756508852](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48756508852) passed relocated core/fiber audits and targeted build including original targets; full build and final independent regression remain in progress/pending. No duplicate integration run is dispatched.

The isolated EndpointFiniteScalar candidate reuses the existing oscCoeff, MomentBudget, dyadic decomposition, low-ball and high-shell estimates and their constants. It replaces the infinite differentiability premise by C^(r+1) in the scalar assembly conditional on the unchanged mixed moment budget. Five declarations are staged: finite regularity of radial jets, finite weighted integrated coefficient sums, low-ball estimate, high-shell estimate and the uniform finite sum endpoint. The coefficient estimate uses the already certified finite radial commutation. The older smooth statements and all verification policies are unchanged. These five are candidates until strict CI passes. The mixed moment budget is not yet derived from finite joint jets, nor has finite joint reconstruction or physical finite regularity been proved. No new priority or final PDE claim.

## Finite scalar assembly: normalize the differentiability index (11 December 2026)

The strict finite-scalar run [48766151020](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48766151020), job 149918263259, at b0ad88ad10a7b239f7ad81c9b28a59fb2313131c, reported one elaboration error at EndpointFiniteScalar.lean:29:42. After coercion into the differentiability order type, the given index is n+(q+1), whereas parameterPartial_finite requires (n+q)+1. The original simplification only specified Nat.add_assoc, not associativity in the coerced order type. This one-line proof correction explicitly normalizes both. All five candidate declarations depend on the failed lemma, so none is counted as certified until the strict replay passes; no theorem statement, workflow, or hypothesis is altered. The previously certified 176 declarations remain unchanged. The independent nine-statement replay [48766151095](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48766151095) passed at the same revision but does not certify the new finite-scalar declarations. The stage-3 integration [48756508852](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48756508852) remains in its full-build stage; no duplicate integration run is dispatched. The next separate task is to derive MomentBudget from finite joint jets and then reconstruct the integral. No finite joint endpoint or new priority claim is made.

## Finite scalar sums certified; finite plane quadratic moment candidate (11 December 2026)

At 68e07a6da8a95d52e55af8133ce05d90fe13b11c the five finite-scalar declarations all passed strict Lean and the three-axiom allowlist [48772085514](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48772085514), job 149938535491. The distinct research count is 181 (176+5). The nine-statement independent replay [48772085669](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48772085669) also passed; it does not independently replay those five. Stage-3 integration [48756508852](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48756508852) passed its integrated job, including the full README build and 56-declaration audit; its separate Comparator/Nanoda job is still running at inspection. No duplicate integration run is requested.

This round appends seven candidate declarations in the separate EndpointFinitePlane namespace in EndpointFiniteScalar.lean. They adapt the existing SmoothFourierData and QuadraticFourierData proofs to finite order, using the original unit-square coefficient, actual coordinate jets, periodic boundary cancellation, dominant-coordinate split, and existing continuous periodic Bessel inequality. The finite-plane moment bound retains the constant 2*3^q and requires C^q, not C-infinity. The existing five strict audit entries remain; seven entries are appended. All older proof bodies, original modules and verification policies are unchanged. The seven new statements await strict CI. The remaining mixed-moment task is to transfer the finite joint Frechet jet bounds to the radial jet and its pure torus-coordinate slice jets, then instantiate MomentBudget without extra derivatives. No joint finite endpoint or literature priority is claimed.

## Stage-3 physical integration certified; finite plane final proof correction (11 December 2026)

At 186eecaab5252f9a69e46b8ae9d24ba1703e3697, [48756508852](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48756508852) completed successfully: integrated job 149885216004 passed the full README build and integrated/original-target audit; independent Comparator job 149939863517 passed both original Clay targets with the genuine Landrun sandbox and independent Nanoda kernel. This certifies stage 3, including the physical gauge consumer wired to the m+2p budget, not a new finite-regularity final PDE theorem. The separate combined-IBP reference [48605259456](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48605259456) at ef3be4cd42b999f552df0f6ce87ee83ce2b4f141 and nine-statement independent replay [48775544356](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48775544356) at 628aff30a1cadffc6582119b818ae62270f2be90 also passed.

The finite-plane run [48775544358](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48775544358), job 149950353399, at 628aff30a1cadffc6582119b818ae62270f2be90 reported a single elaboration error at EndpointFiniteScalar.lean:336:56: broad simplification of the composition proof changed the syntactic presentation of swapFunction f. The six preceding finite-plane declarations printed exactly the three allowed axioms; the final square-moment declaration printed sorryAx due to that error, so the strict workflow correctly failed. This correction first names the finite regularity of swapFunction f by the same definitional composition as the existing smooth proof, then rewrites only Nat.zero_add before applying the named fact. No statement, mathematical hypothesis, audit list or workflow changes. The last fully successful research audit count remains 181; the seven additions await a successful strict replay. The mixed radial/plane moment bound from finite joint Frechet jets and finite joint reconstruction remain open. No duplicate integration run is dispatched and no priority or stronger final PDE claim is made.

## Finite plane moments certified; joint mixed-moment candidate (11 December 2026)

At 2438ab3da3c3ce071255620881e85811572a9149, strict run [48784783457](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48784783457), job 149982202184, passed all twelve finite-scalar and finite-plane declarations. The seven finite-plane additions each printed OK with exactly Classical.choice, Quot.sound and propext. The distinct research audit count is 188 (181+7). The independent nine-statement replay [48784783360](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48784783360) passed separately; it does not independently replay these seven additions. Stage-3 integration and the separate combined-IBP reference remain successful at 186eecaab5252f9a69e46b8ae9d24ba1703e3697 and ef3be4cd42b999f552df0f6ce87ee83ce2b4f141, respectively.

The new EndpointFiniteMixed namespace stages eight declarations adapting the actual joint directional and radial jet proofs, slice commutation and square-moment estimate to finite differentiability. The final candidate supplies the original MomentBudget from ContDiff of order n and FiniteJetBound n with the same constant 2*3^n*C, using q+r <= n. It uses the certified finite-plane theorem and finite radial differentiability, not a separate moment assumption. The proof bodies and statements of all older declarations remain unchanged, and eight entries are appended to the strict audit. These eight are candidates pending strict CI; no joint Fourier reconstruction, finite joint output estimate or stronger final PDE theorem is asserted. No duplicate integration run or literature-priority claim is made.

## Finite mixed moments: strict lint correction (11 December 2026)

At f18ff2882b28043c257c472e853c6d1e997221c6 the finite-scalar audit [48794729765](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48794729765), job 150016758144, printed exactly propext, Classical.choice and Quot.sound for all eight new EndpointFiniteMixed declarations, including momentBudget_of_finiteJets_finite. Its only diagnostic in the audit module was an unused simp argument, Nat.add_assoc, at line 404 of repeatPartial_contDiff_finite. The strict job failed as intended; no new declaration is counted as strictly certified. This patch removes only that argument at the diagnosed site, keeping add_assoc and leaving all statements, other proofs, and verification policies unchanged. The count remains 188 until strict replay passes. The independent nine-statement replay [48794729644](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48794729644) succeeded at the same revision; it does not independently certify these eight additions. The physical integration regression [48756508852](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48756508852) remains successful at 186eecaab5252f9a69e46b8ae9d24ba1703e3697, and the separate combined reference [48605259456](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48605259456) remains successful at ef3be4cd42b999f552df0f6ce87ee83ce2b4f141. No integration run is duplicated. The next mathematical obligation is finite-regularity reconstruction of the actual integral (including the borderline two-derivative scalar case), followed by finite-order joint jet commutation. No finite joint endpoint or scientific priority is claimed.

## Finite mixed moments certified; reconstruction bridge candidate (11 December 2026)

At 276ea25987be62eeb4ca673eca617b73334d93e9, strict run [48802941398](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48802941398), job 150045571596, passed all twenty finite-scalar, plane and mixed declarations. All eight new EndpointFiniteMixed statements printed OK with exactly Classical.choice, Quot.sound and propext. The distinct research audit count is 196 (188+8). The same-revision nine-statement independent replay [48802941508](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48802941508) was still in progress when checked; it is not duplicated. The stage-3 integrated regression and combined reference remain successful.

The new isolated FiniteReconstructionBridge module stages six declarations. Cauchy-Schwarz applied to the order-two square moment and the already proved summable inverse-fourth lattice weight gives absolute coefficient summability and a uniform finite integrated norm bound. The latter implies summability of the integrated translated-term norms via summable_of_sum_le (verified in the pinned Mathlib InfiniteSum/Real source). Native torus reconstruction is adapted from the existing smooth proof, requiring continuity and absolute summability rather than smoothness. This provides the candidate pointwise translated-series identity for t in the actual interval. A separate path-scoped strict audit is added so the pending independent replay and the completed finite-scalar workflow are not duplicated; older workflow files and all existing statements are unchanged. The six declarations are candidates, not counted until strict CI passes. Interchanging the integral and series using the interval-local identity, the final finite scalar estimate, and joint finite output jets remain subsequent obligations. No new priority or final PDE claim is made.

## Finite reconstruction bridge: pointwise nonnegativity elaboration (11 December 2026)

The isolated strict audit [48805318383](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48805318383), job 150053970906, at 050045dccec04ce99cde1ed7bf290ccf18c0ea95 failed at FiniteReconstructionBridge.lean:62:8. The nonnegativity goal supplied by summable_of_sum_le is expressed as application of the zero function and an unapplied lambda body; the rewrite intervalIntegral.integral_of_le could not match the interval integral in that expression. This patch makes the definitionally equal pointwise nonnegativity goal explicit with change, then keeps the existing interval-integral and norm-nonnegativity proof. No statement, other proof, hypothesis, or audit policy is changed. Five of the six declarations printed only the three allowed axioms in the failed run; the integrated-norm summability declaration had sorryAx from the failed elaboration. All six remain candidates until strict CI succeeds; the previously certified distinct count remains 196. The nine-statement replay [48802941508](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48802941508) at 276ea25987be62eeb4ca673eca617b73334d93e9 completed successfully, as did the integration regression [48756508852](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48756508852) and combined reference [48605259456](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48605259456) at their unchanged respective heads. No duplicate integration run is dispatched. Interchange of the series with the interval integral, the resulting finite scalar bound, and finite joint jet commutation remain to be proved. No new priority or final PDE claim is made.

## Two-derivative reconstruction bridge certified; actual finite scalar endpoint candidate (11 December 2026)

At 75bd74f23fce480cc5b357441c2d48eaa82ea2ec, strict run [48816361135](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48816361135), job 150093006257, passed all six FiniteReconstructionBridge declarations, each with exactly Classical.choice, Quot.sound and propext. The distinct research audit count is 202 (196+6). The integrated regression and independent combined reference remain successful at 186eecaab5252f9a69e46b8ae9d24ba1703e3697 and ef3be4cd42b999f552df0f6ce87ee83ce2b4f141, respectively.

Five candidate declarations extend the isolated reconstruction bridge. The continuous translated term uses the certified finite coefficient differentiability. The integral congruence uses the already certified series reconstruction only on the actual interval, then the same integral_tsum_of_summable_integral_norm lemma as the smooth reconstruction. The integrated norm summability gives the coefficient norm summability and the zero-mode removal transfers finite-set estimates to the actual totalIntegral. Finally the scalar endpoint candidate adapts the existing p=0/p>0 proof with exactly 2p joint derivatives and FiniteJetBound, using the certified mixed budget and finite scalar sum bound. The order-two budget is a restriction of the order-2p budget when p is positive. This retains the constants, source support, periodicity and zero-mean conditions of the smooth theorem. All five are candidates until strict CI passes. The six existing statements and all earlier audit entries remain unchanged; the isolated allowlist is extended. No integration workflow is duplicated. Finite joint output jet commutation remains open; no stronger PDE or scientific priority claim is made.

## Actual finite scalar endpoint: three elaboration corrections (11 December 2026)

The strict reconstruction run [48827937318](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48827937318), job 150134183630, at fd333ce442e102449efdf626d2d0328e5d3a66a0 reported three diagnostics in FiniteReconstructionBridge.lean: (1) line 152, integral_tsum_of_summable_integral_norm returns the reverse orientation of the stated equality, so use its symmetry; (2) line 210, the doc comment must follow the scoped open rather than precede it; (3) line 246, exact_mod_cast did not normalize the literal two in the extended differentiability order, so first use the explicitly coerced natural order two, matching the existing finite-order proofs, then simplify it to the required ContDiff order. The patch addresses only these three diagnostics; all theorem statements, quantitative constants, source hypotheses, and audit policies are retained. The six previous reconstruction declarations remain certified at 75bd74f23fce480cc5b357441c2d48eaa82ea2ec [48816361135](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48816361135). None of the five new declarations is counted as strictly certified until the new run passes; the distinct research count remains 202. The physical integration [48756508852](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48756508852) and independent combined reference [48605259456](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48605259456) remain successful at their unchanged heads. No duplicate workflow is dispatched. Finite joint jet commutation and the full finite-regularity estimate remain open, with no stronger final PDE or scientific-priority claim.

## Scalar finite endpoint certified; joint finite differentiability candidate (11 December 2026)

At 6ee691d5ab1dd5e8d21bcbbac695cd45e4e968b6, the strict finite reconstruction audit [48839025843](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48839025843) succeeded. The five additions, including totalIntegral_endpoint_zero_finite, bring the distinct strictly audited research count to 207 (202+5). The estimate at order zero now genuinely requires only C^(2p), periodicity, radial support, slice mean zero and the stated finite jet bound; p=0 is included. The physical consumer integration and both original-target Comparator/Nanoda checks remain successful at 186eecaab5252f9a69e46b8ae9d24ba1703e3697 [48756508852](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48756508852). The independent combined reference [48605259456](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48605259456) remains unchanged and successful.

The isolated FiniteJointEndpoint module proposes twelve new declarations. It adapts the original TransportPrimitive fixed-interval germ and parameter derivative proofs to finite regularity, proves support, periodicity and slice mean preservation for actual directional jet evaluations, keeps the product of direction norms in the quantitative bound, and commutes the actual integral with those tensor evaluations. The final candidate totalIntegral_endpoint_joint_finite explicitly concludes both ContDiff of order m and FiniteJetBound m from ContDiff of order m+2p and FiniteJetBound m+2p, using the certified scalar theorem and preserving every other source hypothesis. All twelve declarations await strict CI; no new certification, joint finite endpoint theorem, physical finite-regularity transfer, or stronger final PDE claim is asserted yet. The existing modules, checks and theorem statements are unchanged. The dedicated workflow builds the actual dependencies and strict local modules and checks exactly the twelve new declarations against the same three-axiom allowlist. No integration run is duplicated or priority claim made.

## Joint finite endpoint certified; finite slow-fiber candidate (11 December 2026)

The strict joint audit [48849782768](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48849782768), job [150211824461](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48849782768/job/150211824461), at 44ddee86a305113a997932ff95cb97fc478463a8 passed all twelve new declarations. Each printed OK with exactly Classical.choice, Quot.sound and propext. The distinct strictly audited research count is now 219 (207+12). In particular totalIntegral_endpoint_joint_finite proves both actual C^m differentiability and the uniform jet estimate K*C*|M|^(-p) from genuine C^(m+2p), the finite quantitative jet bound, periodicity, radial support, and slice mean zero. It covers all natural m,p including zero. This is an operator theorem, not a finite-regularity PDE existence claim. The earlier independent combined-IBP reference [48605259456](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48605259456) remains successful; the earlier integrated full build and original-target regression [48756508852](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48756508852) remain successful. Stage 4 of integration [48850138925](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48850138925) at 65a3baa27e42996ee404eeea2af9c7daa0f0a19d was still active when checked; no duplicate run is launched.

FiniteFiberEndpoint stages thirteen declarations extending the same finite differentiability argument to an arbitrary normed slow space S. The actual ambient jet is evaluated before restriction to the fiber; the affine restriction has linear norm at most one, so the quantitative hypothesis need only hold on the selected fiber. The candidate totalIntegral_endpoint_fiber_finite retains global periodicity, radial support and slice mean zero and uses only m+2p derivatives. The first lemma separately proves C^m regularity of the actual integral. Real-valued transfer, finite-order centering and physical/local cutoff transfer are not claimed. A dedicated strict workflow compiles the previous modules and audits precisely the thirteen additions against the same allowlist. All new declarations are candidates pending CI. Original modules, previous workflows and theorem statements remain unchanged; no scientific priority claim is made.
