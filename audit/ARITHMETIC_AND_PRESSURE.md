# Next research stage: arithmetic separation and pressure flux

09 December 2026. Research work in the Álvaro Coelho de Alencar Neto fork, developed with AI assistance. This note records an analytic derivation and formalization targets, not a novelty claim or a new solution of the Millennium problem.

## Certified baseline

Run [48304977150](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48304977150), at integration commit 0adfb386043fa7fe681e5e300104699fd7592e1a, completed both jobs successfully. The independent job 148322253480 reports both original targets, the three permitted axioms (propext, Classical.choice, Quot.sound), and "nanoda kernel accepts the solution". The three-derivative integration is the preserved baseline. Independent acceptance of the final statements does not certify semantic identity with the manuscript's intermediate arguments.

## A. Two-derivative directional inverse: analytic derivation

Use precisely the existing symbols in NavierStokes/TorusInverse.lean: w(k)=1+|k1|+|k2|, sigma_d(k)=k dot vector(d), m_d(k)=(omega*sigma_d(k))^{-1}, omega=2*pi*i, m_d(0)=0. The existing theorem reciprocal_symbol_bound gives |sigma_d(k)|^{-1} <= 6 w(k) for k != 0, for both radial and temporal directions. No new Diophantine hypothesis is needed.

**Separated values in finite balls.** Let R>=1 and take distinct nonzero k,l with w(k),w(l)<=R. Linearity gives sigma_d(k)-sigma_d(l)=sigma_d(k-l), and w(k-l)<=w(k)+w(l)<=2R. Thus their separation is at least delta=1/(12R). Also every nonzero value has absolute value >=1/(6R)>=delta. On the positive side, sort the values in increasing order; the j-th value is >=j delta for j>=1. Apply the same argument to the absolute values on the negative side. This works for every finite subset of the ball, without counting all lattice points. Consequently,
$$\sum_{0<w(k)\le R,\ k\ne0}|\sigma_d(k)|^{-2}\le 2\delta^{-2}\sum_{j=1}^{\infty}j^{-2}\le576R^2.$$
The last inequality uses sum j^{-2} <= 2, obtained by bounding the tail by the integral of x^{-2}. Ball finiteness follows from bounded integer coordinates.

**Dyadic summation.** Split w(k) into shells 2^j<=w(k)<2^{j+1}, j>=0. A shell contributes at most
$$2^{-4j}\,576\,2^{2(j+1)}=2304\,4^{-j}$$
to the sum of |sigma_d(k)|^{-2}/w(k)^4. The zero mode is omitted (or assigned zero in the multiplier). Summing the geometric series gives the explicit certificate target
$$\sum_k \frac{|m_d(k)|^2}{w(k)^4}\le 3072|\omega^{-1}|^2.$$
In Lean, prove uniform finite-subset bounds first and then use nonnegative summability, so the total-sum convention for nonsummable functions cannot disguise a failure.

**Apply the already certified source moment.** For a(k)=Fhat(k), Cauchy–Schwarz gives for p>=0
$$\sum_k w(k)^p |m_d(k)a(k)|\le
\left(\sum_k w(k)^{2(p+2)} |a(k)|^2\right)^{1/2}
\left(\sum_k |m_d(k)|^2 w(k)^{-4}\right)^{1/2}.$$
The first factor is controlled by QuadraticFourierData.coefficient_square_moment_bound, with q=p+2, by 2*3^{p+2} times the maximum of the source and its two pure derivatives of order p+2. Hence the analytic estimate (with a constant depending on the derivative order and direction) is
$$\|N^{-1}F\|_{C^p}\le C_p\|F\|_{C^{p+2}}.$$
For solving the directional equation require zero mean as before; the multiplier estimate itself zeros the zero mode. For mixed jets in the finite-dimensional parameter family, a parameter derivative differentiates the source and a torus derivative adds a factor bounded by |omega| w(k). For a word with p torus derivatives and q parameter derivatives the required source order is p+q+2. This gives the analytic route to the same JetBound statement as inverse_finiteJets_three, replacing n+3 by n+2. The Lean proof must implement the corresponding induction (or derivative-word-to-jet equivalence); it is not yet certified.

### A.1. Repeated inversions: avoid paying the overhead on every application

For r>=1 fixed directions d_1,...,d_r, let M=product m_{d_i}, and B=6|omega^{-1}|. Use the separation bound for one factor and the already proved pointwise bound |m_d(k)|<=B w(k) for the others:
$$\sum_k\frac{|M(k)|^2}{w(k)^{2(r+1)}}\le B^{2(r-1)}\sum_k\frac{|m_{d_1}(k)|^2}{w(k)^4}.$$
Combining with the same quadratic source moment proves analytically a loss of r+1 integer derivatives for the product multiplier, rather than 3r from repeatedly applying the certified three-derivative estimate. This applies to fixed commuting Fourier inverses only: variable coefficients, nonlinear products, coordinate changes and all radial cutoff costs must be accounted for separately. Do not automatically replace the 6p alias budget without tracing its entire dependency chain. A generic mixed-jet theorem for multipliers with a weighted quadratic bound would make this reusable.

### A.2. Originality

The argument is a concrete use of classical small-divisor separation. Relevant prior work: H. Rüssmann, On optimal estimates for the solutions of linear partial differential equations of first order with constant coefficients on the torus, Lecture Notes in Physics 38 (1975), pp. 598–624; Note on sums containing small divisors, Comm. Pure Appl. Math. 29 (1976), pp. 755–758. See also [Figueras–Haro–Luque, arXiv:1703.06809](https://arxiv.org/abs/1703.06809). Neither the integer loss nor the arithmetic method is claimed as a new mathematical discovery. The particular Lean implementation and downstream integration may be valuable independently.

## B. Second discrepancy: pressure flux

[Bastounis–Circelli–Hansen, arXiv:2610.08144, Example 3.3](https://arxiv.org/html/2610.08144v1#S3.SS2) compare manuscript (10.19) with exists_uniform_actual_pressure_flux_bound in NavierStokes/R3/PressureFlux.lean. Write A_R for the localized L2 gradient norm and B_R=||phi_R^4 w||_6. Their comparison identifies the extra A_R in the formal estimate, a different cutoff split, and the use of L2/Sobolev instead of derivative-free Lp Riesz boundedness. This is a semantic discrepancy, not a claim that either final formal theorem is false.

**Concrete route to the manuscript RHS under the existing uniform data norms.** Let T_ij be the existing double Riesz operator; M=||w||_2, U=||u||_3, G=||g_ij||_1, 0<=phi_R<=1, |grad phi_R|<=D/R. Use h=phi_R^4 and psi=8 phi_R^3 w dot grad phi_R. Their product is the actual flux test w dot grad(phi_R^8).

The dual pairing splits exactly as <g,T(h psi)>=<h g,T psi>+<g,[T,h]psi>. Existing pressurePair_decomposition and actual_flux_eq_canonicalCutoffFlux supply the corresponding formal framework; integrability and real/complex conventions need explicit checks.

Interpolation of |w| and |phi_R^4 w| gives ||phi_R^2 w||_3<=M^{1/2}B_R^{1/2} and ||phi_R^3 w||_4<=M^{1/4}B_R^{3/4}. Thus ||psi||_3 <= (8D/R) M^{1/2} B_R^{1/2}, and ||psi||_4 <= (8D/R) M^{1/4}B_R^{3/4}. Also ||phi_R^4 g||_{3/2} <= M B_R + 2U M^{1/2} B_R^{1/2}, by the tensor difference bound and Holder (2,6) and (3,3). In particular, there is no need to strengthen the existing U=||u||_3 bound to L6.

**Missing formal theorem:** derivative-free ||T_ij psi||_3 <= C||psi||_3 on Schwartz tests, for the existing Fourier multiplier rieszTest. Classically this is the Calderon–Zygmund Lp theorem. It is not supplied by the inspected RieszTestOperators.lean, whose L6 estimate uses a derivative. Once this missing theorem is proved in Lean, the local pairing is bounded by C/R times (M^{3/2} B_R^{3/2}+2UM B_R), which is bounded by a uniform constant times R^{-1}(B_R+1)B_R^{1/2} (since B_R^{1/2}<=B_R+1).

**Commutator.** The existing R3/HeatKernelCommutator.lean theorem riesz_commutator_pair_bound is for multiplier phi^2. Apply it with phi=phi_R^2 (Lipschitz constant at most 2D/R) to get h=phi_R^4; its L1/L4 pairing estimate is C R^{-3/4} G ||psi||_4, giving C G M^{1/4} R^{-7/4} B_R^{3/4}. Check that the new compactly supported psi is a Schwartz test and the product test equals the original one.

Together these analytic estimates reproduce the functional form of manuscript (10.19), without A_R and with the same data norms used by the current Lean theorem. It is a conditional formalization plan: the missing L3 Riesz boundedness and the adapted test/interpolation lemmas still need proofs and compilation. The plan is not proof of the original manuscript word for word; any claim of semantic fidelity requires a separate comparison.

## Acceptance order

1. Isolate the arithmetic separation and finite-sum estimate; verify all new theorems use only permitted axioms.
2. Prove weighted summability and the mixed-jet two-derivative statement. Verify the repeated inverse result separately.
3. Locate or prove the L3 estimate for the actual second-order Riesz operator; formalize the cutoff split and the pressure estimate with no extra hypotheses and compare exactly with (10.19).
4. Assess downstream consumers and quantitative consequences, then integrate and rerun Comparator/Nanoda. Keep certified 0adfb38 recoverable.
5. Prepare a precise contribution and authorship/contribution record, including AI assistance and prior literature; no novelty, priority or prize claim without evidence.

## C. Candidate verification and floor-bin formalization (09 December 2026)

The first candidate [run 48316810145](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48316810145) failed strictly on two tactic lints (unnecessary sequence focus and unreachable tactic); its four declarations printed exactly the three permitted axioms, with no sorryAx. The strict clean run is still required. Commit [011a151](https://github.com/alvaro-alencar/NavierStokesAndEuler/commit/011a1519f250f7ce2dfc513a52c0347212908148) removes those redundant tactics without changing statements. [Run 48317287044](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48317287044) checks the repair.

The new isolated file [SeparatedReciprocalSum.lean](SeparatedReciprocalSum.lean), commit [e1f2461](https://github.com/alvaro-alencar/NavierStokesAndEuler/commit/e1f246164ddafc96ec6512d08e022fb3c401843a), replaces sorting by the injection b(i)=floor(f(i)-1) for positive unit-separated values. It contains four candidate declarations: summability of the shifted inverse-square series, the positive separated sum, the signed separated sum (split by sign), and its delta-scaled version. All are pending compilation; no axioms were added to the source. The constant is expressed via the convergent p-series, which suffices for the existence estimate without separately formalizing its numerical upper bound. Workflow commit 026a3ff extends the strict audit to these four declarations while preserving the certified library and challenge. Next: instantiate the scaled lemma at the actual symbols with delta=1/(12R), prove uniform weighted dyadic finite-subset bounds, and connect to the coefficient moment estimate. The two-derivative final theorem is not yet formally proved. The pressure flux investigation is unchanged.

### C.1. Arithmetic candidate: first elaboration

[Run 48317650420](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48317650420) preserved the certified integration and printed the three allowed axioms for all four new arithmetic declarations, with no sorryAx. The strict job failed because two redundant change tactics were treated as errors. Repair [932d9c0](https://github.com/alvaro-alencar/NavierStokesAndEuler/commit/932d9c088e998e31cbdd30a9048b22bbd87568b4) removes only those tactics. The strict rerun is required before declaring the new stage complete. The next application is the uniform finite-ball estimate for the actual symbols: use linearity and the reciprocal bound for differences, with delta=1/(12R). No new hypothesis is needed. The final two-derivative bound and pressure repair are not yet certified.

### C.2. Certified arithmetic and joint-jet candidate

The strict [run 48341358170](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48341358170) passed all fourteen declarations at commit bdc0052d0d7589d628b79657f666e8209d6953ae. The six new declarations include the finite weighted square estimate for the actual multiplier and the scalar coefficient seminorm estimate with two derivatives. The whitelist contains only propext, Classical.choice and Quot.sound. The earlier certified integration remains unchanged.

Commit 47dca639f3b53052644f998b532649976fb58c9b adds the isolated TwoDerivativeJets.lean candidate: a weighted-square budget preserved under frequency multiplication, a generalized Cauchy–Schwarz base case, and induction for full joint derivatives. Its final target inverse_finiteJets_two has the same directional inverse and source assumptions as inverse_finiteJets_three, replacing n+3 by n+2. The extended strict [run 48342772890](https://github.com/alvaro-alencar/NavierStokesAndEuler/actions/runs/48342772890) was in progress at this checkpoint; the preserved-library check had passed, but the seven new declarations had not yet been verified. No assertion of mixed-jet certification, independent verification, or novelty is made.

Integration gate: require the strict run to succeed without sorryAx or changes to the whitelist; compare the full theorem signatures, then move only the necessary dependencies into the library, retain the older compatibility statements, run the complete project and independent Comparator/Nanoda verification, and separately audit downstream derivative budgets and the literature.
