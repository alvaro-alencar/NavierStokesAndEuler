import audit.EndpointScalar
import audit.EndpointReconstruction
import NavierStokes.FourierAlias

/-!
# Scalar endpoint and all joint jets in the radial-torus variables

The quantitative norm uses exactly 2p input derivatives at order zero.
The all-jet transfer uses actual directional derivatives, not an assumed
commutation of formal symbols. The source has zero torus mean at each
radial coordinate. Integrated-mean, additional slow fibers, and physical
alias transfer are separate obligations.
-/

noncomputable section
namespace ProofAudit.EndpointJet
open NavierStokes NavierStokes.TorusInverse NavierStokes.JetBounds
open ProofAudit.EndpointScalar ProofAudit.EndpointReconstruction
open Set MeasureTheory
open scoped ContDiff Interval BigOperators

abbrev D := ℝ × Plane

/-- The actual scalar translated integral estimate, including p=0. -/
theorem totalIntegral_endpoint_zero (d : Direction) {a b : ℝ}
    (hab : a ≤ b) (p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : ParametricTorusInverse.Source),
      ContDiff ℝ ∞ f → ParametricTorusInverse.Periodic f →
      ParametricTorusInverse.ZeroMean f → RadialAlias.RadiallySupported a b f →
      ∀ C : ℝ, 0 ≤ C → FiniteJetBound (2 * p) f (Prod.fst ⁻¹' Icc a b) C →
      ∀ M : ℝ, M ≠ 0 → ∀ z : D,
      ‖TransportPrimitive.totalIntegral M (vector d) f z‖ ≤ K * C * |M|⁻¹ ^ p := by
  cases p with
  | zero =>
    refine ⟨b-a, sub_nonneg.mpr hab, ?_⟩
    intro f hf _ _ hs C _ h M _ z
    have hh := TransportPrimitive.totalIntegral_norm_le (M := M) (v := vector d)
      hab hf.continuous hs (fun t ht Y => h.norm_le (x := (t, Y)) ht) z
    simpa only [pow_zero, mul_one, mul_comm (b-a) C] using hh
  | succ p =>
    let r : ℕ := 2 * p + 1
    have hr : 1 ≤ r := by dsimp [r]; omega
    have hre : r + 1 = 2 * (p + 1) := by dsimp [r]; omega
    let L : ℝ := lowConstant r + 16 * (1 + ‖omega⁻¹‖)
    have hL : 0 ≤ L := add_nonneg (lowConstant_nonneg r) (by positivity)
    let K : ℝ := L * (2 * (3 : ℝ) ^ (2 * (p + 1))) * (b-a)
    have hK : 0 ≤ K := by dsimp [K]; positivity
    refine ⟨K, hK, ?_⟩
    intro f hf hp hm hs C hC h M hM z
    let H := Real.sqrt |M|
    have hH : 0 < H := Real.sqrt_pos.2 (abs_pos.mpr hM)
    have hscale : |M| = H ^ 2 := (Real.sq_sqrt (abs_nonneg M)).symm
    let B : ℝ := 2 * (3 : ℝ) ^ (2 * (p + 1)) * C
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hmom : MomentBudget (r+1) f a b B := by
      rw [hre]
      exact momentBudget_of_finiteJets hf hp _ hC h
    have hpow : (H ^ (r + 1))⁻¹ = |M|⁻¹ ^ (p + 1) := by
      rw [hre, pow_mul, ← hscale, inv_pow]
    apply totalIntegral_norm_le_of_finite_osc_sums d M hab
      (show 0 ≤ K * C * |M|⁻¹ ^ (p + 1) by positivity) hf hp hs hm _ z
    intro s hz
    have hh := finite_oscCoeff_endpoint d M H hab hH hM hscale hB hf hs r hr hmom s hz
    change ∑ k ∈ s, ‖oscCoeff d M a b f k‖ ≤ K * C * |M|⁻¹ ^ (p + 1)
    rw [hpow] at hh
    exact hh.trans_eq (by dsimp [K, B, L]; ring)

/-- Evaluating the full derivative tensor in an arbitrary tuple of directions. -/
noncomputable def jetEval (j : ℕ) (w : Fin j → D)
    (f : D → ℂ) (z : D) : ℂ := iteratedFDeriv ℝ j f z w

theorem jetEval_zero (w : Fin 0 → D) (f : D → ℂ) : jetEval 0 w f = f := by
  funext z
  simp [jetEval]

theorem jetEval_succ {f : D → ℂ} (hf : ContDiff ℝ ∞ f)
    (j : ℕ) (w : Fin (j+1) → D) :
    jetEval (j+1) w f = TransportPrimitive.fixedDeriv (w 0) (jetEval j (Fin.tail w) f) := by
  funext z
  have hd : ContDiff ℝ ∞ (iteratedFDeriv ℝ j f) :=
    TransportPrimitive.iteratedFDeriv_contDiff hf j
  exact ((hd.differentiable (by simp)) z).iteratedFDeriv_succ_apply_left'

theorem jetEval_smooth {f : D → ℂ} (hf : ContDiff ℝ ∞ f)
    (j : ℕ) (w : Fin j → D) : ContDiff ℝ ∞ (jetEval j w f) := by
  induction j with
  | zero => rw [jetEval_zero]; exact hf
  | succ j ih =>
    rw [jetEval_succ hf]
    exact TransportPrimitive.fixedDeriv_contDiff (ih (Fin.tail w)) _

theorem jetEval_supported {a b : ℝ} {f : D → ℂ}
    (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f)
    (j : ℕ) (w : Fin j → D) :
    RadialAlias.RadiallySupported a b (jetEval j w f) := by
  induction j with
  | zero => rw [jetEval_zero]; exact hs
  | succ j ih =>
    rw [jetEval_succ hf]
    exact TransportPrimitive.fixedDeriv_supported (ih (Fin.tail w)) _

theorem jetEval_periodic {f : D → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : ParametricTorusInverse.Periodic f)
    (j : ℕ) (w : Fin j → D) : ParametricTorusInverse.Periodic (jetEval j w f) := by
  induction j with
  | zero => rw [jetEval_zero]; exact hp
  | succ j ih =>
    rw [jetEval_succ hf]
    exact ParametricTorusInverse.fixedPartial_periodic (ih (Fin.tail w)) _

/-- The mean of a translated slice equals the mean of the original slice.
Differentiate this identity along the full direction w, including its
radial component, to retain zero mean under every fixed derivative. -/
theorem fixedDeriv_zeroMean {f : D → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : ParametricTorusInverse.Periodic f) (hm : ParametricTorusInverse.ZeroMean f)
    (w : D) : ParametricTorusInverse.ZeroMean (TransportPrimitive.fixedDeriv w f) := by
  intro U
  let g : D → ℂ := fun z => f ((U, z.2) + z.1 • w)
  have hg : ContDiff ℝ ∞ g :=
    hf.comp ((contDiff_const.prodMk contDiff_snd).add (contDiff_fst.smul contDiff_const))
  have hgm : ∀ t : ℝ, ParametricTorusInverse.coefficient g t 0 = 0 := by
    intro t
    change SmoothFourierData.coefficient (fun Y => f ((U,Y) + t • w)) 0 = 0
    rw [SmoothFourierData.coefficient_zero_eq_integral]
    change FourierAlias.torusMean
      (fun Y => ParametricTorusInverse.slice f (U + t * w.1) (Y + t • w.2)) = 0
    rw [FourierAlias.torusMean_translate (hp (U + t * w.1)) (t • w.2)]
    have hh := hm (U + t * w.1)
    rw [ParametricTorusInverse.mean_eq_integral] at hh
    exact hh
  have hpartial : ParametricTorusInverse.slice (ParametricTorusInverse.parameterPartial g) 0 =
      ParametricTorusInverse.slice (TransportPrimitive.fixedDeriv w f) U := by
    funext Y
    have h1 := ParametricTorusInverse.parameter_slice_hasDerivAt hg 0 Y
    have h2 : HasDerivAt (fun t : ℝ => g (t,Y)) (fderiv ℝ f (U,Y) w) 0 := by
      have h := ((hf.differentiable (by simp)) (U,Y)).hasFDerivAt
      have hpath : HasDerivAt (fun t : ℝ => (U,Y) + t • w) w 0 := by
        simpa only [id_eq, one_smul] using
          (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (U,Y))
      have hpoint : HasFDerivAt f (fderiv ℝ f (U,Y)) ((U,Y) + (0 : ℝ) • w) := by
        simpa only [zero_smul, add_zero] using h
      change HasDerivAt (fun t : ℝ => f ((U,Y) + t • w)) (fderiv ℝ f (U,Y) w) 0
      exact hpoint.comp_hasDerivAt (0 : ℝ) hpath
    exact h1.unique h2
  have hder := (ParametricTorusInverse.coefficient_hasDerivAt hg 0 0).deriv
  have he : (fun t => ParametricTorusInverse.coefficient g t 0) = fun _ => (0 : ℂ) :=
    funext hgm
  rw [he, deriv_const] at hder
  change 0 = SmoothFourierData.coefficient
    (ParametricTorusInverse.slice (ParametricTorusInverse.parameterPartial g) 0) 0 at hder
  rw [hpartial] at hder
  exact hder.symm

theorem jetEval_zeroMean {f : D → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : ParametricTorusInverse.Periodic f) (hm : ParametricTorusInverse.ZeroMean f)
    (j : ℕ) (w : Fin j → D) : ParametricTorusInverse.ZeroMean (jetEval j w f) := by
  induction j with
  | zero => rw [jetEval_zero]; exact hm
  | succ j ih =>
    rw [jetEval_succ hf]
    exact fixedDeriv_zeroMean (jetEval_smooth hf j (Fin.tail w))
      (jetEval_periodic hf hp j (Fin.tail w)) (ih (Fin.tail w)) _

/-- Every fixed tensor evaluation consumes exactly j source orders.
The product of direction norms is retained for the operator-norm proof. -/
theorem jetEval_finiteJets {f : D → ℂ} (hf : ContDiff ℝ ∞ f)
    (j r : ℕ) (w : Fin j → D) {A : Set D} {C : ℝ}
    (h : FiniteJetBound (r+j) f A C) :
    FiniteJetBound r (jetEval j w f) A (C * ∏ i, ‖w i‖) := by
  induction j generalizing r with
  | zero =>
    rw [jetEval_zero]
    simpa using h
  | succ j ih =>
    have hprev := ih (r+1) (Fin.tail w) (h.of_le (by omega))
    rw [jetEval_succ hf]
    intro i hi z hz
    have hn := SmoothFamilyTorusInverse.norm_jet_partial
      (jetEval_smooth hf j (Fin.tail w)) (w 0) i z
    calc
      _ ≤ ‖w 0‖ * ‖iteratedFDeriv ℝ (i+1) (jetEval j (Fin.tail w) f) z‖ := hn
      _ ≤ ‖w 0‖ * (C * ∏ l, ‖Fin.tail w l‖) :=
        mul_le_mul_of_nonneg_left (hprev (i+1) (by omega) z hz) (norm_nonneg _)
      _ = _ := by rw [Fin.prod_univ_succ]; simp only [Fin.tail]; ring

theorem jetEval_totalIntegral (d : Direction) (M : ℝ)
    {a b : ℝ} {f : D → ℂ} (hf : ContDiff ℝ ∞ f)
    (hs : RadialAlias.RadiallySupported a b f) (j : ℕ) (w : Fin j → D) :
    jetEval j w (TransportPrimitive.totalIntegral M (vector d) f) =
      TransportPrimitive.totalIntegral M (vector d) (jetEval j w f) := by
  induction j with
  | zero => rw [jetEval_zero, jetEval_zero]
  | succ j ih =>
    rw [jetEval_succ (TransportPrimitive.totalIntegral_contDiff hf hs), ih (Fin.tail w),
      jetEval_succ hf]
    funext z
    exact TransportPrimitive.fixedDeriv_totalIntegral
      (jetEval_smooth hf j (Fin.tail w)) (jetEval_supported hf hs j (Fin.tail w)) _ z

/-- Full joint Fréchet-jet endpoint in the radial and torus variables.
No finite derivative loss beyond 2p is introduced by taking output jets. -/
theorem totalIntegral_endpoint_finiteJets (d : Direction) {a b : ℝ}
    (hab : a ≤ b) (m p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : D → ℂ),
      ContDiff ℝ ∞ f → ParametricTorusInverse.Periodic f →
      ParametricTorusInverse.ZeroMean f → RadialAlias.RadiallySupported a b f →
      ∀ C : ℝ, 0 ≤ C → FiniteJetBound (m + 2*p) f (Prod.fst ⁻¹' Icc a b) C →
      ∀ M : ℝ, M ≠ 0 →
      FiniteJetBound m (TransportPrimitive.totalIntegral M (vector d) f)
        Set.univ (K * C * |M|⁻¹ ^ p) := by
  obtain ⟨K, hK, hb⟩ := totalIntegral_endpoint_zero d hab p
  refine ⟨K, hK, ?_⟩
  intro f hf hp hm hs C hC h M hM j hj z _
  apply ContinuousMultilinearMap.opNorm_le_bound (show 0 ≤ K * C * |M|⁻¹ ^ p by positivity)
  intro w
  have hjet := jetEval_finiteJets hf j (2*p) w (h.of_le (by omega))
  have he := hb (jetEval j w f) (jetEval_smooth hf j w)
    (jetEval_periodic hf hp j w) (jetEval_zeroMean hf hp hm j w)
    (jetEval_supported hf hs j w) (C * ∏ i, ‖w i‖) (by positivity) hjet M hM z
  change ‖jetEval j w (TransportPrimitive.totalIntegral M (vector d) f) z‖ ≤ _
  rw [jetEval_totalIntegral d M hf hs j w]
  exact he.trans_eq (by ring)

end ProofAudit.EndpointJet

#print axioms ProofAudit.EndpointJet.totalIntegral_endpoint_zero
#print axioms ProofAudit.EndpointJet.jetEval_zero
#print axioms ProofAudit.EndpointJet.jetEval_succ
#print axioms ProofAudit.EndpointJet.jetEval_smooth
#print axioms ProofAudit.EndpointJet.jetEval_supported
#print axioms ProofAudit.EndpointJet.jetEval_periodic
#print axioms ProofAudit.EndpointJet.fixedDeriv_zeroMean
#print axioms ProofAudit.EndpointJet.jetEval_zeroMean
#print axioms ProofAudit.EndpointJet.jetEval_finiteJets
#print axioms ProofAudit.EndpointJet.jetEval_totalIntegral
#print axioms ProofAudit.EndpointJet.totalIntegral_endpoint_finiteJets
