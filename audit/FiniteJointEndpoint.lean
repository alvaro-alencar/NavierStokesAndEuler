import audit.FiniteReconstructionBridge
import audit.EndpointJet

/-!
# Joint endpoint with genuinely finite differentiability

Use the actual translated integral and the already checked scalar C^(2p)
endpoint. Differentiation of the integral uses its fixed-interval germ, so
there is no differentiation of moving endpoints. Each direction evaluation
consumes precisely one order; periodicity, support and slice mean zero
are preserved. No physical-class or finite-regularity PDE claim follows.
-/

noncomputable section
namespace ProofAudit.FiniteJointEndpoint
open NavierStokes NavierStokes.TorusInverse NavierStokes.JetBounds
open ProofAudit.EndpointJet ProofAudit.EndpointFiniteCoefficient
open ProofAudit.EndpointFiniteMixed ProofAudit.FiniteReconstructionBridge
open Set Filter MeasureTheory
open scoped ContDiff Interval Topology BigOperators

theorem totalIntegral_contDiff_finite (n : ℕ) {a b M : ℝ} {v : Plane}
    {f : D → ℂ} (hf : ContDiff ℝ (n : ℕ∞) f)
    (hs : RadialAlias.RadiallySupported a b f) :
    ContDiff ℝ (n : ℕ∞) (TransportPrimitive.totalIntegral M v f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  have hg : ContDiff ℝ (n : ℕ∞)
      (fun p : D × ℝ => f (TransportPrimitive.shift M v p.1 p.2)) :=
    hf.comp ((TransportPrimitive.shift_contDiff M v).of_le (by simp))
  exact (parameterIntegral_contDiff_finite n hg
    (a - z.1 - 1) (b - z.1 + 1)).contDiffAt.congr_of_eventuallyEq
      (TransportPrimitive.totalIntegral_eventually_eq_interval hs z)

theorem parameterDerivative_shifted_one {f : D → ℂ} (hf : ContDiff ℝ 1 f)
    (M : ℝ) (v : Plane) (z : D) (u : ℝ) :
    TransportPrimitive.parameterDerivative
      (fun p : D × ℝ => f (TransportPrimitive.shift M v p.1 p.2)) (z, u) =
        fderiv ℝ f (TransportPrimitive.shift M v z u) := by
  have hg : ContDiff ℝ 1 (fun p : D × ℝ => f (TransportPrimitive.shift M v p.1 p.2)) :=
    hf.comp ((TransportPrimitive.shift_contDiff M v).of_le (by simp))
  apply (parameter_hasFDerivAt_one hg z u).unique
  simpa only [id_eq, TransportPrimitive.shift, ContinuousLinearMap.comp_id, Function.comp_def] using
    ((hf.differentiable (by simp)) (TransportPrimitive.shift M v z u)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).add_const (u, (M * u) • v))

theorem totalIntegral_hasFDerivAt_one {a b M : ℝ} {v : Plane}
    {f : D → ℂ} (hf : ContDiff ℝ 1 f) (hs : RadialAlias.RadiallySupported a b f)
    (z : D) :
    HasFDerivAt (TransportPrimitive.totalIntegral M v f)
      (TransportPrimitive.totalIntegral M v (fderiv ℝ f) z) z := by
  have hg : ContDiff ℝ 1 (fun p : D × ℝ => f (TransportPrimitive.shift M v p.1 p.2)) :=
    hf.comp ((TransportPrimitive.shift_contDiff M v).of_le (by simp))
  have h := parameterIntegral_hasFDerivAt_one hg (a - z.1 - 1) (b - z.1 + 1) z
  simp_rw [parameterDerivative_shifted_one hf] at h
  rw [← TransportPrimitive.totalIntegral_eq_interval (TransportPrimitive.radialSupport_fderiv hs) z
    (by linarith : z.1 + (a - z.1 - 1) < a)
    (by linarith : b ≤ z.1 + (b - z.1 + 1))] at h
  exact h.congr_of_eventuallyEq (TransportPrimitive.totalIntegral_eventually_eq_interval hs z)

theorem fixedDeriv_totalIntegral_one {a b M : ℝ} {v : Plane}
    {f : D → ℂ} (hf : ContDiff ℝ 1 f) (hs : RadialAlias.RadiallySupported a b f)
    (w z : D) :
    TransportPrimitive.fixedDeriv w (TransportPrimitive.totalIntegral M v f) z =
      TransportPrimitive.totalIntegral M v (TransportPrimitive.fixedDeriv w f) z := by
  rw [TransportPrimitive.fixedDeriv, (totalIntegral_hasFDerivAt_one hf hs z).fderiv]
  exact ContinuousLinearMap.integral_apply
    (TransportPrimitive.shifted_integrable (M := M) (v := v)
      (hf.fderiv_right (m := 0) (by simp)).continuous
      (TransportPrimitive.radialSupport_fderiv hs) z) w

theorem jetEval_succ_finite {f : D → ℂ} (j : ℕ)
    (hf : ContDiff ℝ ((j + 1 : ℕ) : ℕ∞) f) (w : Fin (j+1) → D) :
    jetEval (j+1) w f = TransportPrimitive.fixedDeriv (w 0) (jetEval j (Fin.tail w) f) := by
  funext z
  have hd : ContDiff ℝ 1 (iteratedFDeriv ℝ j f) :=
    hf.iteratedFDeriv_right (by exact_mod_cast (show 1 + j ≤ j + 1 by omega))
  exact ((hd.differentiable (by simp)) z).iteratedFDeriv_succ_apply_left'

theorem jetEval_contDiff_finite {f : D → ℂ} (j : ℕ) :
    ∀ (r : ℕ) (w : Fin j → D), ContDiff ℝ ((r + j : ℕ) : ℕ∞) f →
      ContDiff ℝ (r : ℕ∞) (jetEval j w f) := by
  induction j with
  | zero =>
    intro r w hf
    rw [jetEval_zero]
    simpa using hf
  | succ j ih =>
    intro r w hf
    have hj : ContDiff ℝ ((j + 1 : ℕ) : ℕ∞) f :=
      hf.of_le (by exact_mod_cast (show j + 1 ≤ r + (j + 1) by omega))
    have ht : ContDiff ℝ (((r + 1) + j : ℕ) : ℕ∞) f := by
      rw [show (r + 1) + j = r + (j + 1) by omega]
      exact hf
    have hprev := ih (r+1) (Fin.tail w) ht
    rw [jetEval_succ_finite j hj]
    exact (hprev.fderiv_right (by simp)).clm_apply contDiff_const

theorem jetEval_supported_finite {a b : ℝ} {f : D → ℂ}
    (hs : RadialAlias.RadiallySupported a b f) (j : ℕ) :
    ∀ (w : Fin j → D), ContDiff ℝ (j : ℕ∞) f →
      RadialAlias.RadiallySupported a b (jetEval j w f) := by
  induction j with
  | zero =>
    intro w _
    rw [jetEval_zero]
    exact hs
  | succ j ih =>
    intro w hf
    rw [jetEval_succ_finite j hf]
    exact TransportPrimitive.fixedDeriv_supported
      (ih (Fin.tail w) (hf.of_le (by exact_mod_cast Nat.le_succ j))) _

theorem fixedDeriv_zeroMean_one {f : D → ℂ} (hf : ContDiff ℝ 1 f)
    (hp : ParametricTorusInverse.Periodic f) (hm : ParametricTorusInverse.ZeroMean f)
    (w : D) : ParametricTorusInverse.ZeroMean (TransportPrimitive.fixedDeriv w f) := by
  intro U
  let g : D → ℂ := fun z => f ((U, z.2) + z.1 • w)
  have hg : ContDiff ℝ 1 g :=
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
    have h1 := parameter_slice_hasDerivAt_one hg 0 Y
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
  have hder := (coefficient_hasDerivAt_one hg 0 0).deriv
  have he : (fun t => ParametricTorusInverse.coefficient g t 0) = fun _ => (0 : ℂ) :=
    funext hgm
  rw [he, deriv_const] at hder
  change 0 = SmoothFourierData.coefficient
    (ParametricTorusInverse.slice (ParametricTorusInverse.parameterPartial g) 0) 0 at hder
  rw [hpartial] at hder
  exact hder.symm

theorem jetEval_periodic_zeroMean_finite {f : D → ℂ}
    (hp : ParametricTorusInverse.Periodic f) (hm : ParametricTorusInverse.ZeroMean f) (j : ℕ) :
    ∀ (w : Fin j → D), ContDiff ℝ (j : ℕ∞) f →
      ParametricTorusInverse.Periodic (jetEval j w f) ∧
        ParametricTorusInverse.ZeroMean (jetEval j w f) := by
  induction j with
  | zero =>
    intro w _
    rw [jetEval_zero]
    exact ⟨hp, hm⟩
  | succ j ih =>
    intro w hf
    obtain ⟨hp', hm'⟩ := ih (Fin.tail w) (hf.of_le (by exact_mod_cast Nat.le_succ j))
    have hreg : ContDiff ℝ ((1 + j : ℕ) : ℕ∞) f := by
      rw [Nat.add_comm 1 j]
      exact hf
    have ht : ContDiff ℝ 1 (jetEval j (Fin.tail w) f) :=
      jetEval_contDiff_finite j 1 (Fin.tail w) hreg
    rw [jetEval_succ_finite j hf]
    exact ⟨ParametricTorusInverse.fixedPartial_periodic hp' _,
      fixedDeriv_zeroMean_one ht hp' hm' _⟩

/-- The product of the direction norms is kept for the final tensor norm. -/
theorem jetEval_finiteJets_finite {f : D → ℂ} {A : Set D} {C : ℝ} (j : ℕ) :
    ∀ (r : ℕ) (w : Fin j → D), ContDiff ℝ ((r+j : ℕ) : ℕ∞) f →
      FiniteJetBound (r+j) f A C →
        FiniteJetBound r (jetEval j w f) A (C * ∏ i, ‖w i‖) := by
  induction j with
  | zero =>
    intro r w _ h
    rw [jetEval_zero]
    simpa using h
  | succ j ih =>
    intro r w hf h
    have hj : ContDiff ℝ ((j + 1 : ℕ) : ℕ∞) f :=
      hf.of_le (by exact_mod_cast (show j + 1 ≤ r + (j + 1) by omega))
    have ht : ContDiff ℝ (((r + 1) + j : ℕ) : ℕ∞) f := by
      rw [show (r + 1) + j = r + (j + 1) by omega]
      exact hf
    have hprev := ih (r+1) (Fin.tail w) ht (h.of_le (by omega))
    have hreg := jetEval_contDiff_finite j (r+1) (Fin.tail w) ht
    rw [jetEval_succ_finite j hj]
    intro i hi z hz
    have hnext : ContDiff ℝ (((i+1 : ℕ) : ℕ∞)) (jetEval j (Fin.tail w) f) :=
      hreg.of_le (by exact_mod_cast (show i+1 ≤ r+1 by omega))
    have hn := norm_jet_partial_finite (w 0) i
      (by simpa using hnext) z
    calc
      _ ≤ ‖w 0‖ * ‖iteratedFDeriv ℝ (i+1) (jetEval j (Fin.tail w) f) z‖ := hn
      _ ≤ ‖w 0‖ * (C * ∏ l, ‖Fin.tail w l‖) :=
        mul_le_mul_of_nonneg_left (hprev (i+1) (by omega) z hz) (norm_nonneg _)
      _ = _ := by rw [Fin.prod_univ_succ]; simp only [Fin.tail]; ring

theorem jetEval_totalIntegral_finite (d : Direction) (M : ℝ)
    {a b : ℝ} {f : D → ℂ} (hs : RadialAlias.RadiallySupported a b f) (j : ℕ) :
    ∀ (w : Fin j → D), ContDiff ℝ (j : ℕ∞) f →
      jetEval j w (TransportPrimitive.totalIntegral M (vector d) f) =
        TransportPrimitive.totalIntegral M (vector d) (jetEval j w f) := by
  induction j with
  | zero =>
    intro w _
    rw [jetEval_zero, jetEval_zero]
  | succ j ih =>
    intro w hf
    have hj : ContDiff ℝ (j : ℕ∞) f :=
      hf.of_le (by exact_mod_cast Nat.le_succ j)
    have hreg : ContDiff ℝ ((1+j : ℕ) : ℕ∞) f := by
      rw [Nat.add_comm 1 j]
      exact hf
    have ht : ContDiff ℝ 1 (jetEval j (Fin.tail w) f) :=
      jetEval_contDiff_finite j 1 (Fin.tail w) hreg
    rw [jetEval_succ_finite j (totalIntegral_contDiff_finite (j+1) hf hs),
      ih (Fin.tail w) hj, jetEval_succ_finite j hf]
    funext z
    exact fixedDeriv_totalIntegral_one ht (jetEval_supported_finite hs j (Fin.tail w) hj) _ z

/-- The actual operator maps the finite source class into C^m with the
optimal integer quantitative loss. Both differentiability and the jet
bound are conclusions. -/
theorem totalIntegral_endpoint_joint_finite (d : Direction) {a b : ℝ}
    (hab : a ≤ b) (m p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : D → ℂ),
      ContDiff ℝ ((m + 2*p : ℕ) : ℕ∞) f → ParametricTorusInverse.Periodic f →
      ParametricTorusInverse.ZeroMean f → RadialAlias.RadiallySupported a b f →
      ∀ C : ℝ, 0 ≤ C → FiniteJetBound (m + 2*p) f (Prod.fst ⁻¹' Icc a b) C →
      ∀ M : ℝ, M ≠ 0 →
      ContDiff ℝ (m : ℕ∞) (TransportPrimitive.totalIntegral M (vector d) f) ∧
        FiniteJetBound m (TransportPrimitive.totalIntegral M (vector d) f)
          Set.univ (K * C * |M|⁻¹ ^ p) := by
  obtain ⟨K, hK, hb⟩ := totalIntegral_endpoint_zero_finite d hab p
  refine ⟨K, hK, ?_⟩
  intro f hf hp hm hs C hC h M hM
  refine ⟨totalIntegral_contDiff_finite m (hf.of_le
    (by exact_mod_cast (show m ≤ m + 2*p by omega))) hs, ?_⟩
  intro j hj z _
  have hjreg : ContDiff ℝ (j : ℕ∞) f :=
    hf.of_le (by exact_mod_cast (show j ≤ m + 2*p by omega))
  have hfull : ContDiff ℝ ((2*p+j : ℕ) : ℕ∞) f :=
    hf.of_le (by exact_mod_cast (show 2*p+j ≤ m + 2*p by omega))
  apply ContinuousMultilinearMap.opNorm_le_bound (show 0 ≤ K * C * |M|⁻¹ ^ p by positivity)
  intro w
  have hjet := jetEval_finiteJets_finite j (2*p) w hfull (h.of_le (by omega))
  obtain ⟨hp', hm'⟩ := jetEval_periodic_zeroMean_finite hp hm j w hjreg
  have he := hb (jetEval j w f) (jetEval_contDiff_finite j (2*p) w hfull)
    hp' hm' (jetEval_supported_finite hs j w hjreg) (C * ∏ i, ‖w i‖)
    (by positivity) hjet M hM z
  change ‖jetEval j w (TransportPrimitive.totalIntegral M (vector d) f) z‖ ≤ _
  rw [jetEval_totalIntegral_finite d M hs j w hjreg]
  exact he.trans_eq (by ring)

end ProofAudit.FiniteJointEndpoint

#print axioms ProofAudit.FiniteJointEndpoint.totalIntegral_contDiff_finite
#print axioms ProofAudit.FiniteJointEndpoint.parameterDerivative_shifted_one
#print axioms ProofAudit.FiniteJointEndpoint.totalIntegral_hasFDerivAt_one
#print axioms ProofAudit.FiniteJointEndpoint.fixedDeriv_totalIntegral_one
#print axioms ProofAudit.FiniteJointEndpoint.jetEval_succ_finite
#print axioms ProofAudit.FiniteJointEndpoint.jetEval_contDiff_finite
#print axioms ProofAudit.FiniteJointEndpoint.jetEval_supported_finite
#print axioms ProofAudit.FiniteJointEndpoint.fixedDeriv_zeroMean_one
#print axioms ProofAudit.FiniteJointEndpoint.jetEval_periodic_zeroMean_finite
#print axioms ProofAudit.FiniteJointEndpoint.jetEval_finiteJets_finite
#print axioms ProofAudit.FiniteJointEndpoint.jetEval_totalIntegral_finite
#print axioms ProofAudit.FiniteJointEndpoint.totalIntegral_endpoint_joint_finite
