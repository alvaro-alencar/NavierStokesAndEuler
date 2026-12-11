import audit.EndpointSharpness
import NavierStokes.UniformFourierAlias

/-! Real sharpness from complex sharpness. A hypothetical uniform real
estimate applies to both real-linear coordinate projections of every
complex source. Each projection is contractive on every input jet.
The two output jet bounds then imply the forbidden complex estimate
with at most twice the constant. -/

noncomputable section
namespace ProofAudit.EndpointRealSharpness
open NavierStokes NavierStokes.TorusInverse NavierStokes.JetBounds
open ProofAudit.EndpointSharpness
open Set MeasureTheory
open scoped ContDiff BigOperators Interval

abbrev D := ℝ × Plane

theorem projection_jet_le (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    {f : D → ℂ} (hf : ContDiff ℝ ∞ f) (j : ℕ) (z : D) :
    ‖iteratedFDeriv ℝ j (fun x => L (f x)) z‖ ≤ ‖iteratedFDeriv ℝ j f z‖ :=
  (UniformFourierAlias.norm_iteratedFDeriv_map L hf j z).trans
    ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans_eq (one_mul _))

theorem projection_supported (L : ℂ →L[ℝ] ℝ) {a b : ℝ} {f : D → ℂ}
    (hs : RadialAlias.RadiallySupported a b f) :
    RadialAlias.RadiallySupported a b (fun z => L (f z)) := by
  intro z hz
  apply hs
  intro h
  exact hz (by simp [h])

theorem projection_zeroMean (L : ℂ →L[ℝ] ℝ) {f : D → ℂ}
    (hf : ContDiff ℝ ∞ f) (hm : ParametricTorusInverse.ZeroMean f) :
    ∀ U, FourierAlias.sliceMean (fun z => L (f z)) U = 0 := by
  intro U
  have hc : Continuous (fun Y : Plane => f (U,Y)) :=
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  have hmean : FourierAlias.torusMean (fun Y : Plane => f (U,Y)) = 0 := by
    simpa only [ParametricTorusInverse.mean_eq_integral, FourierAlias.torusMean] using hm U
  change FourierAlias.torusMean (fun Y => L (f (U,Y))) = 0
  rw [UniformFourierAlias.torusMean_map L hc, hmean, map_zero]

theorem totalIntegral_projection (L : ℂ →L[ℝ] ℝ) (M : ℝ) (v : Plane)
    {a b : ℝ} {f : D → ℂ} (hf : ContDiff ℝ ∞ f)
    (hs : RadialAlias.RadiallySupported a b f) :
    TransportPrimitive.totalIntegral M v (fun z => L (f z)) =
      fun z => L (TransportPrimitive.totalIntegral M v f z) := by
  funext z
  exact L.integral_comp_comm (TransportPrimitive.shifted_integrable hf.continuous hs z)

theorem complex_jet_le_projections {f : D → ℂ} (hf : ContDiff ℝ ∞ f)
    (j : ℕ) (z : D) :
    ‖iteratedFDeriv ℝ j f z‖ ≤
      ‖iteratedFDeriv ℝ j (fun x => Complex.reCLM (f x)) z‖ +
      ‖iteratedFDeriv ℝ j (fun x => Complex.imCLM (f x)) z‖ := by
  have hj : (j : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hr := Complex.reCLM.iteratedFDeriv_comp_left hf.contDiffAt hj (x := z)
  have hi := Complex.imCLM.iteratedFDeriv_comp_left hf.contDiffAt hj (x := z)
  change iteratedFDeriv ℝ j (fun x => Complex.reCLM (f x)) z = _ at hr
  change iteratedFDeriv ℝ j (fun x => Complex.imCLM (f x)) z = _ at hi
  apply ContinuousMultilinearMap.opNorm_le_bound (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro w
  have hre : ‖(iteratedFDeriv ℝ j f z w).re‖ ≤
      ‖iteratedFDeriv ℝ j (fun x => Complex.reCLM (f x)) z‖ * ∏ i, ‖w i‖ := by
    have h := (iteratedFDeriv ℝ j (fun x => Complex.reCLM (f x)) z).le_opNorm w
    rw [hr] at h ⊢
    exact h
  have him : ‖(iteratedFDeriv ℝ j f z w).im‖ ≤
      ‖iteratedFDeriv ℝ j (fun x => Complex.imCLM (f x)) z‖ * ∏ i, ‖w i‖ := by
    have h := (iteratedFDeriv ℝ j (fun x => Complex.imCLM (f x)) z).le_opNorm w
    rw [hi] at h ⊢
    exact h
  calc
    _ ≤ |(iteratedFDeriv ℝ j f z w).re| + |(iteratedFDeriv ℝ j f z w).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ ≤ _ := by
      rw [add_mul]
      simpa only [Real.norm_eq_abs] using add_le_add hre him

/-- No uniform real estimate with a smaller integer input budget exists
on the same nonempty strip. No restriction to a physical subclass is
asserted. -/
theorem no_smaller_budget_real (d : Direction) {a b : ℝ}
    (hab : a < b) (m p : ℕ) (hp : 0 < p) :
    ¬ ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : D → ℝ),
      ContDiff ℝ ∞ f → (∀ U, FourierAlias.TorusPeriodic (fun Y => f (U,Y))) →
      (∀ U, FourierAlias.sliceMean f U = 0) → RadialAlias.RadiallySupported a b f →
      ∀ C : ℝ, 0 ≤ C → FiniteJetBound (m + 2*p - 1) f (Prod.fst ⁻¹' Icc a b) C →
      ∀ M : ℝ, M ≠ 0 →
      FiniteJetBound m (TransportPrimitive.totalIntegral M (vector d) f)
        Set.univ (K * C * |M|⁻¹ ^ p) := by
  rintro ⟨K, hK, hest⟩
  apply no_smaller_budget_complex d hab m p hp
  refine ⟨2*K, by positivity, ?_⟩
  intro f hf hper hm hs C hC hjet M hM
  have hcomponent (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) :
      FiniteJetBound m (fun z => L (TransportPrimitive.totalIntegral M (vector d) f z))
        Set.univ (K * C * |M|⁻¹ ^ p) := by
    rw [← totalIntegral_projection L M (vector d) hf hs]
    apply hest (fun z => L (f z)) (L.contDiff.comp hf)
      (fun U Y k => congrArg L (hper U Y k))
      (projection_zeroMean L hf hm) (projection_supported L hs) C hC _ M hM
    intro j hj z hz
    exact (projection_jet_le L hL hf j z).trans (hjet j hj z hz)
  have hRn : ‖Complex.reCLM‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    simpa only [Complex.reCLM_apply, Real.norm_eq_abs, one_mul] using Complex.abs_re_le_norm z
  have hIn : ‖Complex.imCLM‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    simpa only [Complex.imCLM_apply, Real.norm_eq_abs, one_mul] using Complex.abs_im_le_norm z
  have hR := hcomponent Complex.reCLM hRn
  have hI := hcomponent Complex.imCLM hIn
  intro j hj z hz
  exact (complex_jet_le_projections (TransportPrimitive.totalIntegral_contDiff hf hs) j z).trans
    ((add_le_add (hR j hj z hz) (hI j hj z hz)).trans_eq (by ring))

end ProofAudit.EndpointRealSharpness

#print axioms ProofAudit.EndpointRealSharpness.projection_jet_le
#print axioms ProofAudit.EndpointRealSharpness.projection_supported
#print axioms ProofAudit.EndpointRealSharpness.projection_zeroMean
#print axioms ProofAudit.EndpointRealSharpness.totalIntegral_projection
#print axioms ProofAudit.EndpointRealSharpness.complex_jet_le_projections
#print axioms ProofAudit.EndpointRealSharpness.no_smaller_budget_real
