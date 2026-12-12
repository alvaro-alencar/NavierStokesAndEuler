import audit.FiniteRealFiberEndpoint
import audit.FiniteCentering
import audit.EndpointPhysical

/-! Continuous integrated-mass identity for the actual transport integral.
This candidate is independent of the pending finite-order centering audit.
No new derivative, mass or support assumption is introduced in the
zero-mass specialization. The full identity also records the exact
obstruction when the integrated mean is nonzero.
Staged during run 48891294858; compile and strictly audit after that
run finishes, without dispatching a duplicate build. -/

noncomputable section
namespace ProofAudit.FiniteMassIdentity
open NavierStokes NavierStokes.TorusInverse NavierStokes.UniformFourierAlias
open NavierStokes.JetBounds
open NavierStokes.GaugeAliasDecay (fiberShell)
open ProofAudit.FiniteRealFiberEndpoint ProofAudit.FiniteCentering
open ProofAudit.EndpointPhysical (translateAverage liftedAverage liftedAverage_eq_mean)
open ProofAudit.EndpointFiniteCoefficient (parameterIntegral_contDiff_finite)
open Set Filter Function MeasureTheory
open scoped ContDiff Interval Topology

section Average
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem translateAverage_continuous {f : E → ℝ} (hf : Continuous f) (v : E) :
    Continuous (translateAverage v f) := by
  have hg : ContDiff ℝ (0 : ℕ∞) (fun p : E × ℝ => f (p.1 + p.2 • v)) :=
    contDiff_zero.mpr (hf.comp (continuous_fst.add (continuous_snd.smul continuous_const)))
  exact (parameterIntegral_contDiff_finite 0 hg 0 1).continuous
end Average

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

theorem sourceMean_continuous {f : ℝ × (S × Plane) → ℝ}
    (hf : Continuous f) (hp : SourcePeriodic f) : Continuous (sourceMean f) := by
  have hprod : Continuous (toProduct f) :=
    hf.comp (LinearIsometryEquiv.prodAssoc ℝ ℝ S Plane).continuous
  have havg : Continuous (liftedAverage (toProduct f)) :=
    translateAverage_continuous (translateAverage_continuous hprod _) _
  have he : (fun q : ℝ × S => liftedAverage (toProduct f) (q, (0 : Plane))) =
      sourceMean f := by
    funext q
    exact liftedAverage_eq_mean (fun p => hp p.1 p.2) (q, (0 : Plane))
  rw [← he]
  exact havg.comp (continuous_id.prodMk continuous_const)

theorem totalIntegral_realCenterSource_sub_mass_continuous {a b M : ℝ} {v : Plane}
    {f : ℝ × (S × Plane) → ℝ} (hf : Continuous f) (hp : SourcePeriodic f)
    (hs : RadialAlias.RadiallySupported a b f) (z : ℝ × (S × Plane)) :
    TransportPrimitive.totalIntegral M ((0 : S), v) (realCenterSource f) z =
      TransportPrimitive.totalIntegral M ((0 : S), v) f z -
        (∫ U in a..b, sourceMean f (U, z.2.1)) := by
  have hmean := sourceMean_continuous hf hp
  have hcenter : Continuous (realCenterSource f) := by
    change Continuous (fun z : ℝ × (S × Plane) => f z - sourceMean f (z.1, z.2.1))
    exact hf.sub (hmean.comp (continuous_fst.prodMk continuous_snd.fst))
  rw [TransportPrimitive.totalIntegral_eq_radialInterval hcenter (realCenterSource_supported hs),
    TransportPrimitive.totalIntegral_eq_radialInterval hf hs]
  have hshift (U : ℝ) : z.2 + (M * (U - z.1)) • ((0 : S), v) =
      (z.2.1, z.2.2 + (M * (U - z.1)) • v) := by
    apply Prod.ext <;> simp
  simp_rw [hshift, realCenterSource_apply]
  have hc : Continuous (fun U => f (U, (z.2.1, z.2.2 + (M * (U - z.1)) • v))) :=
    hf.comp (continuous_id.prodMk (continuous_const.prodMk
      (continuous_const.add ((continuous_const.mul (continuous_id.sub continuous_const)).smul
        continuous_const))))
  have hmc : Continuous (fun U => sourceMean f (U, z.2.1)) :=
    hmean.comp (continuous_id.prodMk continuous_const)
  rw [intervalIntegral.integral_sub
    (f := fun U => f (U, (z.2.1, z.2.2 + (M * (U - z.1)) • v)))
    (g := fun U => sourceMean f (U, z.2.1)) (hc.intervalIntegrable _ _) (hmc.intervalIntegrable _ _)]

theorem totalIntegral_realCenterSource_continuous {a b M : ℝ} {v : Plane}
    {f : ℝ × (S × Plane) → ℝ} (hf : Continuous f) (hp : SourcePeriodic f)
    (hs : RadialAlias.RadiallySupported a b f)
    (hm : ∀ s, (∫ U in a..b, sourceMean f (U, s)) = 0) (z : ℝ × (S × Plane)) :
    TransportPrimitive.totalIntegral M ((0 : S), v) (realCenterSource f) z =
      TransportPrimitive.totalIntegral M ((0 : S), v) f z := by
  rw [totalIntegral_realCenterSource_sub_mass_continuous hf hp hs, hm z.2.1, sub_zero]


/-- The finite endpoint with vanishing integrated radial mean, rather than
    pointwise zero torus mean. Centering costs at most a factor two and
    does not consume any derivative orders. -/
theorem real_totalIntegral_endpoint_fiber_of_mass_zero_finite (d : Direction) {a b : ℝ}
    (hab : a ≤ b) (m p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : ℝ × (S × Plane) → ℝ),
      ContDiff ℝ ((m + 2*p : ℕ) : ℕ∞) f → SourcePeriodic f →
      (∀ s, (∫ U in a..b, sourceMean f (U, s)) = 0) →
      RadialAlias.RadiallySupported a b f →
      ∀ C : ℝ, 0 ≤ C → ∀ s : S,
      FiniteJetBound (m + 2*p) f (fiberShell a b s) C →
      ∀ M : ℝ, M ≠ 0 → ∀ j ≤ m, ∀ z : ℝ × (S × Plane), z.2.1 = s →
        ‖iteratedFDeriv ℝ j (TransportPrimitive.totalIntegral M ((0 : S), vector d) f) z‖ ≤
          K * C * (|M|⁻¹) ^ p := by
  obtain ⟨A, hA, ha⟩ := real_totalIntegral_endpoint_fiber_finite (S := S) d hab m p
  refine ⟨A * 2, mul_nonneg hA (by norm_num), ?_⟩
  intro f hf hp hm hs C hC s hsource M hM j hj z hz
  have he : TransportPrimitive.totalIntegral M ((0 : S), vector d) f =
      TransportPrimitive.totalIntegral M ((0 : S), vector d) (realCenterSource f) :=
    funext fun x => (totalIntegral_realCenterSource_continuous hf.continuous hp hs hm x).symm
  have hprod : Continuous (toProduct f) :=
    hf.continuous.comp (LinearIsometryEquiv.prodAssoc ℝ ℝ S Plane).continuous
  have hzero : ∀ q, sourceMean (realCenterSource f) q = 0 :=
    realCentered_zeroMean_continuous hprod
  rw [he]
  have hh := ha (realCenterSource f) (realCenterSource_contDiff_finite (m + 2*p) hf hp)
    (realCenterSource_periodic hp) hzero (realCenterSource_supported hs)
    (2 * C) (mul_nonneg (by norm_num) hC) s
    (realCenterSource_finiteJets_fiber_zero_finite a b (m + 2*p) hf hp C s hsource)
    M hM j hj z hz
  simpa only [mul_assoc] using hh

end ProofAudit.FiniteMassIdentity

#print axioms ProofAudit.FiniteMassIdentity.translateAverage_continuous
#print axioms ProofAudit.FiniteMassIdentity.sourceMean_continuous
#print axioms ProofAudit.FiniteMassIdentity.totalIntegral_realCenterSource_sub_mass_continuous
#print axioms ProofAudit.FiniteMassIdentity.totalIntegral_realCenterSource_continuous

#print axioms ProofAudit.FiniteMassIdentity.real_totalIntegral_endpoint_fiber_of_mass_zero_finite
