import audit.FiniteFiberEndpoint

/-! Real-valued finite endpoint on the actual ambient slow fiber.
Complexification is isometric on every existing derivative tensor.
No smoothness assumption or extra derivative is introduced. -/

noncomputable section
namespace ProofAudit.FiniteRealFiberEndpoint
open NavierStokes NavierStokes.TorusInverse NavierStokes.JetBounds
open NavierStokes.UniformFourierAlias
open NavierStokes.GaugeAliasDecay (fiberShell)
open ProofAudit.EndpointFiber ProofAudit.FiniteFiberEndpoint
open ProofAudit.EndpointFiniteCoefficient
open Set Filter MeasureTheory
open scoped ContDiff Interval Topology BigOperators

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

theorem real_totalIntegral_contDiff_finite (n : ℕ) {a b M : ℝ} {v : S × Plane}
    {f : FiberPoint S → ℝ} (hf : ContDiff ℝ (n : ℕ∞) f)
    (hs : RadialAlias.RadiallySupported a b f) :
    ContDiff ℝ (n : ℕ∞) (TransportPrimitive.totalIntegral M v f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  have hg : ContDiff ℝ (n : ℕ∞)
      (fun p : FiberPoint S × ℝ => f (TransportPrimitive.shift M v p.1 p.2)) :=
    hf.comp ((TransportPrimitive.shift_contDiff M v).of_le (by simp))
  exact (parameterIntegral_contDiff_finite n hg
    (a - z.1 - 1) (b - z.1 + 1)).contDiffAt.congr_of_eventuallyEq
      (TransportPrimitive.totalIntegral_eventually_eq_interval hs z)

theorem norm_iteratedFDeriv_complexify_finite (j : ℕ)
    {f : FiberPoint S → ℝ} (hf : ContDiff ℝ (j : ℕ∞) f)
    (z : FiberPoint S) :
    ‖iteratedFDeriv ℝ j (complexify f) z‖ = ‖iteratedFDeriv ℝ j f z‖ :=
  Complex.ofRealLI.norm_iteratedFDeriv_comp_left hf.contDiffAt (by simp)

theorem norm_iteratedFDeriv_totalIntegral_complexify_finite (j : ℕ)
    {a b M : ℝ} {v : S × Plane}
    {f : FiberPoint S → ℝ} (hf : ContDiff ℝ (j : ℕ∞) f)
    (hs : RadialAlias.RadiallySupported a b f) (z : FiberPoint S) :
    ‖iteratedFDeriv ℝ j (TransportPrimitive.totalIntegral M v (complexify f)) z‖ =
      ‖iteratedFDeriv ℝ j (TransportPrimitive.totalIntegral M v f) z‖ := by
  rw [totalIntegral_complexify]
  exact norm_iteratedFDeriv_complexify_finite j (real_totalIntegral_contDiff_finite j hf hs) z

theorem real_totalIntegral_endpoint_fiber_finite (d : Direction) {a b : ℝ}
    (hab : a ≤ b) (m p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : FiberPoint S → ℝ), ContDiff ℝ ((m + 2*p : ℕ) : ℕ∞) f →
      SourcePeriodic f → (∀ q, sourceMean f q = 0) →
      RadialAlias.RadiallySupported a b f →
      ∀ C : ℝ, 0 ≤ C → ∀ s : S,
      FiniteJetBound (m + 2*p) f (fiberShell a b s) C →
      ∀ M : ℝ, M ≠ 0 → ∀ j ≤ m, ∀ z : FiberPoint S, z.2.1 = s →
      ‖iteratedFDeriv ℝ j (TransportPrimitive.totalIntegral M ((0 : S), vector d) f) z‖ ≤
        K * C * |M|⁻¹ ^ p := by
  obtain ⟨K,hK,hb⟩ := totalIntegral_endpoint_fiber_finite (S := S) d hab m p
  refine ⟨K,hK,?_⟩
  intro f hf hp hm hs C hC s h M hM j hj z hz
  have hjreg : ContDiff ℝ (j : ℕ∞) f :=
    hf.of_le (by exact_mod_cast (show j ≤ m + 2*p by omega))
  rw [← norm_iteratedFDeriv_totalIntegral_complexify_finite j hjreg hs]
  apply hb (complexify f) (Complex.ofRealCLM.contDiff.comp hf)
    (fun U s Y k => congrArg Complex.ofReal (hp U s Y k))
    (fun q => by rw [sourceMean_complexify,hm q,Complex.ofReal_zero])
    (complexify_supported hs) C hC s _ M hM j hj z hz
  intro i hi x hx
  have hireg : ContDiff ℝ (i : ℕ∞) f := hf.of_le (by exact_mod_cast hi)
  rw [norm_iteratedFDeriv_complexify_finite i hireg]
  exact h i hi x hx

end ProofAudit.FiniteRealFiberEndpoint

#print axioms ProofAudit.FiniteRealFiberEndpoint.real_totalIntegral_contDiff_finite
#print axioms ProofAudit.FiniteRealFiberEndpoint.norm_iteratedFDeriv_complexify_finite
#print axioms ProofAudit.FiniteRealFiberEndpoint.norm_iteratedFDeriv_totalIntegral_complexify_finite
#print axioms ProofAudit.FiniteRealFiberEndpoint.real_totalIntegral_endpoint_fiber_finite
