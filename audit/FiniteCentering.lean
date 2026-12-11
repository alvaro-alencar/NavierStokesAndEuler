import audit.FiniteRealFiberEndpoint
import audit.EndpointPhysical

/-! Finite-order centering via the existing normalized translation average.
The derivative order is preserved; bounds on the selected slow fiber suffice. -/
noncomputable section
namespace ProofAudit.FiniteCentering
open NavierStokes NavierStokes.TorusInverse NavierStokes.JetBounds
open NavierStokes.UniformFourierAlias
open NavierStokes.GaugeAliasDecay (fiberShell)
open ProofAudit.EndpointPhysical (translateAverage liftedAverage liftedAverage_eq_mean)
open ProofAudit.EndpointFiniteCoefficient
open Set Filter Function MeasureTheory
open scoped ContDiff Interval Topology BigOperators

section Average
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem translateIntegrand_finite {f : E → F} (n : ℕ)
    (hf : ContDiff ℝ (n : ℕ∞) f) (v : E) :
    ContDiff ℝ (n : ℕ∞) (fun p : E × ℝ => f (p.1 + p.2 • v)) :=
  hf.comp (contDiff_fst.add (contDiff_snd.smul contDiff_const))

theorem parameterDerivative_translate_one {f : E → F} (hf : ContDiff ℝ 1 f)
    (v : E) (z : E) (u : ℝ) :
    TransportPrimitive.parameterDerivative (fun p : E × ℝ => f (p.1 + p.2 • v)) (z, u) =
      fderiv ℝ f (z + u • v) := by
  have hg : ContDiff ℝ 1 (fun p : E × ℝ => f (p.1 + p.2 • v)) := by
    simpa using translateIntegrand_finite 1 (by simpa using hf) v
  apply (parameter_hasFDerivAt_one hg z u).unique
  simpa only [id_eq, ContinuousLinearMap.comp_id, Function.comp_def] using
    ((hf.differentiable (by simp)) (z + u • v)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).add_const (u • v))

theorem translateAverage_hasFDerivAt_one {f : E → F} (hf : ContDiff ℝ 1 f)
    (v : E) (z : E) :
    HasFDerivAt (translateAverage v f) (translateAverage v (fderiv ℝ f) z) z := by
  have hg : ContDiff ℝ 1 (fun p : E × ℝ => f (p.1 + p.2 • v)) := by
    simpa using translateIntegrand_finite 1 (by simpa using hf) v
  have h := parameterIntegral_hasFDerivAt_one hg 0 1 z
  simp_rw [parameterDerivative_translate_one hf] at h
  exact h

variable [CompleteSpace F]

theorem translateAverage_contDiff_finite {f : E → F} (n : ℕ)
    (hf : ContDiff ℝ (n : ℕ∞) f) (v : E) :
    ContDiff ℝ (n : ℕ∞) (translateAverage v f) :=
  parameterIntegral_contDiff_finite n (translateIntegrand_finite n hf v) 0 1

theorem iteratedFDeriv_translateAverage_finite (n : ℕ) :
    ∀ {f : E → F}, ContDiff ℝ (n : ℕ∞) f → ∀ (v z : E),
      iteratedFDeriv ℝ n (translateAverage v f) z =
        translateAverage v (iteratedFDeriv ℝ n f) z := by
  induction n with
  | zero =>
    intro f hf v z
    let L := (continuousMultilinearCurryFin0 ℝ E F).symm
    change L (∫ u in (0 : ℝ)..1, f (z + u • v)) =
      ∫ u in (0 : ℝ)..1, L (f (z + u • v))
    exact (L.toContinuousLinearEquiv.toContinuousLinearMap.intervalIntegral_comp_comm
      (μ := volume) (a := (0 : ℝ)) (b := 1)
      ((hf.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable _ _)).symm
  | succ n ih =>
    intro f hf v z
    let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) F).symm
    have hn : ContDiff ℝ (n : ℕ∞) f := hf.of_le (by exact_mod_cast Nat.le_succ n)
    have heq : iteratedFDeriv ℝ n (translateAverage v f) =
        translateAverage v (iteratedFDeriv ℝ n f) := funext (ih hn v)
    have hfn : ContDiff ℝ 1 (iteratedFDeriv ℝ n f) :=
      hf.iteratedFDeriv_right (by exact_mod_cast (show 1 + n ≤ n + 1 by omega))
    change L (fderiv ℝ (iteratedFDeriv ℝ n (translateAverage v f)) z) =
      ∫ u in (0 : ℝ)..1, L (fderiv ℝ (iteratedFDeriv ℝ n f) (z + u • v))
    rw [heq, (translateAverage_hasFDerivAt_one hfn v z).fderiv]
    change L (∫ u in (0 : ℝ)..1, fderiv ℝ (iteratedFDeriv ℝ n f) (z + u • v)) = _
    exact (L.toContinuousLinearEquiv.toContinuousLinearMap.intervalIntegral_comp_comm
      (μ := volume) (a := (0 : ℝ)) (b := 1)
      (((hfn.fderiv_right (m := 0) (by simp)).continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable _ _)).symm

theorem norm_jet_translateAverage_le_finite {f : E → F} (n : ℕ)
    (hf : ContDiff ℝ (n : ℕ∞) f) (v z : E) (C : ℝ)
    (h : ∀ u : ℝ, ‖iteratedFDeriv ℝ n f (z + u • v)‖ ≤ C) :
    ‖iteratedFDeriv ℝ n (translateAverage v f) z‖ ≤ C := by
  rw [iteratedFDeriv_translateAverage_finite n hf]
  unfold translateAverage
  simpa using (intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (C := C)
    (f := fun u => iteratedFDeriv ℝ n f (z + u • v)) (fun u _ => h u))
end Average

section Centering
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem liftedAverage_contDiff_finite {f : P × Plane → ℝ} (n : ℕ)
    (hf : ContDiff ℝ (n : ℕ∞) f) :
    ContDiff ℝ (n : ℕ∞) (liftedAverage f) :=
  translateAverage_contDiff_finite n (translateAverage_contDiff_finite n hf _) _

theorem norm_jet_liftedAverage_le_finite {f : P × Plane → ℝ} (n : ℕ)
    (hf : ContDiff ℝ (n : ℕ∞) f) (z : P × Plane) (C : ℝ)
    (h : ∀ Y : Plane, ‖iteratedFDeriv ℝ n f (z.1, Y)‖ ≤ C) :
    ‖iteratedFDeriv ℝ n (liftedAverage f) z‖ ≤ C := by
  unfold liftedAverage
  apply norm_jet_translateAverage_le_finite n (translateAverage_contDiff_finite n hf _)
  intro y
  apply norm_jet_translateAverage_le_finite n hf
  intro x
  rcases z with ⟨q, Y⟩
  simpa only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero] using
    h (Y + y • ((0 : ℝ), (1 : ℝ)) + x • ((1 : ℝ), (0 : ℝ)))

theorem realCentered_contDiff_finite {f : P × Plane → ℝ} (n : ℕ)
    (hf : ContDiff ℝ (n : ℕ∞) f) (hp : ParameterPeriodic f) :
    ContDiff ℝ (n : ℕ∞) (realCentered f) := by
  have he : realCentered f = f - liftedAverage f := by
    funext w
    change f w - parameterMean f w.1 = f w - liftedAverage f w
    rw [liftedAverage_eq_mean hp]
  rw [he]
  exact hf.sub (liftedAverage_contDiff_finite n hf)

theorem realCentered_jet_le_two_finite {f : P × Plane → ℝ} (n : ℕ)
    (hf : ContDiff ℝ (n : ℕ∞) f) (hp : ParameterPeriodic f) (z : P × Plane) (C : ℝ)
    (h : ∀ Y : Plane, ‖iteratedFDeriv ℝ n f (z.1, Y)‖ ≤ C) :
    ‖iteratedFDeriv ℝ n (realCentered f) z‖ ≤ 2 * C := by
  have he : realCentered f = f - liftedAverage f := by
    funext w
    change f w - parameterMean f w.1 = f w - liftedAverage f w
    rw [liftedAverage_eq_mean hp]
  rw [he, iteratedFDeriv_sub_apply hf.contDiffAt (liftedAverage_contDiff_finite n hf).contDiffAt]
  have h1 : ‖iteratedFDeriv ℝ n f z‖ ≤ C := by
    rcases z with ⟨q, Y⟩
    exact h Y
  have h2 := norm_jet_liftedAverage_le_finite n hf z C h
  exact (norm_sub_le _ _).trans (by linarith)

omit [NormedSpace ℝ P] in
theorem realCentered_zeroMean_continuous {f : P × Plane → ℝ} (hf : Continuous f) :
    ∀ q, parameterMean (realCentered f) q = 0 := by
  intro q
  change FourierAlias.torusMean (fun Y => f (q,Y) - parameterMean f q) = 0
  rw [FourierAlias.torusMean_sub (f := fun Y => f (q,Y)) (g := fun _ => parameterMean f q)
    (hf.comp (continuous_const.prodMk continuous_id)) continuous_const, FourierAlias.torusMean_const]
  exact sub_self _
end Centering

section Source
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

theorem realCenterSource_contDiff_finite {f : ℝ × (S × Plane) → ℝ} (n : ℕ)
    (hf : ContDiff ℝ (n : ℕ∞) f) (hp : SourcePeriodic f) :
    ContDiff ℝ (n : ℕ∞) (realCenterSource f) := by
  have hprod : ContDiff ℝ (n : ℕ∞) (toProduct f) :=
    hf.comp (LinearIsometryEquiv.prodAssoc ℝ ℝ S Plane).toContinuousLinearEquiv.contDiff
  exact (realCentered_contDiff_finite n hprod (fun q => hp q.1 q.2)).comp
    (LinearIsometryEquiv.prodAssoc ℝ ℝ S Plane).symm.toContinuousLinearEquiv.contDiff

theorem realCenterSource_finiteJets_fiber_zero_finite {f : ℝ × (S × Plane) → ℝ}
    (a b : ℝ) (n : ℕ) (hf : ContDiff ℝ (n : ℕ∞) f) (hp : SourcePeriodic f)
    (C : ℝ) (s : S) (h : FiniteJetBound n f (fiberShell a b s) C) :
    FiniteJetBound n (realCenterSource f) (fiberShell a b s) (2 * C) := by
  intro j hj z hz
  have hjreg : ContDiff ℝ (j : ℕ∞) (toProduct f) :=
    (hf.of_le (by exact_mod_cast hj)).comp
      (LinearIsometryEquiv.prodAssoc ℝ ℝ S Plane).toContinuousLinearEquiv.contDiff
  change ‖iteratedFDeriv ℝ j (fromProduct (realCentered (toProduct f))) z‖ ≤ _
  rw [norm_iteratedFDeriv_fromProduct]
  apply realCentered_jet_le_two_finite j hjreg (fun q => hp q.1 q.2)
  intro Y
  rw [norm_iteratedFDeriv_toProduct]
  exact h j hj (z.1,(z.2.1,Y)) ⟨hz.1,hz.2⟩
end Source
end ProofAudit.FiniteCentering

#print axioms ProofAudit.FiniteCentering.translateIntegrand_finite
#print axioms ProofAudit.FiniteCentering.parameterDerivative_translate_one
#print axioms ProofAudit.FiniteCentering.translateAverage_hasFDerivAt_one
#print axioms ProofAudit.FiniteCentering.translateAverage_contDiff_finite
#print axioms ProofAudit.FiniteCentering.iteratedFDeriv_translateAverage_finite
#print axioms ProofAudit.FiniteCentering.norm_jet_translateAverage_le_finite
#print axioms ProofAudit.FiniteCentering.liftedAverage_contDiff_finite
#print axioms ProofAudit.FiniteCentering.norm_jet_liftedAverage_le_finite
#print axioms ProofAudit.FiniteCentering.realCentered_contDiff_finite
#print axioms ProofAudit.FiniteCentering.realCentered_jet_le_two_finite
#print axioms ProofAudit.FiniteCentering.realCentered_zeroMean_continuous
#print axioms ProofAudit.FiniteCentering.realCenterSource_contDiff_finite
#print axioms ProofAudit.FiniteCentering.realCenterSource_finiteJets_fiber_zero_finite
