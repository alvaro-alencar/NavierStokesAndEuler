import audit.EndpointFiniteLine
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Finite regularity of fixed-interval parameter integrals and of the
actual Fourier coefficients. No joint endpoint claim is made here. -/

noncomputable section
namespace ProofAudit.EndpointFiniteCoefficient
open NavierStokes NavierStokes.TorusInverse
open ProofAudit.EndpointOscillatory ProofAudit.EndpointFiniteLine
open Set Filter Function MeasureTheory
open scoped ContDiff Interval Topology

universe u
section Parameter
variable {H G : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem parameterDerivative_finite {g : H × ℝ → G} (n : ℕ∞)
    (hg : ContDiff ℝ (n + 1) g) :
    ContDiff ℝ n (TransportPrimitive.parameterDerivative g) := by
  exact (hg.fderiv_right (by simp)).clm_comp contDiff_const

theorem parameter_hasFDerivAt_one {g : H × ℝ → G} (hg : ContDiff ℝ 1 g)
    (x : H) (t : ℝ) :
    HasFDerivAt (fun y => g (y, t)) (TransportPrimitive.parameterDerivative g (x, t)) x := by
  simpa only [Function.comp_def, TransportPrimitive.parameterDerivative] using
    ((hg.differentiable (by simp)) (x, t)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))

theorem parameterIntegral_hasFDerivAt_one {g : H × ℝ → G} (hg : ContDiff ℝ 1 g)
    (a b : ℝ) (x : H) :
    HasFDerivAt (fun y => ∫ t in a..b, g (y, t))
      (∫ t in a..b, TransportPrimitive.parameterDerivative g (x, t)) x := by
  have hd : Continuous (TransportPrimitive.parameterDerivative g) :=
    (parameterDerivative_finite 0 (by simpa using hg)).continuous
  obtain ⟨ε, hε, C, hC⟩ := TransportPrimitive.uniform_local_bound hd x a b
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun y t => TransportPrimitive.parameterDerivative g (y, t))
    (bound := fun _ => C) (Metric.ball_mem_nhds _ hε)
  · exact Eventually.of_forall fun y =>
      (hg.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact (hg.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
  · exact (hd.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact Eventually.of_forall fun t ht y hy => hC y hy t (uIoc_subset_uIcc ht)
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun t _ y _ => parameter_hasFDerivAt_one hg y t

theorem parameterIntegral_contDiff_finite (n : ℕ) :
    ∀ {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
      {g : H × ℝ → G}, ContDiff ℝ (n : ℕ∞) g → ∀ a b : ℝ,
        ContDiff ℝ (n : ℕ∞) (fun y => ∫ t in a..b, g (y, t)) := by
  induction n with
  | zero =>
    intro G _ _ _ g hg a b
    exact contDiff_zero.mpr
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) (f := fun y t => g (y, t)) hg.continuous a b)
  | succ n ih =>
    intro G _ _ _ g hg a b
    rw [show ((n + 1 : ℕ) : ℕ∞) = (n : ℕ∞) + 1 by simp] at hg ⊢
    apply contDiff_succ_iff_hasFDerivAt.mpr
    exact ⟨fun x => ∫ t in a..b, TransportPrimitive.parameterDerivative g (x, t),
      ih (parameterDerivative_finite (n : ℕ∞) hg) a b,
      parameterIntegral_hasFDerivAt_one (hg.of_le (by simp)) a b⟩
end Parameter

open ParametricTorusInverse

theorem weightedSource_finite {f : ParametricTorusInverse.Source} (n : ℕ)
    (hf : ContDiff ℝ (n : ℕ∞) f) (k : Frequency) :
    ContDiff ℝ (n : ℕ∞) (weightedSource k f) := by
  have hk : ContDiff ℝ (n : ℕ∞) (SmoothFourierData.kernel k) :=
    (kernel_smooth k).of_le (by simp)
  exact (hk.comp (contDiff_snd.prodMk contDiff_fst.snd)).mul
    (hf.comp (contDiff_fst.fst.prodMk (contDiff_snd.prodMk contDiff_fst.snd)))

theorem coefficient_finite {f : ParametricTorusInverse.Source} (n : ℕ)
    (hf : ContDiff ℝ (n : ℕ∞) f) (k : Frequency) :
    ContDiff ℝ (n : ℕ∞) (fun t => coefficient f t k) := by
  have hi := parameterIntegral_contDiff_finite n (weightedSource_finite n hf k)
    (0 : ℝ) 1
  have ho := parameterIntegral_contDiff_finite n hi (0 : ℝ) 1
  simpa only [coefficient, SmoothFourierData.coefficient_eq_doubleIntegral, weightedSource,
    slice] using ho

theorem coefficient_oscIntegral_norm_le_finite (d : Direction) (k : Frequency) (M : ℝ)
    {a b : ℝ} (hab : a ≤ b) {f : ParametricTorusInverse.Source}
    (q : ℕ) (hf : ContDiff ℝ (q : ℕ∞) f)
    (hs : RadialAlias.RadiallySupported a b f) (hk : k ≠ 0) (hM : M ≠ 0) :
    ‖oscIntegral a b (omega * (M : ℂ) * (symbol d k : ℂ))
      (fun t => coefficient f t k)‖ ≤
      (‖omega⁻¹‖ * |M|⁻¹ * |symbol d k|⁻¹) ^ q *
        ∫ t in a..b, ‖iteratedDeriv q (fun u => coefficient f u k) t‖ := by
  have h := oscIntegral_norm_le_finite hab
    (oscillatory_slope_ne_zero d k M hk hM) (oscillatory_slope_re_zero d k M)
    q (coefficient_finite q hf k) (coefficient_curve_supported hs k)
  rw [← norm_inv, oscillatory_slope_inv_norm] at h
  exact h

end ProofAudit.EndpointFiniteCoefficient

#print axioms ProofAudit.EndpointFiniteCoefficient.parameterDerivative_finite
#print axioms ProofAudit.EndpointFiniteCoefficient.parameter_hasFDerivAt_one
#print axioms ProofAudit.EndpointFiniteCoefficient.parameterIntegral_hasFDerivAt_one
#print axioms ProofAudit.EndpointFiniteCoefficient.parameterIntegral_contDiff_finite
#print axioms ProofAudit.EndpointFiniteCoefficient.weightedSource_finite
#print axioms ProofAudit.EndpointFiniteCoefficient.coefficient_finite
#print axioms ProofAudit.EndpointFiniteCoefficient.coefficient_oscIntegral_norm_le_finite
