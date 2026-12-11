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


/-- A single partial derivative consumes exactly one order. -/
theorem parameterPartial_finite {f : ParametricTorusInverse.Source} (n : ℕ)
    (hf : ContDiff ℝ ((n : ℕ∞) + 1) f) :
    ContDiff ℝ (n : ℕ∞) (parameterPartial f) := by
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem parameter_slice_hasDerivAt_one {f : Source} (hf : ContDiff ℝ 1 f)
    (p : ℝ) (Y : Plane) :
    HasDerivAt (fun q => f (q, Y)) (parameterPartial f (p, Y)) p := by
  exact ((hf.differentiable (by simp)) (p, Y)).hasFDerivAt.comp_hasDerivAt p
    ((hasDerivAt_id p).prodMk (hasDerivAt_const p Y))

theorem integral_hasDerivAt_one {g g' : ℝ × ℝ → ℂ} (hg : ContDiff ℝ 1 g)
    (hd : ∀ p u, HasDerivAt (fun q => g (q, u)) (g' (p, u)) p)
    (a b p : ℝ) :
    HasDerivAt (fun q => ∫ u in a..b, g (q, u)) (∫ u in a..b, g' (p, u)) p := by
  have hh := (parameterIntegral_hasFDerivAt_one hg a b p).hasDerivAt
  have hi : IntervalIntegrable (fun u => TransportPrimitive.parameterDerivative g (p, u))
      volume a b :=
    ((parameterDerivative_finite 0 (by simpa using hg)).continuous.comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable a b
  rw [ContinuousLinearMap.intervalIntegral_apply hi (1 : ℝ)] at hh
  convert! hh using 1
  apply intervalIntegral.integral_congr
  intro u hu
  exact ((parameter_hasFDerivAt_one hg p u).hasDerivAt.unique (hd p u)).symm

theorem coefficient_hasDerivAt_one {f : Source} (hf : ContDiff ℝ 1 f)
    (k : Frequency) (p : ℝ) :
    HasDerivAt (fun q => coefficient f q k) (coefficient (parameterPartial f) p k) p := by
  let inner : ℝ × ℝ → ℂ := fun q => ∫ x in (0 : ℝ)..1, weightedSource k f (q, x)
  let innerD : ℝ × ℝ → ℂ := fun q => ∫ x in (0 : ℝ)..1,
    weightedSource k (parameterPartial f) (q, x)
  have hi : ContDiff ℝ 1 inner :=
    parameterIntegral_contDiff_finite 1 (weightedSource_finite 1 hf k) 0 1
  have hd : ∀ q y, HasDerivAt (fun u => inner (u, y)) (innerD (q, y)) q := by
    intro q y
    have hy : ContDiff ℝ 1 (fun z : ℝ × ℝ => weightedSource k f ((z.1, y), z.2)) :=
      ((weightedSource_finite 1 hf k).comp
        ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd))
    exact integral_hasDerivAt_one
      (g' := fun z : ℝ × ℝ => weightedSource k (parameterPartial f) ((z.1, y), z.2))
      hy (fun u x => by
        simpa only [weightedSource] using
          (parameter_slice_hasDerivAt_one hf u (x, y)).const_mul
            (SmoothFourierData.kernel k (x, y))) 0 1 q
  have ho := integral_hasDerivAt_one hi hd 0 1 p
  simpa only [coefficient, SmoothFourierData.coefficient_eq_doubleIntegral, slice,
    inner, innerD, weightedSource] using ho

/-- The actual q-fold radial jet commutes with the Fourier coefficient,
under exactly q joint continuous derivatives. -/
theorem iteratedDeriv_coefficient_finite (q : ℕ) :
    ∀ {f : ParametricTorusInverse.Source}, ContDiff ℝ (q : ℕ∞) f →
      ∀ k : Frequency, iteratedDeriv q (fun t => coefficient f t k) =
        fun t => coefficient (parameterJet q f) t k := by
  induction q with
  | zero =>
    intro f hf k
    rfl
  | succ q ih =>
    intro f hf k
    have hq : ContDiff ℝ (q : ℕ∞) (parameterPartial f) :=
      parameterPartial_finite q (by simpa using hf)
    have h1 : ContDiff ℝ 1 f := hf.of_le (by simp)
    have he : deriv (fun t => coefficient f t k) =
        fun t => coefficient (parameterPartial f) t k :=
      funext fun t => (coefficient_hasDerivAt_one h1 k t).deriv
    rw [iteratedDeriv_succ', he, ih hq k]
    rfl

/-- The finite-order coefficient estimate now involves the actual source jet,
not an unidentified derivative of the scalar coefficient curve. -/
theorem coefficient_oscIntegral_sourceJet_norm_le_finite (d : Direction) (k : Frequency) (M : ℝ)
    {a b : ℝ} (hab : a ≤ b) {f : ParametricTorusInverse.Source}
    (q : ℕ) (hf : ContDiff ℝ (q : ℕ∞) f)
    (hs : RadialAlias.RadiallySupported a b f) (hk : k ≠ 0) (hM : M ≠ 0) :
    ‖oscIntegral a b (omega * (M : ℂ) * (symbol d k : ℂ))
      (fun t => coefficient f t k)‖ ≤
      (‖omega⁻¹‖ * |M|⁻¹ * |symbol d k|⁻¹) ^ q *
        ∫ t in a..b, ‖coefficient (parameterJet q f) t k‖ := by
  have h := coefficient_oscIntegral_norm_le_finite d k M hab q hf hs hk hM
  rw [iteratedDeriv_coefficient_finite q hf k] at h
  exact h

end ProofAudit.EndpointFiniteCoefficient

#print axioms ProofAudit.EndpointFiniteCoefficient.parameterDerivative_finite
#print axioms ProofAudit.EndpointFiniteCoefficient.parameter_hasFDerivAt_one
#print axioms ProofAudit.EndpointFiniteCoefficient.parameterIntegral_hasFDerivAt_one
#print axioms ProofAudit.EndpointFiniteCoefficient.parameterIntegral_contDiff_finite
#print axioms ProofAudit.EndpointFiniteCoefficient.weightedSource_finite
#print axioms ProofAudit.EndpointFiniteCoefficient.coefficient_finite
#print axioms ProofAudit.EndpointFiniteCoefficient.coefficient_oscIntegral_norm_le_finite
#print axioms ProofAudit.EndpointFiniteCoefficient.parameterPartial_finite
#print axioms ProofAudit.EndpointFiniteCoefficient.parameter_slice_hasDerivAt_one
#print axioms ProofAudit.EndpointFiniteCoefficient.integral_hasDerivAt_one
#print axioms ProofAudit.EndpointFiniteCoefficient.coefficient_hasDerivAt_one
#print axioms ProofAudit.EndpointFiniteCoefficient.iteratedDeriv_coefficient_finite
#print axioms ProofAudit.EndpointFiniteCoefficient.coefficient_oscIntegral_sourceJet_norm_le_finite
