import NavierStokes.ParametricTorusInverse

/-!
# Exact resonance witness for the translated integral

The source is a single complex Fourier character moving at the frequency
of the translated integration line. Smoothness, support, periodicity and
zero mean are genuine properties of the source. The output identity does
not assume an estimate. Higher-jet scaling and the real witness remain
separate tasks.
-/
noncomputable section
namespace ProofAudit.EndpointResonance
open NavierStokes NavierStokes.TorusInverse Set MeasureTheory
open scoped ContDiff Interval

theorem mode_add (k : Frequency) (X Y : Plane) :
    mode k (X + Y) = mode k X * mode k Y := by
  unfold mode
  rw [map_add, Complex.exp_add]

theorem mode_unitPeriodic (k : Frequency) : SmoothFourierData.UnitPeriodic (mode k) := by
  have he : mode k = SmoothFourierData.torusLift (torusMode k) := by
    funext Y
    exact mode_eq_torusMode k Y
  rw [he]
  exact SmoothFourierData.torusLift_periodic _

theorem coefficient_mode_zero {k : Frequency} (hk : k ≠ 0) :
    SmoothFourierData.coefficient (mode k) 0 = 0 := by
  have he : mode k = SmoothFourierData.torusLift (torusMode k) := by
    funext Y
    exact mode_eq_torusMode k Y
  rw [he, SmoothFourierData.coefficient_lift_eq_torus]
  unfold SmoothFourierData.torusCoefficient
  have hzero (z : Torus) : torusMode (-(0 : Frequency)) z = 1 := by
    simp [torusMode, fourier_zero]
  simp_rw [hzero, one_mul]
  rw [integral_torusMode, if_neg hk]

theorem coefficient_const_mul (f : Plane → ℂ) (c : ℂ) (k : Frequency) :
    SmoothFourierData.coefficient (fun Y => c * f Y) k =
      c * SmoothFourierData.coefficient f k := by
  unfold SmoothFourierData.coefficient
  simp_rw [SmoothFourierData.unitCoeff_const_mul]

noncomputable def resonanceSource (d : Direction) (k : Frequency)
    (M : ℝ) (ψ : ℝ → ℂ) : ℝ × Plane → ℂ :=
  fun z => ψ z.1 * mode k (z.2 - (M * z.1) • vector d)

theorem resonanceSource_smooth (d : Direction) (k : Frequency) (M : ℝ)
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (resonanceSource d k M ψ) := by
  unfold resonanceSource
  exact (hψ.comp contDiff_fst).mul
    ((ParametricTorusInverse.mode_smooth k).comp
      (contDiff_snd.sub ((contDiff_const.mul contDiff_fst).smul contDiff_const)))

theorem resonanceSource_supported (d : Direction) (k : Frequency) (M : ℝ)
    {ψ : ℝ → ℂ} {a b : ℝ} (hψ : Function.support ψ ⊆ Icc a b) :
    RadialAlias.RadiallySupported a b (resonanceSource d k M ψ) := by
  intro z hz
  by_contra hout
  have hzero : ψ z.1 = 0 := by
    by_contra hn
    exact hout (hψ hn)
  exact hz (by simp [resonanceSource, hzero])

theorem resonanceSource_periodic (d : Direction) (k : Frequency) (M : ℝ)
    (ψ : ℝ → ℂ) : ParametricTorusInverse.Periodic (resonanceSource d k M ψ) := by
  intro t Y l
  change ψ t * mode k (Y + ((l.1 : ℝ), (l.2 : ℝ)) - (M * t) • vector d) =
    ψ t * mode k (Y - (M * t) • vector d)
  have he : Y + ((l.1 : ℝ), (l.2 : ℝ)) - (M * t) • vector d =
      (Y - (M * t) • vector d) + ((l.1 : ℝ), (l.2 : ℝ)) := by abel
  rw [he, mode_unitPeriodic k]

theorem resonanceSource_zeroMean (d : Direction) {k : Frequency} (hk : k ≠ 0)
    (M : ℝ) (ψ : ℝ → ℂ) : ParametricTorusInverse.ZeroMean (resonanceSource d k M ψ) := by
  intro t
  let c : ℂ := ψ t * mode k (-((M * t) • vector d))
  have hslice : ParametricTorusInverse.slice (resonanceSource d k M ψ) t =
      fun Y => c * mode k Y := by
    funext Y
    change ψ t * mode k (Y - (M * t) • vector d) = c * mode k Y
    rw [sub_eq_add_neg, mode_add]
    dsimp [c]
    ring
  unfold ParametricTorusInverse.mean ParametricTorusInverse.coefficient
  rw [hslice, coefficient_const_mul, coefficient_mode_zero hk, mul_zero]

theorem resonanceSource_norm (d : Direction) (k : Frequency) (M : ℝ)
    (ψ : ℝ → ℂ) (z : ℝ × Plane) :
    ‖resonanceSource d k M ψ z‖ = ‖ψ z.1‖ := by
  simp [resonanceSource, norm_mul, norm_mode]

/-- Exact cancellation of the moving phase in the actual whole-line translated integral. -/
theorem resonance_totalIntegral (d : Direction) (k : Frequency) (M : ℝ)
    {ψ : ℝ → ℂ} {a b : ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hs : Function.support ψ ⊆ Icc a b) (z : ℝ × Plane) :
    TransportPrimitive.totalIntegral M (vector d) (resonanceSource d k M ψ) z =
      (∫ t in a..b, ψ t) * mode k (z.2 - (M * z.1) • vector d) := by
  rw [TransportPrimitive.totalIntegral_eq_radialInterval
    (resonanceSource_smooth d k M hψ).continuous (resonanceSource_supported d k M hs)]
  have he (t : ℝ) : z.2 + (M * (t - z.1)) • vector d - (M * t) • vector d =
      z.2 - (M * z.1) • vector d := by
    rw [mul_sub, sub_smul]
    abel
  simp only [resonanceSource, he, intervalIntegral.integral_mul_const]

theorem resonance_totalIntegral_norm (d : Direction) (k : Frequency) (M : ℝ)
    {ψ : ℝ → ℂ} {a b : ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hs : Function.support ψ ⊆ Icc a b) (z : ℝ × Plane) :
    ‖TransportPrimitive.totalIntegral M (vector d) (resonanceSource d k M ψ) z‖ =
      ‖∫ t in a..b, ψ t‖ := by
  rw [resonance_totalIntegral d k M hψ hs z, norm_mul, norm_mode, mul_one]

end ProofAudit.EndpointResonance

#print axioms ProofAudit.EndpointResonance.mode_add
#print axioms ProofAudit.EndpointResonance.mode_unitPeriodic
#print axioms ProofAudit.EndpointResonance.coefficient_mode_zero
#print axioms ProofAudit.EndpointResonance.coefficient_const_mul
#print axioms ProofAudit.EndpointResonance.resonanceSource_smooth
#print axioms ProofAudit.EndpointResonance.resonanceSource_supported
#print axioms ProofAudit.EndpointResonance.resonanceSource_periodic
#print axioms ProofAudit.EndpointResonance.resonanceSource_zeroMean
#print axioms ProofAudit.EndpointResonance.resonanceSource_norm
#print axioms ProofAudit.EndpointResonance.resonance_totalIntegral
#print axioms ProofAudit.EndpointResonance.resonance_totalIntegral_norm
