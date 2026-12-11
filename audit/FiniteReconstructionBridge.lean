import audit.EndpointFiniteScalar
import audit.EndpointReconstruction
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! The reconstruction bridge at precisely two derivatives. The inverse fourth
power of the lattice weight is summable; Cauchy-Schwarz uses the square
moment of order two rather than an additional pointwise derivative. -/

noncomputable section
namespace ProofAudit.FiniteReconstructionBridge
open NavierStokes NavierStokes.TorusInverse
open ProofAudit.EndpointOscillatory ProofAudit.EndpointScalar
open ProofAudit.EndpointFiniteCoefficient ProofAudit.EndpointReconstruction
open Set MeasureTheory
open scoped ContDiff Interval BigOperators Topology

theorem absolute_coeff_sum_le (s : Finset Frequency) (a : Frequency → ℂ)
    {B : ℝ} (hB : 0 ≤ B)
    (ha : ∑ k ∈ s, (weight k ^ 2 * ‖a k‖) ^ 2 ≤ B ^ 2) :
    ∑ k ∈ s, ‖a k‖ ≤
      Real.sqrt (∑' k : Frequency, (weight k ^ 4)⁻¹) * B := by
  have hs : ∑ k ∈ s, ((weight k ^ 2)⁻¹) ^ 2 ≤
      ∑' k : Frequency, (weight k ^ 4)⁻¹ := by
    have he (k : Frequency) : ((weight k ^ 2)⁻¹) ^ 2 = (weight k ^ 4)⁻¹ := by
      rw [inv_pow, ← pow_mul]
    simp_rw [he]
    exact SmoothFourierData.summable_weight_inv_four.sum_le_tsum s
      (fun k _ => by positivity)
  calc
    _ = ∑ k ∈ s, (weight k ^ 2)⁻¹ * (weight k ^ 2 * ‖a k‖) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt (pow_pos (weight_pos k) 2)), one_mul]
    _ ≤ Real.sqrt (∑ k ∈ s, ((weight k ^ 2)⁻¹) ^ 2) *
        Real.sqrt (∑ k ∈ s, (weight k ^ 2 * ‖a k‖) ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt s _ _
    _ ≤ Real.sqrt (∑' k : Frequency, (weight k ^ 4)⁻¹) * Real.sqrt (B ^ 2) :=
      mul_le_mul (Real.sqrt_le_sqrt hs) (Real.sqrt_le_sqrt ha)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_sq hB]

theorem coefficient_norm_summable_finite {f : ParametricTorusInverse.Source}
    {a b B t : ℝ} (hB : 0 ≤ B) (hm : MomentBudget 2 f a b B)
    (ht : t ∈ Icc a b) :
    Summable (fun k : Frequency => ‖ParametricTorusInverse.coefficient f t k‖) := by
  apply summable_of_sum_le (c := Real.sqrt (∑' k : Frequency, (weight k ^ 4)⁻¹) * B)
    (fun k => norm_nonneg _)
  intro s
  exact absolute_coeff_sum_le s _ hB (hm 0 2 (by decide) t ht s)

/-- Finite sums of integrated norms have a uniform bound, so the full
integrated absolute series is summable. No pointwise decay of order four
of the source coefficient is required. -/
theorem translatedTerm_integral_norm_summable_finite (d : Direction) (M : ℝ)
    {a b B : ℝ} (hab : a ≤ b) (hB : 0 ≤ B)
    {f : ParametricTorusInverse.Source} (hf : ContDiff ℝ 2 f)
    (hm : MomentBudget 2 f a b B) (z : ℝ × Plane) :
    Summable (fun k : Frequency => ∫ t in a..b, ‖translatedTerm d M f z k t‖) := by
  apply summable_of_sum_le
    (c := (Real.sqrt (∑' k : Frequency, (weight k ^ 4)⁻¹) * B) * (b - a))
  · intro k
    change 0 ≤ ∫ t in a..b, ‖translatedTerm d M f z k t‖
    rw [intervalIntegral.integral_of_le hab]
    exact integral_nonneg (fun t => norm_nonneg _)
  · intro s
    have hp (t : ℝ) (ht : t ∈ Icc a b) :
        ∑ k ∈ s, (1 : ℝ) * ‖ParametricTorusInverse.coefficient f t k‖ ≤
          Real.sqrt (∑' k : Frequency, (weight k ^ 4)⁻¹) * B := by
      simpa only [one_mul] using absolute_coeff_sum_le s
        (ParametricTorusInverse.coefficient f t) hB (hm 0 2 (by decide) t ht s)
    have hh := finite_weighted_integral_norm_le hab s (fun _ => (1 : ℝ))
      (fun k t => ParametricTorusInverse.coefficient f t k)
      (fun k _ => (coefficient_finite 2 hf k).continuous) hp
    simpa only [translatedTerm_norm, one_mul] using hh

open SmoothFourierData

/-- The original torus reconstruction proof needs only absolute summability
once the function is continuous. -/
theorem torusSeries_coefficient_of_norm_summable (f : C(Torus, ℂ))
    (ha : Summable (fun k : Frequency => ‖coefficient (torusLift f) k‖))
    (z : Torus) : torusSeries (coefficient (torusLift f)) z = f z := by
  have hc (k : Fin 2 → ℤ) : UnitAddTorus.mFourierCoeff (nativeFunction f) k =
      coefficient (torusLift f) (k 0, k 1) := by
    rw [native_coefficient_eq, coefficient_lift_eq_torus]
  have hsum : Summable (UnitAddTorus.mFourierCoeff (nativeFunction f)) := by
    have hcoef : Summable (coefficient (torusLift f)) := Summable.of_norm ha
    have h := hcoef.comp_injective (finTwoArrowEquiv ℤ).injective
    have heq : UnitAddTorus.mFourierCoeff (nativeFunction f) =
        (fun k : Fin 2 → ℤ => coefficient (torusLift f) (k 0, k 1)) := funext hc
    rw [heq]
    exact h
  have h := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsum ![z.1, z.2]
  simp_rw [hc] at h
  have hnative : HasSum (fun k : Fin 2 → ℤ =>
      coefficient (torusLift f) (k 0, k 1) * torusMode (k 0, k 1) z) (f z) := by
    simpa [hc, native_mode_eq, nativeFunction, smul_eq_mul] using h
  have hpairs : HasSum (fun k : Frequency =>
      coefficient (torusLift f) k * torusMode k z) (f z) :=
    (finTwoArrowEquiv ℤ).hasSum_iff.mp hnative
  exact hpairs.tsum_eq

theorem series_coefficient_of_norm_summable {f : Plane → ℂ} (hf : Continuous f)
    (hp : UnitPeriodic f) (ha : Summable (fun k : Frequency => ‖coefficient f k‖))
    (x : Plane) : series (coefficient f) x = f x := by
  rw [series_eq_torusSeries]
  exact torusSeries_coefficient_of_norm_summable (descendContinuous f hf hp) ha _

theorem translatedTerm_sum_finite (d : Direction) (M : ℝ)
    {a b B : ℝ} {f : ParametricTorusInverse.Source} (hf : ContDiff ℝ 2 f)
    (hp : ParametricTorusInverse.Periodic f) (hB : 0 ≤ B)
    (hm : MomentBudget 2 f a b B) (z : ℝ × Plane) (t : ℝ) (ht : t ∈ Icc a b) :
    (∑' k : Frequency, translatedTerm d M f z k t) =
      f (t, z.2 + (M * (t - z.1)) • vector d) :=
  series_coefficient_of_norm_summable
    (hf.continuous.comp (continuous_const.prodMk continuous_id))
    (hp t) (coefficient_norm_summable_finite hB hm ht) _

end ProofAudit.FiniteReconstructionBridge

#print axioms ProofAudit.FiniteReconstructionBridge.absolute_coeff_sum_le
#print axioms ProofAudit.FiniteReconstructionBridge.coefficient_norm_summable_finite
#print axioms ProofAudit.FiniteReconstructionBridge.translatedTerm_integral_norm_summable_finite
#print axioms ProofAudit.FiniteReconstructionBridge.torusSeries_coefficient_of_norm_summable
#print axioms ProofAudit.FiniteReconstructionBridge.series_coefficient_of_norm_summable
#print axioms ProofAudit.FiniteReconstructionBridge.translatedTerm_sum_finite
