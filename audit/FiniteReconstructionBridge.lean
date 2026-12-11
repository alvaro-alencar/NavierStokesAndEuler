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

theorem translatedTerm_continuous_finite (d : Direction) (M : ℝ)
    {f : ParametricTorusInverse.Source} (hf : ContDiff ℝ 2 f)
    (z : ℝ × Plane) (k : Frequency) :
    Continuous (translatedTerm d M f z k) := by
  unfold translatedTerm
  exact (coefficient_finite 2 hf k).continuous.mul
    ((continuous_mode k).comp
      (continuous_const.add ((continuous_const.mul
        (continuous_id.sub continuous_const)).smul continuous_const)))

/-- Interval-local reconstruction suffices for exchanging the series and integral. -/
theorem totalIntegral_eq_tsum_translatedTerm_finite (d : Direction) (M : ℝ)
    {a b B : ℝ} (hab : a ≤ b)
    {f : ParametricTorusInverse.Source} (hf : ContDiff ℝ 2 f)
    (hp : ParametricTorusInverse.Periodic f) (hB : 0 ≤ B)
    (hm : MomentBudget 2 f a b B)
    (hs : RadialAlias.RadiallySupported a b f) (z : ℝ × Plane) :
    TransportPrimitive.totalIntegral M (vector d) f z =
      ∑' k : Frequency, ∫ t in a..b, translatedTerm d M f z k t := by
  have hi (k : Frequency) :
      Integrable (translatedTerm d M f z k) (volume.restrict (Ioc a b)) :=
    ((translatedTerm_continuous_finite d M hf z k).intervalIntegrable a b).1
  have hn := translatedTerm_integral_norm_summable_finite d M hab hB hf hm z
  simp_rw [intervalIntegral.integral_of_le hab] at hn
  rw [TransportPrimitive.totalIntegral_eq_radialInterval hf.continuous hs]
  calc
    _ = ∫ t in a..b, (∑' k : Frequency, translatedTerm d M f z k t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hab] at ht
      exact (translatedTerm_sum_finite d M hf hp hB hm z t ht).symm
    _ = _ := by
      simp_rw [intervalIntegral.integral_of_le hab]
      exact (integral_tsum_of_summable_integral_norm hi hn).symm

theorem oscIntegral_coeff_summable_norm_finite (d : Direction) (M : ℝ)
    {a b B : ℝ} (hab : a ≤ b)
    {f : ParametricTorusInverse.Source} (hf : ContDiff ℝ 2 f)
    (hB : 0 ≤ B) (hm : MomentBudget 2 f a b B) (z : ℝ × Plane) :
    Summable (fun k : Frequency =>
      ‖oscIntegral a b (omega * (M : ℂ) * (symbol d k : ℂ))
        (fun t => ParametricTorusInverse.coefficient f t k)‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _
    (translatedTerm_integral_norm_summable_finite d M hab hB hf hm z)
  intro k
  have h := intervalIntegral.norm_integral_le_integral_norm
    (μ := volume) (f := translatedTerm d M f z k) hab
  rw [translatedTerm_integral, norm_mul, norm_mode, one_mul] at h
  exact h

theorem totalIntegral_norm_le_of_finite_osc_sums_finite (d : Direction) (M : ℝ)
    {a b K B : ℝ} (hab : a ≤ b) (hK : 0 ≤ K)
    {f : ParametricTorusInverse.Source} (hf : ContDiff ℝ 2 f)
    (hp : ParametricTorusInverse.Periodic f) (hB : 0 ≤ B)
    (hm : MomentBudget 2 f a b B)
    (hs : RadialAlias.RadiallySupported a b f)
    (hmean : ParametricTorusInverse.ZeroMean f)
    (hfinite : ∀ s : Finset Frequency, (∀ k ∈ s, k ≠ 0) →
      ∑ k ∈ s, ‖oscIntegral a b (omega * (M : ℂ) * (symbol d k : ℂ))
        (fun t => ParametricTorusInverse.coefficient f t k)‖ ≤ K)
    (z : ℝ × Plane) :
    ‖TransportPrimitive.totalIntegral M (vector d) f z‖ ≤ K := by
  classical
  let A : Frequency → ℂ := fun k =>
    oscIntegral a b (omega * (M : ℂ) * (symbol d k : ℂ))
      (fun t => ParametricTorusInverse.coefficient f t k)
  have hz : A 0 = 0 := by
    have he : ∀ t : ℝ, ParametricTorusInverse.coefficient f t 0 = 0 := hmean
    simp [A, oscIntegral, he]
  have hall (s : Finset Frequency) : ∑ k ∈ s, ‖A k‖ ≤ K := by
    have he : ∑ k ∈ s, ‖A k‖ = ∑ k ∈ s.filter (fun k => k ≠ 0), ‖A k‖ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k hk
      by_cases h : k = 0
      · simp [h, hz]
      · simp [h]
    rw [he]
    exact hfinite _ (fun k hk => (Finset.mem_filter.mp hk).2)
  have hsum : Summable (fun k => ‖A k‖) :=
    oscIntegral_coeff_summable_norm_finite d M hab hf hB hm z
  have hsums : ∑' k : Frequency, ‖A k‖ ≤ K :=
    tsum_le_of_sum_le' hK hall
  rw [totalIntegral_eq_tsum_translatedTerm_finite d M hab hf hp hB hm hs z]
  simp_rw [translatedTerm_integral]
  have hn : Summable (fun k : Frequency =>
      ‖mode k (z.2 - (M * z.1) • vector d) * A k‖) := by
    simpa only [norm_mul, norm_mode, one_mul] using hsum
  change ‖∑' k : Frequency, mode k (z.2 - (M * z.1) • vector d) * A k‖ ≤ K
  exact (norm_tsum_le_tsum_norm hn).trans (by simpa only [norm_mul, norm_mode, one_mul] using hsums)

open NavierStokes.JetBounds in
/-- The actual scalar endpoint under exactly 2p joint source derivatives. -/
theorem totalIntegral_endpoint_zero_finite (d : Direction) {a b : ℝ}
    (hab : a ≤ b) (p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : ParametricTorusInverse.Source),
      ContDiff ℝ ((2 * p : ℕ) : ℕ∞) f → ParametricTorusInverse.Periodic f →
      ParametricTorusInverse.ZeroMean f → RadialAlias.RadiallySupported a b f →
      ∀ C : ℝ, 0 ≤ C → FiniteJetBound (2 * p) f (Prod.fst ⁻¹' Icc a b) C →
      ∀ M : ℝ, M ≠ 0 → ∀ z : ℝ × Plane,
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
      exact ProofAudit.EndpointFiniteMixed.momentBudget_of_finiteJets_finite _ hf hp hC h
    have hf2nat : ContDiff ℝ ((2 : ℕ) : ℕ∞) f :=
      hf.of_le (by exact_mod_cast (show 2 ≤ 2 * (p + 1) by omega))
    have hf2 : ContDiff ℝ 2 f := by simpa using hf2nat
    have hreg : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) f := by
      rw [hre]
      exact hf
    have hmom2 : MomentBudget 2 f a b B := by
      intro q j hq
      exact hmom q j (by omega)
    have hpow : (H ^ (r + 1))⁻¹ = |M|⁻¹ ^ (p + 1) := by
      rw [hre, pow_mul, ← hscale, inv_pow]
    apply totalIntegral_norm_le_of_finite_osc_sums_finite d M hab
      (show 0 ≤ K * C * |M|⁻¹ ^ (p + 1) by positivity) hf2 hp hB hmom2 hs hm _ z
    intro s hz
    have hh := ProofAudit.EndpointFiniteScalar.finite_oscCoeff_endpoint_finite d M H hab hH hM hscale hB r hreg hs hr hmom s hz
    change ∑ k ∈ s, ‖oscCoeff d M a b f k‖ ≤ K * C * |M|⁻¹ ^ (p + 1)
    rw [hpow] at hh
    exact hh.trans_eq (by dsimp [K, B, L]; ring)

end ProofAudit.FiniteReconstructionBridge

#print axioms ProofAudit.FiniteReconstructionBridge.absolute_coeff_sum_le
#print axioms ProofAudit.FiniteReconstructionBridge.coefficient_norm_summable_finite
#print axioms ProofAudit.FiniteReconstructionBridge.translatedTerm_integral_norm_summable_finite
#print axioms ProofAudit.FiniteReconstructionBridge.torusSeries_coefficient_of_norm_summable
#print axioms ProofAudit.FiniteReconstructionBridge.series_coefficient_of_norm_summable
#print axioms ProofAudit.FiniteReconstructionBridge.translatedTerm_sum_finite
#print axioms ProofAudit.FiniteReconstructionBridge.translatedTerm_continuous_finite
#print axioms ProofAudit.FiniteReconstructionBridge.totalIntegral_eq_tsum_translatedTerm_finite
#print axioms ProofAudit.FiniteReconstructionBridge.oscIntegral_coeff_summable_norm_finite
#print axioms ProofAudit.FiniteReconstructionBridge.totalIntegral_norm_le_of_finite_osc_sums_finite
#print axioms ProofAudit.FiniteReconstructionBridge.totalIntegral_endpoint_zero_finite
