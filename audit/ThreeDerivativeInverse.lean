import NavierStokes.SmoothFamilyTorusInverse
import Mathlib.Analysis.Real.Sqrt

/-!
# NS-002: quadratic Fourier control (Stage III)

Candidate, not yet compiler-certified. This module changes no upstream
definition and contains no admitted proof. The first theorem is the generic
weighted Cauchy-Schwarz step. The second transports Mathlib's genuine
Parseval identity to the repository's pair-indexed torus coefficients.
The remaining bridge to arbitrary periodic plane slices and joint jets is
described in CADERNO.md, section 10.
-/

noncomputable section

namespace ProofAudit.ThreeDerivativeInverse

open MeasureTheory Set NavierStokes.TorusInverse
open NavierStokes.SmoothFourierData
open scoped BigOperators Topology ContDiff

-- Match the local normalized measure used by Mathlib's AddCircleMulti.
-- The default AddCircle.measureSpace is not definitionally the same.
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- A uniform quadratic bound on finite sets buys two derivatives of
absolute Fourier summability, instead of the previous three or four.
The quartic lattice majorant was already proved upstream. -/
theorem coefficient_seminorm_le_of_square_bound
    (a : Frequency → ℂ) (p : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ s : Finset Frequency,
      ∑ k ∈ s, (weight k ^ (p + 2) * ‖a k‖) ^ 2 ≤ A ^ 2) :
    coeffSeminorm p a ≤
      A * Real.sqrt (∑' k : Frequency, (weight k ^ 4)⁻¹) := by
  unfold coeffSeminorm
  refine tsum_le_of_sum_le' (mul_nonneg hA (Real.sqrt_nonneg _)) ?_
  intro s
  let u : Frequency → ℝ := fun k => weight k ^ (p + 2) * ‖a k‖
  let v : Frequency → ℝ := fun k => (weight k ^ 2)⁻¹
  have huv (k : Frequency) : u k * v k = weight k ^ p * ‖a k‖ := by
    dsimp [u, v]
    rw [pow_add]
    field_simp [ne_of_gt (weight_pos k)]
  have hv (k : Frequency) : v k ^ 2 = (weight k ^ 4)⁻¹ := by
    dsimp [v]
    rw [inv_pow, ← pow_mul]
  have hvsum : ∑ k ∈ s, v k ^ 2 ≤ ∑' k : Frequency, (weight k ^ 4)⁻¹ := by
    simp_rw [hv]
    exact summable_weight_inv_four.sum_le_tsum s
      (fun k _ => inv_nonneg.mpr (pow_nonneg (weight_pos k).le _))
  calc
    ∑ k ∈ s, weight k ^ p * ‖a k‖ = ∑ k ∈ s, u k * v k := by
      exact Finset.sum_congr rfl (fun k _ => (huv k).symm)
    _ ≤ Real.sqrt (∑ k ∈ s, u k ^ 2) *
        Real.sqrt (∑ k ∈ s, v k ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt s u v
    _ ≤ Real.sqrt (A ^ 2) *
        Real.sqrt (∑' k : Frequency, (weight k ^ 4)⁻¹) :=
      mul_le_mul (Real.sqrt_le_sqrt (h s)) (Real.sqrt_le_sqrt hvsum)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_sq hA]

/-- Parseval for the actual pair-indexed torus coefficients, via the
native Mathlib torus. This is not a hypothesis on a formal sequence. -/
theorem torus_coefficient_squares_hasSum (f : C(Torus, ℂ)) :
    HasSum (fun k : Frequency => ‖torusCoefficient f k‖ ^ 2)
      (∫ z : UnitAddTorus (Fin 2), ‖nativeFunction f z‖ ^ 2) := by
  let g := nativeFunction f
  have h := UnitAddTorus.hasSum_sq_mFourierCoeff (d := Fin 2) (g.toLp 2 volume ℂ)
  have hi : (∫ z : UnitAddTorus (Fin 2), ‖(g.toLp 2 volume ℂ) z‖ ^ 2) =
      ∫ z : UnitAddTorus (Fin 2), ‖g z‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) volume g] with z hz
    rw [hz]
  rw [hi] at h
  simp_rw [UnitAddTorus.mFourierCoeff_toLp, g, native_coefficient_eq] at h
  exact (finTwoArrowEquiv ℤ).hasSum_iff.mp h

/-- Bessel's finite-subset inequality with the actual uniform bound on
the function. Normalized Haar measure has total mass one. -/
theorem torus_coefficient_square_sum_le (f : C(Torus, ℂ)) {C : ℝ}
    (h : ∀ z, ‖f z‖ ≤ C) (s : Finset Frequency) :
    ∑ k ∈ s, ‖torusCoefficient f k‖ ^ 2 ≤ C ^ 2 := by
  have hs := torus_coefficient_squares_hasSum f
  have hi : Integrable (fun z : UnitAddTorus (Fin 2) =>
      ‖nativeFunction f z‖ ^ 2) :=
    (by fun_prop : Continuous (fun z : UnitAddTorus (Fin 2) =>
      ‖nativeFunction f z‖ ^ 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  calc
    ∑ k ∈ s, ‖torusCoefficient f k‖ ^ 2 ≤
        ∑' k : Frequency, ‖torusCoefficient f k‖ ^ 2 :=
      hs.summable.sum_le_tsum s (fun k _ => sq_nonneg _)
    _ = ∫ z : UnitAddTorus (Fin 2), ‖nativeFunction f z‖ ^ 2 := hs.tsum_eq
    _ ≤ ∫ _ : UnitAddTorus (Fin 2), C ^ 2 := by
      apply integral_mono hi (integrable_const _)
      intro z
      exact pow_le_pow_left₀ (norm_nonneg _) (h (z 0, z 1)) 2
    _ = _ := by simp [Measure.real]

#print axioms coefficient_seminorm_le_of_square_bound
#print axioms torus_coefficient_squares_hasSum
#print axioms torus_coefficient_square_sum_le

end ProofAudit.ThreeDerivativeInverse
