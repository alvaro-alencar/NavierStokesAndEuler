import NavierStokes.QuadraticFourierData

/-! First isolated formalization step for the two-derivative inverse.
    These declarations do not yet prove the arithmetic summability
    of the actual inverse multiplier or the final mixed-jet estimate. -/

noncomputable section

namespace ProofAudit.TwoDerivativeInverse

open NavierStokes.TorusInverse
open scoped BigOperators

theorem symbol_sub (d : Direction) (k l : Frequency) :
    symbol d (k - l) = symbol d k - symbol d l := by
  simp [symbol_formula] <;> ring

theorem weight_sub_le (k l : Frequency) :
    weight (k - l) ≤ weight k + weight l := by
  have hx : |(k.1 : ℝ) - (l.1 : ℝ)| ≤ |(k.1 : ℝ)| + |(l.1 : ℝ)| := by
    simpa only [sub_eq_add_neg, abs_neg] using
      abs_add_le (k.1 : ℝ) (-(l.1 : ℝ))
  have hy : |(k.2 : ℝ) - (l.2 : ℝ)| ≤ |(k.2 : ℝ)| + |(l.2 : ℝ)| := by
    simpa only [sub_eq_add_neg, abs_neg] using
      abs_add_le (k.2 : ℝ) (-(l.2 : ℝ))
  change 1 + |((k.1 - l.1 : ℤ) : ℝ)| + |((k.2 - l.2 : ℤ) : ℝ)| ≤
    (1 + |(k.1 : ℝ)| + |(k.2 : ℝ)|) +
      (1 + |(l.1 : ℝ)| + |(l.2 : ℝ)|)
  push_cast
  linarith

/-- The existing Diophantine estimate controls differences of distinct
    symbols in a finite frequency ball, without new assumptions. -/
theorem reciprocal_symbol_difference_le (d : Direction) {k l : Frequency}
    (hkl : k ≠ l) :
    |1 / (symbol d k - symbol d l)| ≤ 6 * (weight k + weight l) := by
  have hn : k - l ≠ 0 := sub_ne_zero.mpr hkl
  rw [← symbol_sub]
  exact (reciprocal_symbol_bound d hn).trans
    (mul_le_mul_of_nonneg_left (weight_sub_le k l) (by norm_num))

/-- Abstract quadratic bridge. To apply it to an actual directional
    inverse, the multiplier's second square bound remains to be proved. -/
theorem coefficient_multiplier_seminorm_le_of_square_bounds
    (a m : Frequency → ℂ) (p : ℕ) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ s : Finset Frequency,
      ∑ k ∈ s, (weight k ^ (p + 2) * ‖a k‖) ^ 2 ≤ A ^ 2)
    (hm : ∀ s : Finset Frequency,
      ∑ k ∈ s, (‖m k‖ * (weight k ^ 2)⁻¹) ^ 2 ≤ B ^ 2) :
    coeffSeminorm p (fun k => m k * a k) ≤ A * B := by
  unfold coeffSeminorm
  refine tsum_le_of_sum_le' (mul_nonneg hA hB) ?_
  intro s
  let u : Frequency → ℝ := fun k => weight k ^ (p + 2) * ‖a k‖
  let v : Frequency → ℝ := fun k => ‖m k‖ * (weight k ^ 2)⁻¹
  have huv (k : Frequency) :
      u k * v k = weight k ^ p * ‖m k * a k‖ := by
    dsimp [u, v]
    rw [norm_mul, pow_add]
    field_simp [ne_of_gt (weight_pos k)] <;> ring
  calc
    ∑ k ∈ s, weight k ^ p * ‖m k * a k‖ = ∑ k ∈ s, u k * v k :=
      Finset.sum_congr rfl (fun k _ => (huv k).symm)
    _ ≤ Real.sqrt (∑ k ∈ s, u k ^ 2) *
        Real.sqrt (∑ k ∈ s, v k ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt s u v
    _ ≤ Real.sqrt (A ^ 2) * Real.sqrt (B ^ 2) :=
      mul_le_mul (Real.sqrt_le_sqrt (ha s)) (Real.sqrt_le_sqrt (hm s))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = A * B := by rw [Real.sqrt_sq hA, Real.sqrt_sq hB]

#print axioms symbol_sub
#print axioms weight_sub_le
#print axioms reciprocal_symbol_difference_le
#print axioms coefficient_multiplier_seminorm_le_of_square_bounds

end ProofAudit.TwoDerivativeInverse
