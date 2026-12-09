import NavierStokes.SmoothFamilyTorusInverse

/-!
# NS-001 — Candidate for a four-derivative directional inverse estimate

This file is deliberately outside the upstream library globs. It is an
uncompiled candidate, not a certified proof. The original lemmas are untouched.
The shell-count argument in the research notebook has an equivalent product
majorant that uses two one-dimensional p-series with exponent 3/2.
Run: lake env lean audit/WeightInvThree.lean
-/

noncomputable section

namespace ProofAudit.WeightInvThree

open Set NavierStokes.TorusInverse
open scoped BigOperators Topology ContDiff

theorem summable_integer_weight_inv_three_halves :
    Summable (fun n : ℤ => ((1 + |(n : ℝ)|) ^ (3 / 2 : ℝ))⁻¹) := by
  have hNat : Summable (fun n : ℕ => ((1 + (n : ℝ)) ^ (3 / 2 : ℝ))⁻¹) := by
    have h := (Real.summable_one_div_nat_add_rpow 1 (3 / 2)).2 (by norm_num)
    apply h.congr
    intro n
    rw [abs_of_nonneg (by positivity)]
    simp only [one_div, add_comm]
  apply Summable.of_nat_of_neg
  · simpa only [Int.cast_natCast, Nat.abs_cast] using hNat
  · simpa only [Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast] using hNat

theorem weight_inv_three_le_product (k : Frequency) :
    (weight k ^ 3)⁻¹ ≤
      ((1 + |(k.1 : ℝ)|) ^ (3 / 2 : ℝ))⁻¹ *
      ((1 + |(k.2 : ℝ)|) ^ (3 / 2 : ℝ))⁻¹ := by
  let a : ℝ := 1 + |(k.1 : ℝ)|
  let b : ℝ := 1 + |(k.2 : ℝ)|
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hw := weight_pos k
  have haw : a ≤ weight k := by dsimp [a, weight]; linarith [abs_nonneg (k.2 : ℝ)]
  have hbw : b ≤ weight k := by dsimp [b, weight]; linarith [abs_nonneg (k.1 : ℝ)]
  have hab : a * b ≤ weight k ^ 2 := by
    simpa only [pow_two] using mul_le_mul haw hbw hb.le hw.le
  have hpow := Real.rpow_le_rpow (mul_nonneg ha.le hb.le) hab
    (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have hw3 : (weight k ^ 2) ^ (3 / 2 : ℝ) = weight k ^ (3 : ℕ) := by
    calc
      _ = weight k ^ ((2 : ℝ) * (3 / 2)) := by
        simpa only [Nat.cast_ofNat] using
          (Real.rpow_natCast_mul hw.le 2 (3 / 2)).symm
      _ = weight k ^ (3 : ℝ) := by norm_num
      _ = _ := by simpa only [Nat.cast_ofNat] using Real.rpow_natCast (weight k) 3
  rw [Real.mul_rpow ha.le hb.le, hw3] at hpow
  have h := one_div_le_one_div_of_le
    (mul_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hb _)) hpow
  change (weight k ^ 3)⁻¹ ≤ (a ^ (3 / 2 : ℝ))⁻¹ * (b ^ (3 / 2 : ℝ))⁻¹
  simpa only [one_div, mul_inv_rev, mul_comm] using h

/-- The sharp integer lattice majorant needed for the paper's loss. -/
theorem summable_weight_inv_three :
    Summable (fun k : Frequency => (weight k ^ 3)⁻¹) := by
  have hprod := summable_integer_weight_inv_three_halves.mul_of_nonneg
    summable_integer_weight_inv_three_halves (fun n => by positivity) (fun n => by positivity)
  exact Summable.of_nonneg_of_le
    (fun k => inv_nonneg.mpr (pow_nonneg (weight_pos k).le _))
    weight_inv_three_le_product hprod

open NavierStokes.SmoothFourierData

/-- First quantitative improvement. Rapid summability comes from the original
theorem; only this finite-derivative estimate uses the sharper majorant. -/
theorem coefficient_seminorm_bound_three {f : Plane → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : UnitPeriodic f) (p : ℕ) {C : ℝ}
    (hzero : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ‖f (x, y)‖ ≤ C)
    (hfirst : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      ‖xJet (p + 3) f (x, y)‖ ≤ C)
    (hsecond : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      ‖xJet (p + 3) (swapFunction f) (x, y)‖ ≤ C) :
    coeffSeminorm p (coefficient f) ≤
      (3 ^ (p + 3) * C) * ∑' k : Frequency, (weight k ^ 3)⁻¹ := by
  have hb (k : Frequency) : weight k ^ p * ‖coefficient f k‖ ≤
      (3 ^ (p + 3) * C) * (weight k ^ 3)⁻¹ := by
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos (weight_pos k) 3)).mpr
    calc
      (weight k ^ p * ‖coefficient f k‖) * weight k ^ 3 =
          weight k ^ (p + 3) * ‖coefficient f k‖ := by rw [pow_add]; ring
      _ ≤ 3 ^ (p + 3) * C :=
        coefficient_polynomial_bound hf hp (p + 3) hzero hfirst hsecond k
  have h := (rapid_coefficient hf hp p).tsum_le_tsum hb
    (summable_weight_inv_three.mul_left (3 ^ (p + 3) * C))
  simpa only [coeffSeminorm, tsum_mul_left] using h

#print axioms summable_weight_inv_three
#print axioms coefficient_seminorm_bound_three

end ProofAudit.WeightInvThree
