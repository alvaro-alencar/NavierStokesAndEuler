import audit.TwoDerivativeInverse
import audit.SeparatedReciprocalSum

/-! Candidate: instantiate arithmetic separation for the existing directional
symbols, sum the dyadic shells on arbitrary finite sets, then apply the
certified quadratic Fourier moment. No new hypothesis or axiom. The full
mixed-jet theorem remains a separate target. -/

noncomputable section

namespace ProofAudit.TwoDerivativeBall

open NavierStokes.TorusInverse
open ProofAudit.TwoDerivativeInverse ProofAudit.SeparatedReciprocalSum
open scoped BigOperators

private theorem abs_ge_inv_of_reciprocal_le {x R : ℝ} (hx : x ≠ 0)
    (hR : 0 < R) (h : |1 / x| ≤ R) : R⁻¹ ≤ |x| := by
  rw [abs_div, abs_one] at h
  have h' := (div_le_iff₀ (abs_pos.mpr hx)).mp h
  rw [← one_div]
  exact (div_le_iff₀ hR).2 (by simpa only [mul_comm] using h')

theorem ball_reciprocal_sq_bound (d : Direction) (s : Finset Frequency)
    {R : ℝ} (hR : 0 < R) (hz : ∀ k ∈ s, k ≠ 0)
    (hw : ∀ k ∈ s, weight k ≤ R) :
    ∑ k ∈ s, (symbol d k ^ 2)⁻¹ ≤
      (12 * R) ^ 2 * (2 * pSeriesConstant) := by
  have h := scaled_separated_sum_bound s (symbol d)
    (δ := (12 * R)⁻¹) (by positivity)
    (by
      intro k hk
      apply abs_ge_inv_of_reciprocal_le (symbol_ne_zero d (hz k hk)) (by positivity)
      exact (reciprocal_symbol_bound d (hz k hk)).trans (by linarith [hw k hk]))
    (by
      intro k hk l hl hkl
      have hn : symbol d k - symbol d l ≠ 0 := by
        rw [← symbol_sub]
        exact symbol_ne_zero d (sub_ne_zero.mpr hkl)
      apply abs_ge_inv_of_reciprocal_le hn (by positivity)
      exact (reciprocal_symbol_difference_le d hkl).trans
        (by linarith [hw k hk, hw l hl]))
  simpa only [inv_pow, inv_inv] using h

private theorem pSeriesConstant_nonneg : 0 ≤ pSeriesConstant := by
  unfold pSeriesConstant
  exact tsum_nonneg (fun _ => by positivity)

def shellConstant : ℝ := 1152 * pSeriesConstant

theorem shell_weighted_sq_bound (d : Direction) (s : Finset Frequency)
    {R : ℝ} (hR : 0 < R) (hz : ∀ k ∈ s, k ≠ 0)
    (hlo : ∀ k ∈ s, R ≤ weight k) (hhi : ∀ k ∈ s, weight k ≤ 2 * R) :
    ∑ k ∈ s, (symbol d k ^ 2)⁻¹ * (weight k ^ 4)⁻¹ ≤
      shellConstant * (R ^ 2)⁻¹ := by
  calc
    _ ≤ ∑ k ∈ s, (symbol d k ^ 2)⁻¹ * (R ^ 4)⁻¹ := by
      apply Finset.sum_le_sum
      intro k hk
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact inv_anti₀ (pow_pos hR 4) (pow_le_pow_left₀ hR.le (hlo k hk) 4)
    _ = (∑ k ∈ s, (symbol d k ^ 2)⁻¹) * (R ^ 4)⁻¹ := by
      rw [Finset.sum_mul]
    _ ≤ (12 * (2 * R)) ^ 2 * (2 * pSeriesConstant) * (R ^ 4)⁻¹ :=
      mul_le_mul_of_nonneg_right
        (ball_reciprocal_sq_bound d s (by positivity) hz hhi) (by positivity)
    _ = shellConstant * (R ^ 2)⁻¹ := by
      unfold shellConstant
      field_simp [ne_of_gt hR]
      ring

private theorem shellConstant_nonneg : 0 ≤ shellConstant :=
  mul_nonneg (by norm_num) pSeriesConstant_nonneg

private theorem weight_ge_one (k : Frequency) : 1 ≤ weight k := by
  unfold weight
  linarith [abs_nonneg (k.1 : ℝ), abs_nonneg (k.2 : ℝ)]

/-- Explicit geometric budget, independent of the size of a finite set.
The split at 2^n avoids needing a floor or logarithm of the weight. -/
theorem dyadic_weighted_sq_bound (d : Direction) (n : ℕ) (s : Finset Frequency)
    (hz : ∀ k ∈ s, k ≠ 0) (hw : ∀ k ∈ s, weight k ≤ (2 : ℝ) ^ n) :
    ∑ k ∈ s, (symbol d k ^ 2)⁻¹ * (weight k ^ 4)⁻¹ ≤
      shellConstant * (3 - 2 * (1 / 4 : ℝ) ^ n) := by
  classical
  induction n generalizing s with
  | zero =>
    have h := shell_weighted_sq_bound d s (R := 1) (by norm_num) hz
      (fun k _ => weight_ge_one k)
      (fun k hk => by
        have h' := hw k hk
        norm_num at h' ⊢
        linarith)
    norm_num at h ⊢
    exact h
  | succ n ih =>
    let r : ℝ := (2 : ℝ) ^ n
    let low := s.filter (fun k => weight k ≤ r)
    let high := s.filter (fun k => ¬ weight k ≤ r)
    have hlow := ih low
      (fun k hk => hz k (Finset.mem_filter.mp hk).1)
      (fun k hk => (Finset.mem_filter.mp hk).2)
    have hhigh := shell_weighted_sq_bound d high (R := r)
      (by dsimp [r]; positivity)
      (fun k hk => hz k (Finset.mem_filter.mp hk).1)
      (fun k hk => (lt_of_not_ge (Finset.mem_filter.mp hk).2).le)
      (fun k hk => by
        have h := hw k (Finset.mem_filter.mp hk).1
        dsimp [r]
        rw [pow_succ] at h
        simpa only [mul_comm] using h)
    have hr : (r ^ 2)⁻¹ = (1 / 4 : ℝ) ^ n := by
      dsimp [r]
      rw [← pow_mul, Nat.mul_comm n 2, pow_mul, ← inv_pow]
      norm_num
    rw [hr] at hhigh
    have hs :
        (∑ k ∈ low, (symbol d k ^ 2)⁻¹ * (weight k ^ 4)⁻¹) +
        (∑ k ∈ high, (symbol d k ^ 2)⁻¹ * (weight k ^ 4)⁻¹) =
        ∑ k ∈ s, (symbol d k ^ 2)⁻¹ * (weight k ^ 4)⁻¹ := by
      exact Finset.sum_filter_add_sum_filter_not s (fun k => weight k ≤ r)
        (fun k : Frequency => (symbol d k ^ 2)⁻¹ * (weight k ^ 4)⁻¹)
    rw [← hs, pow_succ]
    have hq : 0 ≤ (1 / 4 : ℝ) ^ n := by positivity
    nlinarith [mul_nonneg shellConstant_nonneg hq]

theorem finite_weighted_sq_bound (d : Direction) (s : Finset Frequency)
    (hz : ∀ k ∈ s, k ≠ 0) :
    ∑ k ∈ s, (symbol d k ^ 2)⁻¹ * (weight k ^ 4)⁻¹ ≤ 3 * shellConstant := by
  have hpow (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.cast_succ, pow_succ]
      have h : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      linarith
  obtain ⟨n, hn⟩ := exists_nat_ge (∑ k ∈ s, weight k)
  have hw (k : Frequency) (hk : k ∈ s) : weight k ≤ (2 : ℝ) ^ n :=
    (Finset.single_le_sum (fun j _ => (weight_pos j).le) hk).trans (hn.trans (hpow n))
  have h := dyadic_weighted_sq_bound d n s hz hw
  have hq : 0 ≤ (1 / 4 : ℝ) ^ n := by positivity
  exact h.trans (by nlinarith [mul_nonneg shellConstant_nonneg hq])

/-- The actual complex multiplier, including its zero mode. -/
theorem finite_multiplier_square_bound (d : Direction) (s : Finset Frequency) :
    ∑ k ∈ s, (‖multiplier d k‖ * (weight k ^ 2)⁻¹) ^ 2 ≤
      ‖omega⁻¹‖ ^ 2 * (3 * shellConstant) := by
  classical
  let t := s.filter (fun k => k ≠ 0)
  have hz (k : Frequency) (hk : k ∈ t) : k ≠ 0 := (Finset.mem_filter.mp hk).2
  have hs :
      (∑ k ∈ s, (‖multiplier d k‖ * (weight k ^ 2)⁻¹) ^ 2) =
      ∑ k ∈ t, (‖multiplier d k‖ * (weight k ^ 2)⁻¹) ^ 2 := by
    dsimp [t]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k = 0
    · subst k
      simp [multiplier]
    · simp [hk]
  have he (k : Frequency) :
      (‖multiplier d k‖ * (weight k ^ 2)⁻¹) ^ 2 =
        ‖omega⁻¹‖ ^ 2 * ((symbol d k ^ 2)⁻¹ * (weight k ^ 4)⁻¹) := by
    have hm : ‖multiplier d k‖ = ‖omega⁻¹‖ * |1 / symbol d k| := by
      simp [multiplier, Complex.norm_real, Real.norm_eq_abs,
        abs_inv, one_div, mul_inv_rev, mul_comm]
    rw [hm, mul_pow, mul_pow, sq_abs, one_div]
    simp only [inv_pow, ← pow_mul]
    ring
  rw [hs]
  simp_rw [he]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (finite_weighted_sq_bound d t hz) (sq_nonneg _)

open NavierStokes.SmoothFourierData NavierStokes.QuadraticFourierData
open Set
open scoped ContDiff

/-- Candidate scalar two-derivative coefficient bound with the original
smooth periodic source and actual directional inverse. -/
theorem inverse_coefficient_seminorm_two (d : Direction) {f : Plane → ℂ}
    (hf : ContDiff ℝ ∞ f) (hp : UnitPeriodic f) (p : ℕ) {C : ℝ}
    (hzero : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ‖f (x, y)‖ ≤ C)
    (hfirst : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      ‖xJet (p + 2) f (x, y)‖ ≤ C)
    (hsecond : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      ‖xJet (p + 2) (swapFunction f) (x, y)‖ ≤ C) :
    coeffSeminorm p (inverseCoeff d (coefficient f)) ≤
      (2 * (3 : ℝ) ^ (p + 2) * C) * Real.sqrt (‖omega⁻¹‖ ^ 2 * (3 * shellConstant)) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hzero 0 (by norm_num) 0 (by norm_num))
  have hB : 0 ≤ ‖omega⁻¹‖ ^ 2 * (3 * shellConstant) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) shellConstant_nonneg)
  unfold inverseCoeff
  apply coefficient_multiplier_seminorm_le_of_square_bounds (coefficient f) (multiplier d) p
    (by positivity) (Real.sqrt_nonneg _)
  · exact coefficient_square_moment_bound hf hp (p + 2) hzero hfirst hsecond
  · intro s
    rw [Real.sq_sqrt hB]
    exact finite_multiplier_square_bound d s

#print axioms ball_reciprocal_sq_bound
#print axioms shell_weighted_sq_bound
#print axioms dyadic_weighted_sq_bound
#print axioms finite_weighted_sq_bound
#print axioms finite_multiplier_square_bound
#print axioms inverse_coefficient_seminorm_two

end ProofAudit.TwoDerivativeBall
