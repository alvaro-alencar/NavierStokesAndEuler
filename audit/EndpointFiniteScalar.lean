import audit.EndpointScalar
import audit.EndpointFiniteCoefficient

/-!
# Scalar endpoint sums with finite source regularity

The actual mixed Fourier moment budget is unchanged. Here the low-ball and
dyadic high-shell estimates require only C^(r+1), not C-infinity, in addition
to that budget. Deriving the mixed moment budget from finite joint jets and
reconstructing the actual integral under finite regularity remain separate.
-/

noncomputable section
namespace ProofAudit.EndpointFiniteScalar
open NavierStokes NavierStokes.TorusInverse
open ProofAudit.EndpointOscillatory ProofAudit.EndpointDyadic
open ProofAudit.EndpointScalar ProofAudit.EndpointFiniteCoefficient
open Set MeasureTheory
open scoped ContDiff Interval BigOperators

/-- Radial jet consumes exactly q derivatives. -/
theorem parameterJet_contDiff_finite (q n : ℕ) {f : ParametricTorusInverse.Source}
    (hf : ContDiff ℝ ((n + q : ℕ) : ℕ∞) f) :
    ContDiff ℝ (n : ℕ∞) (ParametricTorusInverse.parameterJet q f) := by
  induction q generalizing f with
  | zero => simpa [ParametricTorusInverse.parameterJet] using hf
  | succ q ih =>
    have hpartial : ContDiff ℝ ((n + q : ℕ) : ℕ∞) (ParametricTorusInverse.parameterPartial f) :=
      parameterPartial_finite (n + q) (by simpa [Nat.add_assoc, add_assoc] using hf)
    change ContDiff ℝ (n : ℕ∞)
      (ParametricTorusInverse.parameterJet q (ParametricTorusInverse.parameterPartial f))
    exact ih hpartial

theorem finite_coefficient_oscIntegral_norm_le_finite (d : Direction) (M : ℝ)
    {a b C : ℝ} (hab : a ≤ b) {f : ParametricTorusInverse.Source}
    (q : ℕ) (hf : ContDiff ℝ (q : ℕ∞) f) (hs : RadialAlias.RadiallySupported a b f)
    (hM : M ≠ 0) (s : Finset Frequency) (hz : ∀ k ∈ s, k ≠ 0)
    (hbound : ∀ t ∈ Icc a b,
      ∑ k ∈ s, (|symbol d k|⁻¹) ^ q *
        ‖ParametricTorusInverse.coefficient (ParametricTorusInverse.parameterJet q f) t k‖ ≤ C) :
    ∑ k ∈ s, ‖oscIntegral a b (omega * (M : ℂ) * (symbol d k : ℂ))
      (fun t => ParametricTorusInverse.coefficient f t k)‖ ≤
      (‖omega⁻¹‖ * |M|⁻¹) ^ q * (C * (b - a)) := by
  let g : Frequency → ℝ → ℂ := fun k t =>
    ParametricTorusInverse.coefficient (ParametricTorusInverse.parameterJet q f) t k
  have hg (k : Frequency) (_ : k ∈ s) : Continuous (g k) :=
    (coefficient_finite 0 (parameterJet_contDiff_finite q 0 (by simpa using hf)) k).continuous
  have h := finite_weighted_integral_norm_le hab s (fun k => (|symbol d k|⁻¹) ^ q) g hg hbound
  calc
    _ ≤ ∑ k ∈ s, (‖omega⁻¹‖ * |M|⁻¹ * |symbol d k|⁻¹) ^ q *
        (∫ t in a..b, ‖g k t‖) :=
      Finset.sum_le_sum (fun k hk => coefficient_oscIntegral_sourceJet_norm_le_finite d k M hab q hf hs (hz k hk) hM)
    _ = (‖omega⁻¹‖ * |M|⁻¹) ^ q *
        ∑ k ∈ s, (|symbol d k|⁻¹) ^ q * (∫ t in a..b, ‖g k t‖) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

/-- The same low-ball and high-shell assembly, using the finite coefficient IBP. -/
theorem low_ball_integral_bound_finite (d : Direction) (M H : ℝ)
    {a b B : ℝ} (hab : a ≤ b) (hH : 0 < H)
    (hM : M ≠ 0) (hscale : |M| = H ^ 2) (hB : 0 ≤ B)
    {f : ParametricTorusInverse.Source} (r : ℕ) (hf : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) f)
    (hs : RadialAlias.RadiallySupported a b f)
    (hmom : MomentBudget (r + 1) f a b B)
    (s : Finset Frequency) (hz : ∀ k ∈ s, k ≠ 0)
    (hw : ∀ k ∈ s, weight k ≤ H) :
    ∑ k ∈ s, ‖oscCoeff d M a b f k‖ ≤
      lowConstant r * B * (b - a) * (H ^ (r + 1))⁻¹ := by
  let Q : ℝ := 2 * NavierStokes.TwoDerivative.SeparatedReciprocalSum.pSeriesConstant
  have hroot : Real.sqrt (((6 * H) ^ r) ^ 2 * ((12 * H) ^ 2 * Q)) =
      (12 * (6 : ℝ) ^ r * Real.sqrt Q) * H ^ (r + 1) := by
    rw [Real.sqrt_mul (sq_nonneg ((6 * H) ^ r)),
      Real.sqrt_sq (show 0 ≤ (6 * H) ^ r by positivity),
      Real.sqrt_mul (sq_nonneg (12 * H)),
      Real.sqrt_sq (show 0 ≤ 12 * H by positivity), mul_pow, pow_succ H r]
    ring
  have hpoint (t : ℝ) (ht : t ∈ Icc a b) :
      ∑ k ∈ s, |symbol d k|⁻¹ ^ (r + 1) *
        ‖ParametricTorusInverse.coefficient (ParametricTorusInverse.parameterJet (r + 1) f) t k‖ ≤
        B * Real.sqrt (((6 * H) ^ r) ^ 2 * ((12 * H) ^ 2 * Q)) := by
    have hm := hmom (r + 1) 0 (by omega) t ht s
    simp only [pow_zero, one_mul] at hm
    exact low_shell_coeff_bound d s _ r hH hB hz hw hm
  have hh := finite_coefficient_oscIntegral_norm_le_finite d M hab (r + 1) hf hs hM s hz hpoint
  have hpow : ((H ^ 2)⁻¹) ^ (r + 1) * H ^ (r + 1) = (H ^ (r + 1))⁻¹ := by
    rw [inv_pow, ← pow_mul, Nat.mul_comm 2 (r + 1), pow_mul]
    field_simp [ne_of_gt (pow_pos hH (r + 1))]
  calc
    _ ≤ (‖omega⁻¹‖ * |M|⁻¹) ^ (r + 1) *
        (B * Real.sqrt (((6 * H) ^ r) ^ 2 * ((12 * H) ^ 2 * Q)) * (b - a)) := hh
    _ = ‖omega⁻¹‖ ^ (r + 1) * (12 * (6 : ℝ) ^ r * Real.sqrt Q) *
        B * (b - a) * (((H ^ 2)⁻¹) ^ (r + 1) * H ^ (r + 1)) := by
      rw [hscale, hroot, mul_pow]
      ring
    _ = _ := by rw [hpow]; rfl

theorem high_shell_integral_bound_finite (d : Direction) (M H R : ℝ)
    {a b B : ℝ} (hab : a ≤ b) (hH : 0 < H) (hR : H ≤ R)
    (hM : M ≠ 0) (hscale : |M| = H ^ 2) (hB : 0 ≤ B)
    {f : ParametricTorusInverse.Source} (r : ℕ) (hf : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) f)
    (hs : RadialAlias.RadiallySupported a b f)
    (hmom : MomentBudget (r + 1) f a b B)
    (s : Finset Frequency) (hz : ∀ k ∈ s, k ≠ 0)
    (hlo : ∀ k ∈ s, R ≤ weight k) (hhi : ∀ k ∈ s, weight k ≤ 2 * R) :
    ∑ k ∈ s, ‖oscCoeff d M a b f k‖ ≤
      8 * (1 + ‖omega⁻¹‖) * B * (b - a) * H⁻¹ * (R ^ r)⁻¹ := by
  classical
  let near := s.filter (fun k => |symbol d k| ≤ R / H ^ 2)
  let far := s.filter (fun k => ¬ |symbol d k| ≤ R / H ^ 2)
  have hnpoint (t : ℝ) (ht : t ∈ Icc a b) :
      ∑ k ∈ near, |symbol d k|⁻¹ ^ 0 *
        ‖ParametricTorusInverse.coefficient (ParametricTorusInverse.parameterJet 0 f) t k‖ ≤
        8 * B * H⁻¹ * (R ^ r)⁻¹ := by
    have hm := hmom 0 (r + 1) (by omega) t ht near
    have hh := high_near_scaled d near
      (fun k => ParametricTorusInverse.coefficient (ParametricTorusInverse.parameterJet 0 f) t k)
      r hH hR hB (fun k hk => hlo k (Finset.mem_filter.mp hk).1)
      (fun k hk => hhi k (Finset.mem_filter.mp hk).1)
      (fun k hk => (Finset.mem_filter.mp hk).2) hm
    simpa only [pow_zero, one_mul] using hh
  have hn := finite_coefficient_oscIntegral_norm_le_finite d M hab 0 (hf.of_le (by simp)) hs hM near
    (fun k hk => hz k (Finset.mem_filter.mp hk).1) hnpoint
  have hnear : ∑ k ∈ near, ‖oscCoeff d M a b f k‖ ≤
      (8 * B * H⁻¹ * (R ^ r)⁻¹) * (b - a) := by
    simpa only [oscCoeff, pow_zero, one_mul] using hn
  have hRp : 0 < R := hH.trans_le hR
  have hfpoint (t : ℝ) (ht : t ∈ Icc a b) :
      ∑ k ∈ far, |symbol d k|⁻¹ ^ 1 *
        ‖ParametricTorusInverse.coefficient (ParametricTorusInverse.parameterJet 1 f) t k‖ ≤
        (B * (R ^ r)⁻¹) * (8 * H) := by
    have hm := hmom 1 r (by omega) t ht far
    have hh := far_shell_coeff_bound d far
      (fun k => ParametricTorusInverse.coefficient (ParametricTorusInverse.parameterJet 1 f) t k)
      r (hH.trans_le hR) (show 0 < R / H ^ 2 by positivity) hB
      (fun k hk => hlo k (Finset.mem_filter.mp hk).1)
      (fun k hk => hhi k (Finset.mem_filter.mp hk).1)
      (fun k hk => (lt_of_not_ge (Finset.mem_filter.mp hk).2).le) hm
    simp only [pow_one]
    exact hh.trans (mul_le_mul_of_nonneg_left (far_threshold_sqrt_le H R hH hR) (by positivity))
  have hf' := finite_coefficient_oscIntegral_norm_le_finite d M hab 1
    (hf.of_le (by exact_mod_cast (show 1 ≤ r + 1 by omega))) hs hM far
    (fun k hk => hz k (Finset.mem_filter.mp hk).1) hfpoint
  have hfar : ∑ k ∈ far, ‖oscCoeff d M a b f k‖ ≤
      ‖omega⁻¹‖ * (8 * B * H⁻¹ * (R ^ r)⁻¹) * (b - a) := by
    calc
      _ ≤ (‖omega⁻¹‖ * |M|⁻¹) * (((B * (R ^ r)⁻¹) * (8 * H)) * (b - a)) := by
        simpa only [oscCoeff, pow_one] using hf'
      _ = _ := by
        rw [hscale]
        field_simp [ne_of_gt hH]
  have hsplit : (∑ k ∈ near, ‖oscCoeff d M a b f k‖) +
      (∑ k ∈ far, ‖oscCoeff d M a b f k‖) = ∑ k ∈ s, ‖oscCoeff d M a b f k‖ :=
    Finset.sum_filter_add_sum_filter_not s (fun k => |symbol d k| ≤ R / H ^ 2)
      (fun k => ‖oscCoeff d M a b f k‖)
  rw [← hsplit]
  exact (add_le_add hnear hfar).trans_eq (by ring)

/-- Uniform finite sums of actual oscillatory integrals at the critical
scale, without a logarithmic factor. The only Fourier premise is the
explicit mixed-moment budget, supplied by actual joint jets above. -/
theorem finite_oscCoeff_endpoint_finite (d : Direction) (M H : ℝ)
    {a b B : ℝ} (hab : a ≤ b) (hH : 0 < H)
    (hM : M ≠ 0) (hscale : |M| = H ^ 2) (hB : 0 ≤ B)
    {f : ParametricTorusInverse.Source} (r : ℕ) (hf : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) f)
    (hs : RadialAlias.RadiallySupported a b f) (hr : 1 ≤ r)
    (hmom : MomentBudget (r + 1) f a b B)
    (s : Finset Frequency) (hz : ∀ k ∈ s, k ≠ 0) :
    ∑ k ∈ s, ‖oscCoeff d M a b f k‖ ≤
      (lowConstant r + 16 * (1 + ‖omega⁻¹‖)) * B * (b - a) * (H ^ (r + 1))⁻¹ := by
  let C : ℝ := 8 * (1 + ‖omega⁻¹‖) * B * (b - a) * (H ^ (r + 1))⁻¹
  let D : ℝ := lowConstant r * B * (b - a) * (H ^ (r + 1))⁻¹
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hball (t : Finset Frequency) (hzt : ∀ k ∈ t, k ≠ 0)
      (hwt : ∀ k ∈ t, weight k ≤ H) : ∑ k ∈ t, ‖oscCoeff d M a b f k‖ ≤ D :=
    low_ball_integral_bound_finite d M H hab hH hM hscale hB r hf hs hmom t hzt hwt
  have hshell (j : ℕ) (t : Finset Frequency) (hzt : ∀ k ∈ t, k ≠ 0)
      (hlo : ∀ k ∈ t, H * (2 : ℝ) ^ j < weight k)
      (hhi : ∀ k ∈ t, weight k ≤ 2 * (H * (2 : ℝ) ^ j)) :
      ∑ k ∈ t, ‖oscCoeff d M a b f k‖ ≤ C * (1 / 2 : ℝ) ^ j := by
    have hR : H ≤ H * (2 : ℝ) ^ j := by
      have hpow : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow hH.le
    have h := high_shell_integral_bound_finite d M H (H * (2 : ℝ) ^ j)
      hab hH hR hM hscale hB r hf hs hmom t hzt
      (fun k hk => (hlo k hk).le) hhi
    have hG := high_shell_geometric H ((1 + ‖omega⁻¹‖) * B * (b - a))
      hH (by positivity) j r hr
    calc
      _ ≤ 8 * (1 + ‖omega⁻¹‖) * B * (b - a) * H⁻¹ *
          ((H * (2 : ℝ) ^ j) ^ r)⁻¹ := h
      _ = 8 * ((1 + ‖omega⁻¹‖) * B * (b - a)) * H⁻¹ *
          ((H * (2 : ℝ) ^ j) ^ r)⁻¹ := by ring
      _ ≤ (8 * ((1 + ‖omega⁻¹‖) * B * (b - a)) *
          (H ^ (r + 1))⁻¹) * (1 / 2 : ℝ) ^ j := hG
      _ = _ := by dsimp [C]; ring
  have hh := all_frequency_sum_uniform (fun k => ‖oscCoeff d M a b f k‖)
    H C D hH hC hball hshell s hz
  exact hh.trans_eq (by dsimp [C, D]; ring)

end ProofAudit.EndpointFiniteScalar


/-! Finite-order plane Fourier moments, using the original coefficients and
coordinate jets. The radial-to-plane joint jet norm transfer is separate. -/
namespace ProofAudit.EndpointFinitePlane
open NavierStokes.TorusInverse NavierStokes.SmoothFourierData
open NavierStokes.QuadraticFourierData
open Set Function MeasureTheory
open scoped ContDiff BigOperators Interval Topology

theorem partialX_finite {f : Plane → ℂ} (n : ℕ)
    (hf : ContDiff ℝ ((n : ℕ∞) + 1) f) :
    ContDiff ℝ (n : ℕ∞) (partialX f) :=
  (ContinuousLinearMap.apply ℝ ℂ (1, 0)).contDiff.comp
    (hf.fderiv_right (by simp))

theorem xJet_contDiff_finite (q n : ℕ) {f : Plane → ℂ}
    (hf : ContDiff ℝ ((n + q : ℕ) : ℕ∞) f) :
    ContDiff ℝ (n : ℕ∞) (xJet q f) := by
  induction q generalizing f with
  | zero => simpa [xJet] using hf
  | succ q ih =>
    have hpartial : ContDiff ℝ ((n + q : ℕ) : ℕ∞) (partialX f) :=
      partialX_finite (n + q) (by simpa [Nat.add_assoc, add_assoc] using hf)
    change ContDiff ℝ (n : ℕ∞) (xJet q (partialX f))
    exact ih hpartial

theorem coefficient_partialX_finite {f : Plane → ℂ} (hf : ContDiff ℝ 1 f)
    (hp : UnitPeriodic f) {k : Frequency} (hk : k.1 ≠ 0) :
    coefficient f k = (omega * (k.1 : ℂ))⁻¹ * coefficient (partialX f) k := by
  have heq : (fun y => unitCoeff (fun x => f (x, y)) k.1) =
      (fun y => (omega * (k.1 : ℂ))⁻¹ * unitCoeff (fun x => partialX f (x, y)) k.1) := by
    funext y
    apply unitCoeff_of_hasDerivAt hk
    · intro x
      exact hasDerivAt_slice ((hf.differentiable (by simp)) (x, y))
    · exact (partialX_finite (f := f) 0 (by simpa using hf)).continuous.comp (continuous_id.prodMk continuous_const)
    · simpa using hp (0, y) (1, 0)
  unfold coefficient
  rw [heq, unitCoeff_const_mul]

/-- Repeated periodic integration by parts requires exactly p derivatives. -/
theorem coefficient_xJet_finite {f : Plane → ℂ} (p : ℕ)
    (hf : ContDiff ℝ (p : ℕ∞) f) (hp : UnitPeriodic f)
    {k : Frequency} (hk : k.1 ≠ 0) :
    coefficient f k = (omega * (k.1 : ℂ))⁻¹ ^ p * coefficient (xJet p f) k := by
  induction p with
  | zero => simp only [pow_zero, one_mul, xJet_zero]
  | succ p ih =>
    have hprev : ContDiff ℝ (p : ℕ∞) f := hf.of_le (by exact_mod_cast Nat.le_succ p)
    have hnext : ContDiff ℝ 1 (xJet p f) :=
      xJet_contDiff_finite p 1 (by simpa [Nat.add_comm, add_comm] using hf)
    rw [ih hprev, coefficient_partialX_finite hnext (xJet_periodic hp p) hk,
      xJet_succ, pow_succ, mul_assoc]

theorem first_frequency_moment_le_jet_finite {f : Plane → ℂ}
    (q : ℕ) (hf : ContDiff ℝ (q : ℕ∞) f) (hp : UnitPeriodic f) {k : Frequency}
    (hk : k.1 ≠ 0) :
    |(k.1 : ℝ)| ^ q * ‖coefficient f k‖ ≤ ‖coefficient (xJet q f) k‖ := by
  have hsymbol : omega * (k.1 : ℂ) ≠ 0 :=
    mul_ne_zero omega_ne_zero (by exact_mod_cast hk)
  have hident : (omega * (k.1 : ℂ)) ^ q * coefficient f k =
      coefficient (xJet q f) k := by
    rw [coefficient_xJet_finite q hf hp hk, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hsymbol, one_pow, one_mul]
  have hn := congrArg norm hident
  simp only [norm_mul, norm_pow, Complex.norm_intCast] at hn
  have hfreq : |(k.1 : ℝ)| ≤ ‖omega‖ * |(k.1 : ℝ)| := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right norm_omega_ge_one (abs_nonneg (k.1 : ℝ))
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) hfreq q) (norm_nonneg _)).trans_eq hn

theorem coefficient_weighted_square_le_finite {f : Plane → ℂ}
    (q : ℕ) (hf : ContDiff ℝ (q : ℕ∞) f) (hp : UnitPeriodic f) (k : Frequency) :
    (weight k ^ q * ‖coefficient f k‖) ^ 2 ≤
      ((3 : ℝ) ^ q) ^ 2 *
      (‖coefficient f k‖ ^ 2 + ‖coefficient (xJet q f) k‖ ^ 2 +
        ‖coefficient (xJet q (swapFunction f)) (k.2, k.1)‖ ^ 2) := by
  let D : ℝ := (3 : ℝ) ^ q
  let a := ‖coefficient f k‖
  let b := ‖coefficient (xJet q f) k‖
  let c := ‖coefficient (xJet q (swapFunction f)) (k.2, k.1)‖
  change (weight k ^ q * a) ^ 2 ≤ D ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2)
  have hnon : 0 ≤ weight k ^ q * a := mul_nonneg (pow_nonneg (weight_pos k).le _) (norm_nonneg _)
  have hs {v : ℝ} (hv : weight k ^ q * a ≤ D * v)
      (hv' : v ^ 2 ≤ a ^ 2 + b ^ 2 + c ^ 2) :
      (weight k ^ q * a) ^ 2 ≤ D ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    calc
      _ ≤ (D * v) ^ 2 := pow_le_pow_left₀ hnon hv 2
      _ = D ^ 2 * v ^ 2 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hv' (sq_nonneg _)
  by_cases hk : k = 0
  · refine hs (v := a) ?_ ?_
    · have hw : weight k = 1 := by rw [hk]; norm_num [weight]
      rw [hw, one_pow, one_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3))
    · linarith [sq_nonneg b, sq_nonneg c]
  rcases le_total |(k.2 : ℝ)| |(k.1 : ℝ)| with hdom | hdom
  · refine hs (v := b) ?_ ?_
    · have hne := dominant_coordinate_ne_zero hk hdom
      exact weight_moment_of_dominant hne hdom (norm_nonneg _)
        (first_frequency_moment_le_jet_finite q hf hp hne)
    · linarith [sq_nonneg a, sq_nonneg c]
  · refine hs (v := c) ?_ ?_
    · have hswap : (k.2, k.1) ≠ (0 : Frequency) := by
        intro h
        exact hk (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      have hne := dominant_coordinate_ne_zero hswap hdom
      have h := weight_moment_of_dominant hne hdom
        (norm_nonneg (coefficient (swapFunction f) (k.2, k.1)))
        (first_frequency_moment_le_jet_finite q (f := swapFunction f)
          (hf.comp (contDiff_snd.prodMk contDiff_fst)) (swapFunction_periodic hp) hne)
      rw [← coefficient_swap hf.continuous k] at h
      have hw : weight (k.2, k.1) = weight k := by unfold weight; dsimp; ring
      simpa only [hw, a, c, D] using h
    · linarith [sq_nonneg a, sq_nonneg b]

theorem coefficient_square_moment_bound_finite {f : Plane → ℂ}
    (q : ℕ) (hf : ContDiff ℝ (q : ℕ∞) f) (hp : UnitPeriodic f) {C : ℝ}
    (hzero : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ‖f (x, y)‖ ≤ C)
    (hfirst : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ‖xJet q f (x, y)‖ ≤ C)
    (hsecond : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      ‖xJet q (swapFunction f) (x, y)‖ ≤ C)
    (s : Finset Frequency) :
    ∑ k ∈ s, (weight k ^ q * ‖coefficient f k‖) ^ 2 ≤
      (2 * (3 : ℝ) ^ q * C) ^ 2 := by
  have h0 := plane_coefficient_square_sum_le hf.continuous hp hzero s
  have h1 := plane_coefficient_square_sum_le (xJet_contDiff_finite q 0 (f := f) (by simpa using hf)).continuous
    (xJet_periodic hp q) hfirst s
  let e : Frequency ↪ Frequency := (Equiv.prodComm ℤ ℤ).toEmbedding
  have hswap : ContDiff ℝ (q : ℕ∞) (swapFunction f) :=
    hf.comp (contDiff_snd.prodMk contDiff_fst)
  have h2' := plane_coefficient_square_sum_le
    (xJet_contDiff_finite q 0 (f := swapFunction f) (by
      rw [Nat.zero_add]
      exact hswap)).continuous
    (xJet_periodic (swapFunction_periodic hp) q) hsecond (s.map e)
  have h2 : ∑ k ∈ s, ‖coefficient (xJet q (swapFunction f)) (k.2, k.1)‖ ^ 2 ≤ C ^ 2 := by
    rw [Finset.sum_map] at h2'
    exact h2'
  calc
    _ ≤ ∑ k ∈ s, ((3 : ℝ) ^ q) ^ 2 *
        (‖coefficient f k‖ ^ 2 + ‖coefficient (xJet q f) k‖ ^ 2 +
          ‖coefficient (xJet q (swapFunction f)) (k.2, k.1)‖ ^ 2) :=
      Finset.sum_le_sum (fun k _ => coefficient_weighted_square_le_finite q hf hp k)
    _ = ((3 : ℝ) ^ q) ^ 2 *
        ((∑ k ∈ s, ‖coefficient f k‖ ^ 2) +
          (∑ k ∈ s, ‖coefficient (xJet q f) k‖ ^ 2) +
          (∑ k ∈ s, ‖coefficient (xJet q (swapFunction f)) (k.2, k.1)‖ ^ 2)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ((3 : ℝ) ^ q) ^ 2 * (4 * C ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith [sq_nonneg C]) (sq_nonneg _)
    _ = _ := by ring

end ProofAudit.EndpointFinitePlane

#print axioms ProofAudit.EndpointFiniteScalar.parameterJet_contDiff_finite
#print axioms ProofAudit.EndpointFiniteScalar.finite_coefficient_oscIntegral_norm_le_finite
#print axioms ProofAudit.EndpointFiniteScalar.low_ball_integral_bound_finite
#print axioms ProofAudit.EndpointFiniteScalar.high_shell_integral_bound_finite
#print axioms ProofAudit.EndpointFiniteScalar.finite_oscCoeff_endpoint_finite
#print axioms ProofAudit.EndpointFinitePlane.partialX_finite
#print axioms ProofAudit.EndpointFinitePlane.xJet_contDiff_finite
#print axioms ProofAudit.EndpointFinitePlane.coefficient_partialX_finite
#print axioms ProofAudit.EndpointFinitePlane.coefficient_xJet_finite
#print axioms ProofAudit.EndpointFinitePlane.first_frequency_moment_le_jet_finite
#print axioms ProofAudit.EndpointFinitePlane.coefficient_weighted_square_le_finite
#print axioms ProofAudit.EndpointFinitePlane.coefficient_square_moment_bound_finite
