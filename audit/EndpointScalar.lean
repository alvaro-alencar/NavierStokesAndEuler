import audit.EndpointOscillatory
import audit.EndpointDyadic
import NavierStokes.SmoothFamilyTorusInverse
import NavierStokes.JetBounds

/-! Scalar endpoint assembly. The first stage proves uniform mixed moments
from actual joint jets. It then instantiates the finite low-ball and
high-shell estimates, with all Fourier normalization factors retained. -/
noncomputable section
namespace ProofAudit.EndpointScalar
open NavierStokes NavierStokes.TorusInverse NavierStokes.JetBounds
open ProofAudit.EndpointOscillatory ProofAudit.EndpointDyadic
open Set MeasureTheory
open scoped ContDiff Interval BigOperators

section Moments

open SmoothFamilyTorusInverse

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem slice_square_moment_all {f : Source P} (hf : ContDiff ℝ ∞ f) (hp : Periodic f)
    {S : Set P} (r : ℕ) {C : ℝ} (h : JetBound f S r C)
    (p : P) (hps : p ∈ S) (s : Finset Frequency) :
    ∑ k ∈ s, (weight k ^ r * ‖coefficient f p k‖) ^ 2 ≤
      (2 * (3 : ℝ) ^ r * C) ^ 2 := by
  refine QuadraticFourierData.coefficient_square_moment_bound (slice_smooth hf p) (hp p)
    r ?_ ?_ ?_ s
  · intro x hx y hy
    simpa only [slice, norm_iteratedFDeriv_zero] using h 0 (Nat.zero_le r) p hps (x, y)
  · intro x hx y hy
    rw [← slice_torusXJet hf r p]
    exact (norm_torusXJet_le hf r (p, (x, y))).trans
      (h r le_rfl p hps (x, y))
  · intro x hx y hy
    change ‖SmoothFourierData.xJet r (slice (swapTorus f) p) (x, y)‖ ≤ C
    rw [← slice_torusXJet (swapTorus_smooth hf) r p]
    apply (norm_torusXJet_le (swapTorus_smooth hf) r (p, (x, y))).trans
    rw [norm_jet_swapTorus]
    exact h r le_rfl p hps (y, x)

end Moments

theorem parameterJet_finiteJets {f : ParametricTorusInverse.Source}
    (hf : ContDiff ℝ ∞ f) (q r : ℕ) {A : Set (ℝ × Plane)} {C : ℝ}
    (h : FiniteJetBound (r + q) f A C) :
    FiniteJetBound r (ParametricTorusInverse.parameterJet q f) A C := by
  induction q generalizing r with
  | zero => simpa [ParametricTorusInverse.parameterJet] using h
  | succ q ih =>
    have hh : FiniteJetBound (r + 1 + q) f A C := h.of_le (by omega)
    have hprev := ih (r + 1) hh
    have he : ParametricTorusInverse.parameterJet (q + 1) f =
        ParametricTorusInverse.parameterPartial (ParametricTorusInverse.parameterJet q f) :=
      Function.iterate_succ_apply' ParametricTorusInverse.parameterPartial q f
    rw [he]
    intro k hk z hz
    have hn := SmoothFamilyTorusInverse.norm_jet_partial
      (ParametricTorusInverse.parameterJet_smooth hf q) ((1 : ℝ), (0 : Plane)) k z
    have hu : ‖((1 : ℝ), (0 : Plane))‖ = 1 := by simp
    rw [hu, one_mul] at hn
    exact hn.trans (hprev (k + 1) (by omega) z hz)

def MomentBudget (n : ℕ) (f : ParametricTorusInverse.Source) (a b B : ℝ) : Prop :=
  ∀ q r : ℕ, q + r ≤ n → ∀ t ∈ Icc a b, ∀ s : Finset Frequency,
    ∑ k ∈ s, (weight k ^ r * ‖ParametricTorusInverse.coefficient
      (ParametricTorusInverse.parameterJet q f) t k‖) ^ 2 ≤ B ^ 2

/-- The total mixed derivative order is q+r, not q+r+1. -/
theorem momentBudget_of_finiteJets {f : ParametricTorusInverse.Source}
    (hf : ContDiff ℝ ∞ f) (hp : ParametricTorusInverse.Periodic f)
    (n : ℕ) {a b C : ℝ} (hC : 0 ≤ C)
    (h : FiniteJetBound n f (Prod.fst ⁻¹' Icc a b) C) :
    MomentBudget n f a b (2 * (3 : ℝ) ^ n * C) := by
  intro q r hqr t ht s
  have hrad : FiniteJetBound r (ParametricTorusInverse.parameterJet q f)
      (Prod.fst ⁻¹' Icc a b) C :=
    parameterJet_finiteJets hf q r (h.of_le (by omega))
  have hjet : SmoothFamilyTorusInverse.JetBound
      (ParametricTorusInverse.parameterJet q f) (Icc a b) r C := by
    intro i hi p hp Y
    exact hrad i hi (p, Y) hp
  have hh := slice_square_moment_all (P := ℝ)
    (ParametricTorusInverse.parameterJet_smooth hf q)
    (ParametricTorusInverse.parameterJet_periodic hp q) r hjet t ht s
  have he : (2 * (3 : ℝ) ^ r * C) ≤ 2 * (3 : ℝ) ^ n * C := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (show r ≤ n by omega))
        (by norm_num : (0 : ℝ) ≤ 2)) hC
  exact hh.trans (pow_le_pow_left₀ (by positivity) he 2)

noncomputable def oscCoeff (d : Direction) (M a b : ℝ)
    (f : ParametricTorusInverse.Source) (k : Frequency) : ℂ :=
  oscIntegral a b (omega * (M : ℂ) * (symbol d k : ℂ))
    (fun t => ParametricTorusInverse.coefficient f t k)

noncomputable def lowConstant (r : ℕ) : ℝ :=
  ‖omega⁻¹‖ ^ (r + 1) * (12 * (6 : ℝ) ^ r *
    Real.sqrt (2 * NavierStokes.TwoDerivative.SeparatedReciprocalSum.pSeriesConstant))

theorem lowConstant_nonneg (r : ℕ) : 0 ≤ lowConstant r := by
  unfold lowConstant
  positivity

theorem low_ball_integral_bound (d : Direction) (M H : ℝ)
    {a b B : ℝ} (hab : a ≤ b) (hH : 0 < H)
    (hM : M ≠ 0) (hscale : |M| = H ^ 2) (hB : 0 ≤ B)
    {f : ParametricTorusInverse.Source} (hf : ContDiff ℝ ∞ f)
    (hs : RadialAlias.RadiallySupported a b f) (r : ℕ)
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
  have hh := finite_coefficient_oscIntegral_norm_le d M hab hf hs hM s hz (r + 1) hpoint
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

theorem high_shell_integral_bound (d : Direction) (M H R : ℝ)
    {a b B : ℝ} (hab : a ≤ b) (hH : 0 < H) (hR : H ≤ R)
    (hM : M ≠ 0) (hscale : |M| = H ^ 2) (hB : 0 ≤ B)
    {f : ParametricTorusInverse.Source} (hf : ContDiff ℝ ∞ f)
    (hs : RadialAlias.RadiallySupported a b f) (r : ℕ)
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
  have hn := finite_coefficient_oscIntegral_norm_le d M hab hf hs hM near
    (fun k hk => hz k (Finset.mem_filter.mp hk).1) 0 hnpoint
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
  have hf' := finite_coefficient_oscIntegral_norm_le d M hab hf hs hM far
    (fun k hk => hz k (Finset.mem_filter.mp hk).1) 1 hfpoint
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
theorem finite_oscCoeff_endpoint (d : Direction) (M H : ℝ)
    {a b B : ℝ} (hab : a ≤ b) (hH : 0 < H)
    (hM : M ≠ 0) (hscale : |M| = H ^ 2) (hB : 0 ≤ B)
    {f : ParametricTorusInverse.Source} (hf : ContDiff ℝ ∞ f)
    (hs : RadialAlias.RadiallySupported a b f) (r : ℕ) (hr : 1 ≤ r)
    (hmom : MomentBudget (r + 1) f a b B)
    (s : Finset Frequency) (hz : ∀ k ∈ s, k ≠ 0) :
    ∑ k ∈ s, ‖oscCoeff d M a b f k‖ ≤
      (lowConstant r + 16 * (1 + ‖omega⁻¹‖)) * B * (b - a) * (H ^ (r + 1))⁻¹ := by
  let C : ℝ := 8 * (1 + ‖omega⁻¹‖) * B * (b - a) * (H ^ (r + 1))⁻¹
  let D : ℝ := lowConstant r * B * (b - a) * (H ^ (r + 1))⁻¹
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hball (t : Finset Frequency) (hzt : ∀ k ∈ t, k ≠ 0)
      (hwt : ∀ k ∈ t, weight k ≤ H) : ∑ k ∈ t, ‖oscCoeff d M a b f k‖ ≤ D :=
    low_ball_integral_bound d M H hab hH hM hscale hB hf hs r hmom t hzt hwt
  have hshell (j : ℕ) (t : Finset Frequency) (hzt : ∀ k ∈ t, k ≠ 0)
      (hlo : ∀ k ∈ t, H * (2 : ℝ) ^ j < weight k)
      (hhi : ∀ k ∈ t, weight k ≤ 2 * (H * (2 : ℝ) ^ j)) :
      ∑ k ∈ t, ‖oscCoeff d M a b f k‖ ≤ C * (1 / 2 : ℝ) ^ j := by
    have hR : H ≤ H * (2 : ℝ) ^ j := by
      have hpow : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow hH.le
    have h := high_shell_integral_bound d M H (H * (2 : ℝ) ^ j)
      hab hH hR hM hscale hB hf hs r hmom t hzt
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

end ProofAudit.EndpointScalar

#print axioms ProofAudit.EndpointScalar.slice_square_moment_all
#print axioms ProofAudit.EndpointScalar.parameterJet_finiteJets
#print axioms ProofAudit.EndpointScalar.momentBudget_of_finiteJets
#print axioms ProofAudit.EndpointScalar.lowConstant_nonneg
#print axioms ProofAudit.EndpointScalar.low_ball_integral_bound
#print axioms ProofAudit.EndpointScalar.high_shell_integral_bound
#print axioms ProofAudit.EndpointScalar.finite_oscCoeff_endpoint
