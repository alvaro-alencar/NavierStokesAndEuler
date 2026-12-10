import audit.EndpointResonance
import NavierStokes.SmoothFamilyTorusInverse
import NavierStokes.JetBounds

/-!
# Actual jets of the phase of the moving resonance witness

The radial phase is proportional to M*symbol(k), not to M alone.
At the Pell scale its size equals weight(k), which also gives an exact
radial output derivative. These lemmas require the explicit scale equality
and do not rely on the upper endpoint theorem.
-/
noncomputable section
namespace ProofAudit.EndpointResonantPhase
open NavierStokes NavierStokes.TorusInverse ProofAudit.EndpointResonance
open Set
open scoped ContDiff BigOperators Interval
abbrev D := ℝ × Plane

noncomputable def movingPhase (d : Direction) (k : Frequency) (M : ℝ) :
    D →L[ℝ] ℂ :=
  (phase k).comp (ContinuousLinearMap.snd ℝ ℝ Plane -
    (ContinuousLinearMap.fst ℝ ℝ Plane).smulRight (M • vector d))

theorem movingPhase_apply (d : Direction) (k : Frequency) (M : ℝ) (z : D) :
    movingPhase d k M z = phase k (z.2 - (M*z.1) • vector d) := by
  change phase k (z.2 - z.1 • (M • vector d)) = _
  rw [smul_smul, mul_comm z.1 M]

theorem phase_vector (d : Direction) (k : Frequency) :
    phase k (vector d) = omega * (symbol d k : ℂ) := by
  rw [phase_formula, symbol_formula]
  push_cast
  rfl

theorem movingPhase_exp_norm (d : Direction) (k : Frequency) (M : ℝ) (z : D) :
    ‖Complex.exp (movingPhase d k M z)‖ = 1 := by
  rw [movingPhase_apply]
  exact norm_mode k _

theorem movingPhase_radial_norm (d : Direction) (k : Frequency) (M : ℝ)
    (hscale : |M| * |symbol d k| = weight k) :
    ‖movingPhase d k M ((1 : ℝ), (0 : Plane))‖ = ‖omega‖ * weight k := by
  rw [movingPhase_apply]
  simp only [mul_one, zero_sub, map_neg, map_smul, phase_vector, norm_neg,
    norm_smul, Real.norm_eq_abs, norm_mul, Complex.norm_real]
  rw [← mul_assoc, mul_comm |M| ‖omega‖, mul_assoc, hscale]

set_option maxHeartbeats 2000000 in
/-- A bound linear in the frequency weight, despite M being quadratic
at resonance. It controls the full joint phase map. -/
theorem movingPhase_norm_le (d : Direction) (k : Frequency) (M : ℝ)
    (hscale : |M| * |symbol d k| = weight k) :
    ‖movingPhase d k M‖ ≤ 3 * ‖omega‖ * weight k := by
  have hC : 0 ≤ 3 * ‖omega‖ * weight k :=
    mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (weight_pos _).le
  apply (movingPhase d k M).opNorm_le_bound hC
  intro z
  have hz0 : |z.1| ≤ ‖z‖ := by
    change |z.1| ≤ max ‖z.1‖ ‖z.2‖
    rw [Real.norm_eq_abs]
    exact le_max_left _ _
  have hz1 : |z.2.1| ≤ ‖z‖ := by
    change |z.2.1| ≤ max ‖z.1‖ (max ‖z.2.1‖ ‖z.2.2‖)
    rw [Real.norm_eq_abs z.2.1]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hz2 : |z.2.2| ≤ ‖z‖ := by
    change |z.2.2| ≤ max ‖z.1‖ (max ‖z.2.1‖ ‖z.2.2‖)
    rw [Real.norm_eq_abs z.2.2]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hx : |(k.1 : ℝ)| ≤ weight k := by unfold weight; linarith [abs_nonneg (k.2 : ℝ)]
  have hy : |(k.2 : ℝ)| ≤ weight k := by unfold weight; linarith [abs_nonneg (k.1 : ℝ)]
  have hp : ‖phase k z.2‖ ≤ 2 * ‖omega‖ * weight k * ‖z‖ := by
    rw [phase_formula, norm_mul]
    calc
      _ ≤ ‖omega‖ * (‖(k.1 : ℂ) * (z.2.1 : ℂ)‖ +
          ‖(k.2 : ℂ) * (z.2.2 : ℂ)‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
      _ ≤ ‖omega‖ * (weight k * ‖z‖ + weight k * ‖z‖) := by
        simp only [norm_mul, Complex.norm_intCast, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul hx hz1 (abs_nonneg _) (weight_pos _).le)
          (mul_le_mul hy hz2 (abs_nonneg _) (weight_pos _).le)) (norm_nonneg _)
      _ = _ := by ring
  have hrad : ‖phase k ((M*z.1) • vector d)‖ ≤ ‖omega‖ * weight k * ‖z‖ := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_mul, phase_vector, norm_mul,
      Complex.norm_real, Real.norm_eq_abs]
    have he : |M| * |z.1| * (‖omega‖ * |symbol d k|) =
        ‖omega‖ * (|M| * |symbol d k|) * |z.1| := by ring
    rw [he, hscale]
    exact mul_le_mul_of_nonneg_left hz0 (mul_nonneg (norm_nonneg _) (weight_pos _).le)
  rw [movingPhase_apply, map_sub]
  exact (norm_sub_le _ _).trans ((add_le_add hp hrad).trans_eq (by ring))

/-- Exact tensor evaluation of an exponential of a real-linear complex phase. -/
theorem linearExp_tensor (L : D →L[ℝ] ℂ) (n : ℕ)
    (z : D) (w : Fin n → D) :
    iteratedFDeriv ℝ n (fun x => Complex.exp (L x)) z w =
      (∏ i, L (w i)) * Complex.exp (L z) := by
  have hf : ContDiff ℝ ∞ (fun x => Complex.exp (L x)) :=
    Complex.contDiff_exp.comp L.contDiff
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    have hd := TransportPrimitive.iteratedFDeriv_contDiff hf n
    rw [((hd.differentiable (by simp)) z).iteratedFDeriv_succ_apply_left']
    have he : (fun x => iteratedFDeriv ℝ n (fun y => Complex.exp (L y)) x (Fin.tail w)) =
        fun x => (∏ i, L (Fin.tail w i)) * Complex.exp (L x) :=
      funext (fun x => ih x (Fin.tail w))
    rw [he]
    have hh := (((Complex.hasStrictFDerivAt_exp_real (L z)).hasFDerivAt.comp z
      L.hasFDerivAt).const_mul (∏ i, L (Fin.tail w i))).fderiv
    have hfun : (fun x => (∏ i, L (Fin.tail w i)) * Complex.exp (L x)) =
        fun x => (∏ i, L (Fin.tail w i)) * (Complex.exp ∘ L) x := rfl
    rw [hfun, hh]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      one_apply_eq_self, smul_eq_mul, Fin.prod_univ_succ, Fin.tail]
    ring

theorem movingPhase_exp_jet_le (d : Direction) (k : Frequency) (M : ℝ)
    (hscale : |M| * |symbol d k| = weight k) (n : ℕ) (z : D) :
    ‖iteratedFDeriv ℝ n (fun x => Complex.exp (movingPhase d k M x)) z‖ ≤
      (3 * ‖omega‖ * weight k) ^ n := by
  let L := movingPhase d k M
  let C := 3 * ‖omega‖ * weight k
  have hC : 0 ≤ C :=
    mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (weight_pos _).le
  have hL : ‖L‖ ≤ C := movingPhase_norm_le d k M hscale
  apply ContinuousMultilinearMap.opNorm_le_bound (pow_nonneg hC _)
  intro w
  rw [linearExp_tensor, norm_mul, movingPhase_exp_norm, mul_one, norm_prod]
  calc
    _ ≤ ∏ i, C * ‖w i‖ := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro i _
      exact (L.le_opNorm (w i)).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

/-- Lower bound from the actual repeated unit radial direction. -/
theorem movingPhase_exp_jet_radial_lower (d : Direction) (k : Frequency) (M : ℝ)
    (hscale : |M| * |symbol d k| = weight k) (n : ℕ) (z : D) :
    (‖omega‖ * weight k) ^ n ≤
      ‖iteratedFDeriv ℝ n (fun x => Complex.exp (movingPhase d k M x)) z‖ := by
  let w : Fin n → D := fun _ => (1,0)
  have h := (iteratedFDeriv ℝ n (fun x => Complex.exp (movingPhase d k M x)) z).le_opNorm w
  rw [linearExp_tensor, norm_mul, movingPhase_exp_norm, mul_one, norm_prod] at h
  simpa only [w, movingPhase_radial_norm d k M hscale, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Prod.norm_def, Real.norm_eq_abs, abs_one,
    norm_zero, max_eq_left zero_le_one, one_pow, mul_one] using h

/-- Actual output jets of the integrated resonance source have the required
growth, with no angular-coordinate choice and no hidden dependence on M. -/
theorem resonance_output_jet_lower (d : Direction) (k : Frequency) (M : ℝ)
    (hscale : |M| * |symbol d k| = weight k) (n : ℕ)
    {ψ : ℝ → ℂ} {a b : ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hs : Function.support ψ ⊆ Icc a b) (z : D) :
    ‖∫ t in a..b, ψ t‖ * (‖omega‖ * weight k) ^ n ≤
      ‖iteratedFDeriv ℝ n
        (TransportPrimitive.totalIntegral M (vector d) (resonanceSource d k M ψ)) z‖ := by
  let c : ℂ := ∫ t in a..b, ψ t
  let w : Fin n → D := fun _ => (1,0)
  have hf : TransportPrimitive.totalIntegral M (vector d) (resonanceSource d k M ψ) =
      fun x => c • Complex.exp (movingPhase d k M x) := by
    funext x
    rw [resonance_totalIntegral d k M hψ hs, movingPhase_apply]
    rfl
  rw [hf]
  have h := movingPhase_exp_jet_radial_lower d k M hscale n z
  have hsm : ContDiff ℝ ∞ (fun x => Complex.exp (movingPhase d k M x)) :=
    Complex.contDiff_exp.comp (movingPhase d k M).contDiff
  rw [iteratedFDeriv_const_smul_apply' (hsm.of_le (by exact_mod_cast le_top)).contDiffAt,
    norm_smul]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

end ProofAudit.EndpointResonantPhase

#print axioms ProofAudit.EndpointResonantPhase.movingPhase_apply
#print axioms ProofAudit.EndpointResonantPhase.phase_vector
#print axioms ProofAudit.EndpointResonantPhase.movingPhase_exp_norm
#print axioms ProofAudit.EndpointResonantPhase.movingPhase_radial_norm
#print axioms ProofAudit.EndpointResonantPhase.movingPhase_norm_le
#print axioms ProofAudit.EndpointResonantPhase.linearExp_tensor
#print axioms ProofAudit.EndpointResonantPhase.movingPhase_exp_jet_le
#print axioms ProofAudit.EndpointResonantPhase.movingPhase_exp_jet_radial_lower
#print axioms ProofAudit.EndpointResonantPhase.resonance_output_jet_lower
