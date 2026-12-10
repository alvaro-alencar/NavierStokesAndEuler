import NavierStokes.TwoDerivative.TwoDerivativeJets

/-!
# Direct powers of the directional Fourier inverse
The weighted square bound for one inverse and the order-one pointwise bound
control all positive integer powers without repeated derivative losses.
-/

noncomputable section
namespace NavierStokes.TwoDerivative.DirectInversePowers

open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open NavierStokes NavierStokes.TorusInverse NavierStokes.SmoothFamilyTorusInverse
open NavierStokes.TwoDerivative.TwoDerivativeJets (SquareBound applyMultiplier_finiteJets_square)
open NavierStokes.ParametricTorusInverse (PolynomialGrowth)

theorem squareBound_mul_linear {q m : Frequency → ℂ} {l : ℕ} {B D : ℝ}
    (hq : ∀ k, ‖q k‖ ≤ D * weight k) (hm : SquareBound m l B) :
    SquareBound (fun k => q k * m k) (l + 1) (D * B) := by
  intro s
  calc
    _ ≤ ∑ k ∈ s, (D * (‖m k‖ * (weight k ^ (l + 2))⁻¹)) ^ 2 := by
      apply Finset.sum_le_sum
      intro k hk
      have hw : 0 ≤ weight k := (weight_pos k).le
      have hi : 0 ≤ (weight k ^ (l + 1 + 2))⁻¹ :=
        inv_nonneg.mpr (pow_nonneg hw _)
      apply pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hi)
      rw [norm_mul]
      calc
        _ ≤ (D * weight k * ‖m k‖) * (weight k ^ (l + 1 + 2))⁻¹ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hq k) (norm_nonneg _)) hi
        _ = _ := by
          have he : l + 1 + 2 = (l + 2) + 1 := by omega
          rw [he, pow_succ]
          field_simp [ne_of_gt (weight_pos k)]
    _ = D ^ 2 * (∑ k ∈ s, (‖m k‖ * (weight k ^ (l + 2))⁻¹) ^ 2) := by
      simp_rw [mul_pow]
      rw [Finset.mul_sum]
    _ ≤ D ^ 2 * B ^ 2 := mul_le_mul_of_nonneg_left (hm s) (sq_nonneg _)
    _ = _ := (mul_pow _ _ _).symm

/-- If the first power has the two-order square budget, the (l+1)-st power
has the (l+2)-order budget. Only one extra order is paid per added factor. -/
theorem squareBound_positive_powers {m : Frequency → ℂ} {B D : ℝ}
    (hg : ∀ k, ‖m k‖ ≤ D * weight k) (hm : SquareBound m 0 B)
    (l : ℕ) : SquareBound (fun k => m k ^ (l + 1)) l (B * D ^ l) := by
  induction l with
  | zero =>
    simpa only [Nat.zero_add, pow_one, pow_zero, mul_one] using hm
  | succ l ih =>
    have h := squareBound_mul_linear (q := m) hg ih
    change SquareBound (fun k => m k ^ (l + 1 + 1)) (l + 1) (B * D ^ (l + 1))
    have he : (fun k => m k ^ (l + 1 + 1)) = fun k => m k * m k ^ (l + 1) := by
      funext k
      rw [pow_succ']
    have hc : B * D ^ (l + 1) = D * (B * D ^ l) := by
      rw [pow_succ]
      ring
    rw [he, hc]
    exact h

theorem inverse_power_growth (d : Direction) (r : ℕ) :
    PolynomialGrowth (fun k => multiplier d k ^ r) := by
  let D : ℝ := 6 * ‖omega⁻¹‖
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨r, D ^ r, pow_nonneg hD _, ?_⟩
  intro k
  rw [norm_pow, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_multiplier_le d k) r

theorem inverse_power_squareBound (d : Direction) (l : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ SquareBound (fun k => multiplier d k ^ (l + 1)) l B := by
  let Q : ℝ := ‖omega⁻¹‖ ^ 2 * (3 * NavierStokes.TwoDerivative.TwoDerivativeBall.shellConstant)
  let A : ℝ := Real.sqrt Q
  let D : ℝ := 6 * ‖omega⁻¹‖
  have hQ : 0 ≤ Q := by
    simpa only [Q, Finset.sum_empty] using
      NavierStokes.TwoDerivative.TwoDerivativeBall.finite_multiplier_square_bound d (∅ : Finset Frequency)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hm : SquareBound (multiplier d) 0 A := by
    intro s
    have hs := NavierStokes.TwoDerivative.TwoDerivativeBall.finite_multiplier_square_bound d s
    simpa only [A, Real.sq_sqrt hQ, Q, zero_add] using hs
  exact ⟨A * D ^ l, mul_nonneg hA (pow_nonneg hD _),
    squareBound_positive_powers (fun k => norm_multiplier_le d k) hm l⟩

section Jets

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- The direct multiplier power of order r=l+1 needs n+r+1 derivatives,
not n+2*r. The radial source identity is established in UniformFourierAlias. -/
theorem inverse_power_finiteJets (d : Direction) (n l : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : Source P) (S : Set P) (C : ℝ),
      ContDiff ℝ ∞ f → Periodic f → 0 ≤ C →
      JetBound f S (n + l + 2) C →
      JetBound (applyMultiplier (fun k => multiplier d k ^ (l + 1)) f) S n (K * C) := by
  obtain ⟨B, hB, hm⟩ := inverse_power_squareBound d l
  obtain ⟨K, hK, hb⟩ := applyMultiplier_finiteJets_square (P := P) n l
  refine ⟨K * B, mul_nonneg hK hB, ?_⟩
  intro f S C hf hp hC h
  exact hb _ B hB hm (inverse_power_growth d (l + 1)) f S C hf hp hC h

end Jets


/-! ## Composition and actual radial IBP source -/

section Coefficients

local instance : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩

theorem torusMode_mul (k l : Frequency) (z : Torus) :
    torusMode k z * torusMode l z = torusMode (k + l) z := by
  simp only [torusMode, ContinuousMap.coe_mk, Prod.fst_add, Prod.snd_add, fourier_add]
  ring

theorem torusCoefficient_series {a : Frequency → ℂ} (ha : Rapid a) (k : Frequency) :
    SmoothFourierData.torusCoefficient (torusSeries a) k = a k := by
  have he : (fun z : Torus => torusMode (-k) z * torusSeries a z) =
      fun z => ∑' l : Frequency, a l * torusMode (l + -k) z := by
    funext z
    unfold torusSeries
    rw [← tsum_mul_left]
    apply tsum_congr
    intro l
    rw [← torusMode_mul]
    ring
  have hsum : Summable (fun l : Frequency =>
      ∫ z, ‖a l * torusMode (l + -k) z‖ ∂torusMeasure) := by
    simpa only [norm_mul, norm_torusMode, mul_one, integral_const,
      probReal_univ, one_smul] using ha.summable_norm
  unfold SmoothFourierData.torusCoefficient
  rw [he, ← integral_tsum_of_summable_integral_norm
    (fun l => integrable_torusTerm (fun _ => a l) (l + -k)) hsum]
  simp only [integral_const_mul, integral_torusMode, ← sub_eq_add_neg, sub_eq_zero,
    mul_ite, mul_one, mul_zero]
  rw [tsum_eq_single k (fun l hl => by simp [hl])]
  simp

theorem planeCoefficient_series {a : Frequency → ℂ} (ha : Rapid a) (k : Frequency) :
    SmoothFourierData.coefficient (series a) k = a k := by
  let g : C(Torus, ℂ) := ⟨torusSeries a, continuous_torusSeries ha⟩
  have hg : SmoothFourierData.torusLift g = series a := by
    funext Y
    exact (series_eq_torusSeries a Y).symm
  rw [← hg, SmoothFourierData.coefficient_lift_eq_torus]
  exact torusCoefficient_series ha k

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem coefficient_applyMultiplier {m : Frequency → ℂ} (hm : PolynomialGrowth m)
    {f : Source P} (hf : ContDiff ℝ ∞ f) (hp : Periodic f)
    (p : P) (k : Frequency) :
    coefficient (applyMultiplier m f) p k = m k * coefficient f p k := by
  change SmoothFourierData.coefficient (series (fun l => m l * coefficient f p l)) k = _
  exact planeCoefficient_series (multiplied_coeff_rapid hm hf hp p) k

theorem inverse_applyMultiplier {m : Frequency → ℂ} (hm : PolynomialGrowth m)
    (d : Direction) {f : Source P} (hf : ContDiff ℝ ∞ f) (hp : Periodic f) :
    inverse d (applyMultiplier m f) = applyMultiplier (fun k => multiplier d k * m k) f := by
  funext z
  change series (fun k => multiplier d k * coefficient (applyMultiplier m f) z.1 k) z.2 =
    series (fun k => (multiplier d k * m k) * coefficient f z.1 k) z.2
  apply congrArg (fun a : Frequency → ℂ => series a z.2)
  funext k
  rw [coefficient_applyMultiplier hm hf hp]
  ring

end Coefficients

end NavierStokes.TwoDerivative.DirectInversePowers
