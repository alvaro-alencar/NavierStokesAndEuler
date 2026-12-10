import NavierStokes.TwoDerivative.TwoDerivativeBall
import NavierStokes.SmoothFamilyTorusInverse

/-! Joint derivative bound, based on the certified finite weighted
square estimate. -/

noncomputable section

namespace NavierStokes.TwoDerivative.TwoDerivativeJets

open Set Filter MeasureTheory
open NavierStokes
open NavierStokes.TorusInverse
open NavierStokes.SmoothFamilyTorusInverse
open NavierStokes.ParametricTorusInverse (PolynomialGrowth multiplierX multiplierY inverseMultiplier_growth)
open scoped Topology ContDiff BigOperators

def SquareBound (m : Frequency → ℂ) (l : ℕ) (B : ℝ) : Prop :=
  ∀ s : Finset Frequency,
    ∑ k ∈ s, (‖m k‖ * (weight k ^ (l + 2))⁻¹) ^ 2 ≤ B ^ 2

/-- Multiplication by a first-order frequency factor shifts the square budget
by one, rather than throwing away the arithmetic gain. -/
theorem squareBound_mul_freq {q m : Frequency → ℂ} {l : ℕ} {B : ℝ}
    (hq : ∀ k, ‖q k‖ ≤ ‖omega‖ * weight k) (hm : SquareBound m l B) :
    SquareBound (fun k => q k * m k) (l + 1) (‖omega‖ * B) := by
  intro s
  calc
    _ ≤ ∑ k ∈ s, (‖omega‖ * (‖m k‖ * (weight k ^ (l + 2))⁻¹)) ^ 2 := by
      apply Finset.sum_le_sum
      intro k hk
      have hw : 0 ≤ weight k := (weight_pos k).le
      have hi : 0 ≤ (weight k ^ (l + 1 + 2))⁻¹ :=
        inv_nonneg.mpr (pow_nonneg hw _)
      apply pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hi)
      rw [norm_mul]
      calc
        _ ≤ (‖omega‖ * weight k * ‖m k‖) * (weight k ^ (l + 1 + 2))⁻¹ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hq k) (norm_nonneg _)) hi
        _ = _ := by
          have he : l + 1 + 2 = (l + 2) + 1 := by omega
          rw [he, pow_succ]
          field_simp [ne_of_gt (weight_pos k)]
    _ = ‖omega‖ ^ 2 * (∑ k ∈ s, (‖m k‖ * (weight k ^ (l + 2))⁻¹) ^ 2) := by
      simp_rw [mul_pow]
      rw [Finset.mul_sum]
    _ ≤ ‖omega‖ ^ 2 * B ^ 2 := mul_le_mul_of_nonneg_left (hm s) (sq_nonneg _)
    _ = _ := (mul_pow _ _ _).symm

/-- The scalar Cauchy--Schwarz bridge with an arbitrary derivative weight. -/
theorem coefficient_product_zero_bound
    (a m : Frequency → ℂ) (l : ℕ) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ s : Finset Frequency,
      ∑ k ∈ s, (weight k ^ (l + 2) * ‖a k‖) ^ 2 ≤ A ^ 2)
    (hm : SquareBound m l B) :
    coeffSeminorm 0 (fun k => m k * a k) ≤ A * B := by
  unfold coeffSeminorm
  refine tsum_le_of_sum_le' (mul_nonneg hA hB) ?_
  intro s
  let u : Frequency → ℝ := fun k => weight k ^ (l + 2) * ‖a k‖
  let v : Frequency → ℝ := fun k => ‖m k‖ * (weight k ^ (l + 2))⁻¹
  have huv (k : Frequency) : u k * v k = weight k ^ 0 * ‖m k * a k‖ := by
    dsimp [u, v]
    rw [norm_mul, pow_zero, one_mul]
    field_simp [ne_of_gt (weight_pos k)]
  calc
    ∑ k ∈ s, weight k ^ 0 * ‖m k * a k‖ = ∑ k ∈ s, u k * v k :=
      Finset.sum_congr rfl (fun k _ => (huv k).symm)
    _ ≤ Real.sqrt (∑ k ∈ s, u k ^ 2) *
        Real.sqrt (∑ k ∈ s, v k ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt s u v
    _ ≤ Real.sqrt (A ^ 2) * Real.sqrt (B ^ 2) :=
      mul_le_mul (Real.sqrt_le_sqrt (ha s)) (Real.sqrt_le_sqrt (hm s))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = A * B := by rw [Real.sqrt_sq hA, Real.sqrt_sq hB]

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [FiniteDimensional ℝ P]

omit [FiniteDimensional ℝ P] in
theorem slice_square_moment {f : Source P} (hf : ContDiff ℝ ∞ f) (hp : Periodic f)
    {S : Set P} (l : ℕ) {C : ℝ} (h : JetBound f S (l + 2) C)
    (p : P) (hps : p ∈ S) (s : Finset Frequency) :
    ∑ k ∈ s, (weight k ^ (l + 2) * ‖coefficient f p k‖) ^ 2 ≤
      (2 * (3 : ℝ) ^ (l + 2) * C) ^ 2 := by
  refine QuadraticFourierData.coefficient_square_moment_bound (slice_smooth hf p) (hp p)
    (l + 2) ?_ ?_ ?_ s
  · intro x hx y hy
    simpa only [slice, norm_iteratedFDeriv_zero] using h 0 (by omega) p hps (x, y)
  · intro x hx y hy
    rw [← slice_torusXJet hf (l + 2) p]
    exact (norm_torusXJet_le hf (l + 2) (p, (x, y))).trans
      (h (l + 2) le_rfl p hps (x, y))
  · intro x hx y hy
    change ‖SmoothFourierData.xJet (l + 2) (slice (swapTorus f) p) (x, y)‖ ≤ C
    rw [← slice_torusXJet (swapTorus_smooth hf) (l + 2) p]
    apply (norm_torusXJet_le (swapTorus_smooth hf) (l + 2) (p, (x, y))).trans
    rw [norm_jet_swapTorus]
    exact h (l + 2) le_rfl p hps (y, x)

noncomputable def jointSquareConstant : ℕ → ℕ → ℝ
  | 0, l => 2 * (3 : ℝ) ^ (l + 2)
  | n + 1, l =>
      (∑ i : BasisIndex P, ‖parameterLift i‖ * ‖(parameterBasis i, (0 : Plane))‖) *
        jointSquareConstant n l +
      (‖torusLiftX (P := P)‖ + ‖torusLiftY (P := P)‖) * ‖omega‖ *
        jointSquareConstant n (l + 1)

theorem jointSquareConstant_nonneg (n l : ℕ) : 0 ≤ jointSquareConstant (P := P) n l := by
  induction n generalizing l with
  | zero =>
      rw [jointSquareConstant]
      positivity
  | succ n ih =>
      rw [jointSquareConstant]
      exact add_nonneg (mul_nonneg (Finset.sum_nonneg fun i hi => by positivity) (ih l))
        (mul_nonneg (by positivity) (ih (l + 1)))

theorem norm_jet_applyMultiplier_le_square (n l : ℕ) {m : Frequency → ℂ}
    {B : ℝ} (hB : 0 ≤ B) (hm : SquareBound m l B)
    {f : Source P} (hf : ContDiff ℝ ∞ f) (hp : Periodic f)
    {S : Set P} {C : ℝ} (hC : 0 ≤ C) (h : JetBound f S (n + l + 2) C)
    (hmg : PolynomialGrowth m) (p : P) (hps : p ∈ S) (Y : Plane) :
    ‖iteratedFDeriv ℝ n (applyMultiplier m f) (p, Y)‖ ≤
      jointSquareConstant (P := P) n l * B * C := by
  induction n generalizing l m B f C with
  | zero =>
      rw [norm_iteratedFDeriv_zero]
      have hs := coefficient_product_zero_bound (coefficient f p) m l
        (by positivity : 0 ≤ 2 * (3 : ℝ) ^ (l + 2) * C) hB
        (slice_square_moment hf hp l (by simpa only [zero_add] using h) p hps) hm
      calc
        _ ≤ coeffSeminorm 0 (fun k => m k * coefficient f p k) :=
          norm_series_le (multiplied_coeff_rapid hmg hf hp p) Y
        _ ≤ (2 * (3 : ℝ) ^ (l + 2) * C) * B := hs
        _ = _ := by simp only [jointSquareConstant]; ring
  | succ n ih =>
      let G (i : BasisIndex P) : Source P := parameterPartial (parameterBasis i) f
      have hG : ∀ i : BasisIndex P, ContDiff ℝ ∞ (G i) :=
        fun i => parameterPartial_smooth hf _
      have hPG : ∀ i : BasisIndex P, Periodic (G i) :=
        fun i => parameterPartial_periodic hp _
      have hGb : ∀ i : BasisIndex P,
          ‖iteratedFDeriv ℝ n (applyMultiplier m (G i)) (p, Y)‖ ≤
            jointSquareConstant (P := P) n l * B *
              (‖(parameterBasis i, (0 : Plane))‖ * C) := by
        intro i
        apply ih l hB hm (hG i) (hPG i) (mul_nonneg (norm_nonneg _) hC)
        · have hi := h.fixedPartial hf (parameterBasis i, (0 : Plane))
          convert! hi using 1
          omega
        · exact hmg
      have hmx : SquareBound (multiplierX m) (l + 1) (‖omega‖ * B) := by
        exact squareBound_mul_freq (q := freqX) (fun k => norm_freqX_le k) hm
      have hmy : SquareBound (multiplierY m) (l + 1) (‖omega‖ * B) := by
        exact squareBound_mul_freq (q := freqY) (fun k => norm_freqY_le k) hm
      have hbshift : JetBound f S (n + (l + 1) + 2) C := by
        convert! h using 1
        omega
      have hx := ih (l + 1) (mul_nonneg (norm_nonneg _) hB) hmx hf hp hC hbshift hmg.mulX
      have hy := ih (l + 1) (mul_nonneg (norm_nonneg _) hB) hmy hf hp hC hbshift hmg.mulY
      have hLS (i : BasisIndex P) : ContDiff ℝ ∞
          (fun z : Point P => parameterLift i (applyMultiplier m (G i) z)) :=
        (parameterLift i).contDiff.comp (applyMultiplier_smooth hmg (hG i) (hPG i))
      have hLSum := ContDiff.sum (fun i (_ : i ∈ (Finset.univ : Finset (BasisIndex P))) => hLS i)
      have hLX : ContDiff ℝ ∞
          (fun z : Point P => torusLiftX (P := P) (applyMultiplier (multiplierX m) f z)) :=
        (torusLiftX (P := P)).contDiff.comp (applyMultiplier_smooth hmg.mulX hf hp)
      have hLY : ContDiff ℝ ∞
          (fun z : Point P => torusLiftY (P := P) (applyMultiplier (multiplierY m) f z)) :=
        (torusLiftY (P := P)).contDiff.comp (applyMultiplier_smooth hmg.mulY hf hp)
      have he : fderiv ℝ (applyMultiplier m f) = fun z : Point P =>
          (∑ i : BasisIndex P, parameterLift i (applyMultiplier m (G i) z)) +
          torusLiftX (P := P) (applyMultiplier (multiplierX m) f z) +
          torusLiftY (P := P) (applyMultiplier (multiplierY m) f z) :=
        funext (fderiv_applyMultiplier hmg hf hp)
      rw [← norm_iteratedFDeriv_fderiv, he]
      apply (norm_jet_add (hLSum.add hLX) hLY n (p, Y)).trans
      apply (add_le_add_left (norm_jet_add hLSum hLX n (p, Y)) _).trans
      apply (add_le_add_left (add_le_add_left (norm_jet_sum hLS n (p, Y)) _) _).trans
      calc
        _ ≤ (∑ i : BasisIndex P, ‖parameterLift i‖ *
              (jointSquareConstant (P := P) n l * B *
                (‖(parameterBasis i, (0 : Plane))‖ * C))) +
            ‖torusLiftX (P := P)‖ *
              (jointSquareConstant (P := P) n (l + 1) * (‖omega‖ * B) * C) +
            ‖torusLiftY (P := P)‖ *
              (jointSquareConstant (P := P) n (l + 1) * (‖omega‖ * B) * C) := by
          apply add_le_add
          · apply add_le_add
            · apply Finset.sum_le_sum
              intro i hi
              exact (norm_jet_linear (parameterLift i)
                (applyMultiplier_smooth hmg (hG i) (hPG i)) n (p, Y)).trans
                (mul_le_mul_of_nonneg_left (hGb i) (norm_nonneg _))
            · exact (norm_jet_linear (torusLiftX (P := P))
                (applyMultiplier_smooth hmg.mulX hf hp) n (p, Y)).trans
                (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
          · exact (norm_jet_linear (torusLiftY (P := P))
              (applyMultiplier_smooth hmg.mulY hf hp) n (p, Y)).trans
              (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
        _ = _ := by
          rw [jointSquareConstant]
          have hs : (∑ i : BasisIndex P, ‖parameterLift i‖ *
              (jointSquareConstant (P := P) n l * B *
                (‖(parameterBasis i, (0 : Plane))‖ * C))) =
              (∑ i : BasisIndex P, ‖parameterLift i‖ * ‖(parameterBasis i, (0 : Plane))‖) *
                jointSquareConstant (P := P) n l * B * C := by
            simp only [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro i hi
            ring
          rw [hs]
          ring

theorem applyMultiplier_finiteJets_square (n l : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (m : Frequency → ℂ) (B : ℝ), 0 ≤ B →
      SquareBound m l B → PolynomialGrowth m →
      ∀ (f : Source P) (S : Set P) (C : ℝ), ContDiff ℝ ∞ f → Periodic f → 0 ≤ C →
        JetBound f S (n + l + 2) C → JetBound (applyMultiplier m f) S n (K * B * C) := by
  let K := ∑ j ∈ Finset.range (n + 1), jointSquareConstant (P := P) j l
  have hK : 0 ≤ K := Finset.sum_nonneg (fun j hj => jointSquareConstant_nonneg j l)
  refine ⟨K, hK, ?_⟩
  intro m B hB hm hmg f S C hf hp hC h j hj p hps Y
  apply (norm_jet_applyMultiplier_le_square j l hB hm hf hp hC
    (h.mono_order (by omega)) hmg p hps Y).trans
  have hjK : jointSquareConstant (P := P) j l ≤ K :=
    Finset.single_le_sum (fun k hk => jointSquareConstant_nonneg k l)
      (Finset.mem_range.mpr (by omega))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hjK hB) hC

/-- Same directional inverse and same assumptions as the certified
three-derivative statement, with the budget n+2. Integrated theorem; independent CI is required. -/
theorem inverse_finiteJets_two (d : Direction) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : Source P) (S : Set P) (C : ℝ),
      ContDiff ℝ ∞ f → Periodic f → 0 ≤ C →
      JetBound f S (n + 2) C → JetBound (inverse d f) S n (K * C) := by
  let D : ℝ := ‖omega⁻¹‖ ^ 2 * (3 * NavierStokes.TwoDerivative.TwoDerivativeBall.shellConstant)
  let B : ℝ := Real.sqrt D
  have hD : 0 ≤ D := by
    simpa only [D, Finset.sum_empty] using
      NavierStokes.TwoDerivative.TwoDerivativeBall.finite_multiplier_square_bound d (∅ : Finset Frequency)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hm : SquareBound (multiplier d) 0 B := by
    intro s
    have hs := NavierStokes.TwoDerivative.TwoDerivativeBall.finite_multiplier_square_bound d s
    simpa only [B, Real.sq_sqrt hD, D, zero_add] using hs
  obtain ⟨K, hK, hb⟩ := applyMultiplier_finiteJets_square (P := P) n 0
  refine ⟨K * B, mul_nonneg hK hB, ?_⟩
  intro f S C hf hp hC h
  exact hb (multiplier d) B hB hm (inverseMultiplier_growth d) f S C hf hp hC
    (by simpa only [Nat.add_zero] using h)


end NavierStokes.TwoDerivative.TwoDerivativeJets

namespace NavierStokes.SmoothFamilyTorusInverse

open Set TorusInverse
open scoped ContDiff

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- The directional inverse loses only two joint derivatives on smooth periodic
families. The bound is uniform in the source and parameter set. -/
theorem inverse_finiteJets_two (d : Direction) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : Source P) (S : Set P) (C : ℝ),
      ContDiff ℝ ∞ f → Periodic f → 0 ≤ C →
      JetBound f S (n + 2) C → JetBound (inverse d f) S n (K * C) :=
  NavierStokes.TwoDerivative.TwoDerivativeJets.inverse_finiteJets_two (P := P) d n

end NavierStokes.SmoothFamilyTorusInverse
