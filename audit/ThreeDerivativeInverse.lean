import NavierStokes.SmoothFamilyTorusInverse
import Mathlib.Analysis.Real.Sqrt

/-!
# NS-002: quadratic Fourier control (Stage III)

Stage IIIa (the first three lemmas) was certified in run 48290760563.
Stage IIIb is a separate candidate awaiting compilation. This module changes no upstream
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

/-! ## Stage IIIb: actual periodic functions supply the quadratic bound -/

open Topology
local instance : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩

/-- Descend the actual continuous periodic function, not just its coefficients.
Continuity follows from the product of the two open quotient maps. -/
theorem exists_continuous_torus_lift {f : Plane → ℂ}
    (hc : Continuous f) (hp : UnitPeriodic f) :
    ∃ g : C(Torus, ℂ), torusLift g = f := by
  let g : Torus → ℂ := fun z =>
    f ((AddCircle.equivIco (1 : ℝ) 0 z.1 : ℝ),
       (AddCircle.equivIco (1 : ℝ) 0 z.2 : ℝ))
  let π : Plane → Torus :=
    Prod.map (fun x : ℝ => (x : UnitAddCircle)) (fun x : ℝ => (x : UnitAddCircle))
  have hq : IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle)) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  have he (x : ℝ) :
      (AddCircle.equivIco (1 : ℝ) 0 (x : UnitAddCircle) : ℝ) = Int.fract x := by
    simpa only [div_one, mul_one] using AddCircle.coe_equivIco_mk_apply (p := (1 : ℝ)) x
  have hl : g ∘ π = f := by
    funext x
    change f ((AddCircle.equivIco (1 : ℝ) 0 (x.1 : UnitAddCircle) : ℝ),
      (AddCircle.equivIco (1 : ℝ) 0 (x.2 : UnitAddCircle) : ℝ)) = f x
    simp only [he]
    have h := hp x (-⌊x.1⌋, -⌊x.2⌋)
    change f (x.1 + ((-⌊x.1⌋ : ℤ) : ℝ), x.2 + ((-⌊x.2⌋ : ℤ) : ℝ)) = f x at h
    simpa only [Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor] using h
  have hg : Continuous g := (hq.prodMap hq).isQuotientMap.continuous_iff.mpr (by
    change Continuous (g ∘ π)
    rw [hl]
    exact hc)
  exact ⟨⟨g, hg⟩, hl⟩

/-- Bessel on the plane's actual coefficients, using only a unit-square bound. -/
theorem plane_coefficient_square_sum_le {f : Plane → ℂ}
    (hc : Continuous f) (hp : UnitPeriodic f) {C : ℝ}
    (hb : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ‖f (x, y)‖ ≤ C)
    (s : Finset Frequency) :
    ∑ k ∈ s, ‖coefficient f k‖ ^ 2 ≤ C ^ 2 := by
  obtain ⟨g, hg⟩ := exists_continuous_torus_lift hc hp
  have hbound (z : Torus) : ‖g z‖ ≤ C := by
    let x := AddCircle.equivIco (1 : ℝ) 0 z.1
    let y := AddCircle.equivIco (1 : ℝ) 0 z.2
    have hx : (x : ℝ) ∈ Icc (0 : ℝ) 1 := by
      exact Ico_subset_Icc_self (by simpa only [zero_add] using x.property)
    have hy : (y : ℝ) ∈ Icc (0 : ℝ) 1 := by
      exact Ico_subset_Icc_self (by simpa only [zero_add] using y.property)
    have he : torusLift g ((x : ℝ), (y : ℝ)) = g z := by
      simp [torusLift, x, y]
    rw [← he, hg]
    exact hb x hx y hy
  simpa only [← coefficient_lift_eq_torus g, hg] using
    torus_coefficient_square_sum_le g hbound s

/-- Preserve the coefficient of the derivative before estimating its norm. -/
theorem first_frequency_moment_le_jet {f : Plane → ℂ}
    (hf : ContDiff ℝ ∞ f) (hp : UnitPeriodic f) {k : Frequency}
    (hk : k.1 ≠ 0) (q : ℕ) :
    |(k.1 : ℝ)| ^ q * ‖coefficient f k‖ ≤ ‖coefficient (xJet q f) k‖ := by
  have hsymbol : omega * (k.1 : ℂ) ≠ 0 :=
    mul_ne_zero omega_ne_zero (by exact_mod_cast hk)
  have hident : (omega * (k.1 : ℂ)) ^ q * coefficient f k =
      coefficient (xJet q f) k := by
    rw [coefficient_xJet hf hp hk q, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hsymbol, one_pow, one_mul]
  have hn := congrArg norm hident
  simp only [norm_mul, norm_pow, Complex.norm_intCast] at hn
  have hfreq : |(k.1 : ℝ)| ≤ ‖omega‖ * |(k.1 : ℝ)| := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right norm_omega_ge_one (abs_nonneg (k.1 : ℝ))
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) hfreq q) (norm_nonneg _)).trans_eq hn

/-- The dominant-coordinate split yields a pointwise square bound whose
three terms are actual Fourier coefficients of the function and its jets. -/
theorem coefficient_weighted_square_le {f : Plane → ℂ}
    (hf : ContDiff ℝ ∞ f) (hp : UnitPeriodic f) (q : ℕ) (k : Frequency) :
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
        (first_frequency_moment_le_jet hf hp hne q)
    · linarith [sq_nonneg a, sq_nonneg c]
  · refine hs (v := c) ?_ ?_
    · have hswap : (k.2, k.1) ≠ (0 : Frequency) := by
        intro h
        exact hk (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      have hne := dominant_coordinate_ne_zero hswap hdom
      have h := weight_moment_of_dominant hne hdom
        (norm_nonneg (coefficient (swapFunction f) (k.2, k.1)))
        (first_frequency_moment_le_jet (swapFunction_smooth hf)
          (swapFunction_periodic hp) hne q)
      rw [← coefficient_swap hf.continuous k] at h
      have hw : weight (k.2, k.1) = weight k := by unfold weight; dsimp; ring
      simpa only [hw, a, c, D] using h
    · linarith [sq_nonneg a, sq_nonneg b]

/-- Only the source and its two pure q-th derivatives on the unit square
are needed. The convenient constant 2·3^q replaces the sharper √3·3^q. -/
theorem coefficient_square_moment_bound {f : Plane → ℂ}
    (hf : ContDiff ℝ ∞ f) (hp : UnitPeriodic f) (q : ℕ) {C : ℝ}
    (hzero : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ‖f (x, y)‖ ≤ C)
    (hfirst : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ‖xJet q f (x, y)‖ ≤ C)
    (hsecond : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      ‖xJet q (swapFunction f) (x, y)‖ ≤ C)
    (s : Finset Frequency) :
    ∑ k ∈ s, (weight k ^ q * ‖coefficient f k‖) ^ 2 ≤
      (2 * (3 : ℝ) ^ q * C) ^ 2 := by
  have h0 := plane_coefficient_square_sum_le hf.continuous hp hzero s
  have h1 := plane_coefficient_square_sum_le (xJet_smooth hf q).continuous
    (xJet_periodic hp q) hfirst s
  let e : Frequency ↪ Frequency := (Equiv.prodComm ℤ ℤ).toEmbedding
  have h2' := plane_coefficient_square_sum_le
    (xJet_smooth (swapFunction_smooth hf) q).continuous
    (xJet_periodic (swapFunction_periodic hp) q) hsecond (s.map e)
  have h2 : ∑ k ∈ s, ‖coefficient (xJet q (swapFunction f)) (k.2, k.1)‖ ^ 2 ≤ C ^ 2 := by
    rw [Finset.sum_map] at h2'
    exact h2'
  calc
    _ ≤ ∑ k ∈ s, ((3 : ℝ) ^ q) ^ 2 *
        (‖coefficient f k‖ ^ 2 + ‖coefficient (xJet q f) k‖ ^ 2 +
          ‖coefficient (xJet q (swapFunction f)) (k.2, k.1)‖ ^ 2) :=
      Finset.sum_le_sum (fun k _ => coefficient_weighted_square_le hf hp q k)
    _ = ((3 : ℝ) ^ q) ^ 2 *
        ((∑ k ∈ s, ‖coefficient f k‖ ^ 2) +
          (∑ k ∈ s, ‖coefficient (xJet q f) k‖ ^ 2) +
          (∑ k ∈ s, ‖coefficient (xJet q (swapFunction f)) (k.2, k.1)‖ ^ 2)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ((3 : ℝ) ^ q) ^ 2 * (4 * C ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith [sq_nonneg C]) (sq_nonneg _)
    _ = _ := by ring

/-- The actual seminorm now costs p+2 derivatives, not p+3.
No quadratic bound is an additional hypothesis. -/
theorem coefficient_seminorm_bound_two {f : Plane → ℂ}
    (hf : ContDiff ℝ ∞ f) (hp : UnitPeriodic f) (p : ℕ) {C : ℝ}
    (hzero : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ‖f (x, y)‖ ≤ C)
    (hfirst : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ‖xJet (p + 2) f (x, y)‖ ≤ C)
    (hsecond : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      ‖xJet (p + 2) (swapFunction f) (x, y)‖ ≤ C) :
    coeffSeminorm p (coefficient f) ≤
      (2 * (3 : ℝ) ^ (p + 2) * C) * Real.sqrt (∑' k : Frequency, (weight k ^ 4)⁻¹) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hzero 0 (by norm_num) 0 (by norm_num))
  exact coefficient_seminorm_le_of_square_bound (coefficient f) p
    (by positivity) (coefficient_square_moment_bound hf hp (p + 2) hzero hfirst hsecond)

#print axioms exists_continuous_torus_lift
#print axioms plane_coefficient_square_sum_le
#print axioms first_frequency_moment_le_jet
#print axioms coefficient_weighted_square_le
#print axioms coefficient_square_moment_bound
#print axioms coefficient_seminorm_bound_two

end ProofAudit.ThreeDerivativeInverse


/-!
## Stage IIIc: joint finite jets with three derivatives of loss

The scalar Fourier estimate and all nine auxiliary lemmas passed run
48295653099 at 83d607c. The following independent candidate reuses the
previously certified induction for full parameter and torus jets, replacing
its base estimate and decreasing its derivative budget by one. No original
library statement or implementation is modified. This section must pass
Lean and the axiom check before it can be reported as certified.
-/

namespace ProofAudit.ThreeDerivativeJets

open Set Filter MeasureTheory
open NavierStokes
open NavierStokes.TorusInverse
open NavierStokes.SmoothFamilyTorusInverse
open NavierStokes.ParametricTorusInverse (PolynomialGrowth multiplierX multiplierY)
open scoped Topology ContDiff BigOperators

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [FiniteDimensional ℝ P]

omit [FiniteDimensional ℝ P] in
theorem coefficient_moment_bound_two {f : Source P} (hf : ContDiff ℝ ∞ f) (hp : Periodic f)
    {S : Set P} (l : ℕ) {C : ℝ} (h : JetBound f S (l + 2) C)
    (p : P) (hps : p ∈ S) :
    coeffSeminorm l (coefficient f p) ≤
      (2 * (3 : ℝ) ^ (l + 2) * C) * Real.sqrt (∑' k : Frequency, (weight k ^ 4)⁻¹) := by
  apply ProofAudit.ThreeDerivativeInverse.coefficient_seminorm_bound_two (slice_smooth hf p) (hp p) l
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

noncomputable def multiplierJetConstantTwo : ℕ → ℕ → ℝ
  | 0, l => (2 * (3 : ℝ) ^ (l + 2)) * Real.sqrt (∑' k : Frequency, (weight k ^ 4)⁻¹)
  | n + 1, l =>
      (∑ i : BasisIndex P, ‖parameterLift i‖ * ‖(parameterBasis i, (0 : Plane))‖) *
        multiplierJetConstantTwo n l +
      (‖torusLiftX (P := P)‖ + ‖torusLiftY (P := P)‖) * ‖omega‖ *
        multiplierJetConstantTwo n (l + 1)

theorem multiplierJetConstantTwo_nonneg (n l : ℕ) : 0 ≤ multiplierJetConstantTwo (P := P) n l := by
  induction n generalizing l with
  | zero =>
      rw [multiplierJetConstantTwo]
      exact mul_nonneg (by positivity)
        (Real.sqrt_nonneg _)
  | succ n ih =>
      rw [multiplierJetConstantTwo]
      exact add_nonneg (mul_nonneg (Finset.sum_nonneg fun i hi => by positivity) (ih l))
        (mul_nonneg (by positivity) (ih (l + 1)))

/-- The loss l+2 follows from the verified quadratic Fourier moment bound.
Parameter derivatives commute and torus derivatives increase l by one. -/
theorem norm_jet_applyMultiplier_le_two (n l : ℕ) {m : Frequency → ℂ}
    {B : ℝ} (hB : 0 ≤ B) (hm : ∀ k, ‖m k‖ ≤ B * weight k ^ l)
    {f : Source P} (hf : ContDiff ℝ ∞ f) (hp : Periodic f)
    {S : Set P} {C : ℝ} (hC : 0 ≤ C) (h : JetBound f S (n + l + 2) C)
    (p : P) (hps : p ∈ S) (Y : Plane) :
    ‖iteratedFDeriv ℝ n (applyMultiplier m f) (p, Y)‖ ≤
      multiplierJetConstantTwo (P := P) n l * B * C := by
  have hmg : PolynomialGrowth m := ⟨l, B, hB, hm⟩
  induction n generalizing l m B f C with
  | zero =>
      rw [norm_iteratedFDeriv_zero]
      have ha := SmoothFourierData.rapid_coefficient (slice_smooth hf p) (hp p)
      have hb : coeffSeminorm 0 (fun k => m k * coefficient f p k) ≤
          B * coeffSeminorm l (coefficient f p) := by
        have hb' : ∀ k, ‖m k * coefficient f p k‖ ≤
            B * (weight k ^ l * ‖coefficient f p k‖) := by
          intro k
          rw [norm_mul]
          exact (mul_le_mul_of_nonneg_right (hm k) (norm_nonneg _)).trans_eq (by ring)
        have hh := (multiplied_coeff_rapid hmg hf hp p).summable_norm.tsum_le_tsum hb'
          ((ha l).mul_left B)
        simpa only [coeffSeminorm, pow_zero, one_mul, tsum_mul_left] using hh
      calc
        _ ≤ coeffSeminorm 0 (fun k => m k * coefficient f p k) :=
          norm_series_le (multiplied_coeff_rapid hmg hf hp p) Y
        _ ≤ B * coeffSeminorm l (coefficient f p) := hb
        _ ≤ B * ((2 * (3 : ℝ) ^ (l + 2) * C) * Real.sqrt (∑' k : Frequency, (weight k ^ 4)⁻¹)) :=
          mul_le_mul_of_nonneg_left
            (coefficient_moment_bound_two hf hp l (by simpa only [zero_add] using h) p hps) hB
        _ = _ := by simp only [multiplierJetConstantTwo]; ring
  | succ n ih =>
      let G (i : BasisIndex P) : Source P := parameterPartial (parameterBasis i) f
      have hG : ∀ i : BasisIndex P, ContDiff ℝ ∞ (G i) :=
        fun i => parameterPartial_smooth hf _
      have hPG : ∀ i : BasisIndex P, Periodic (G i) :=
        fun i => parameterPartial_periodic hp _
      have hGb : ∀ i : BasisIndex P,
          ‖iteratedFDeriv ℝ n (applyMultiplier m (G i)) (p, Y)‖ ≤
            multiplierJetConstantTwo (P := P) n l * B *
              (‖(parameterBasis i, (0 : Plane))‖ * C) := by
        intro i
        apply ih l hB hm (hG i) (hPG i) (mul_nonneg (norm_nonneg _) hC)
        · have hi := h.fixedPartial hf (parameterBasis i, (0 : Plane))
          convert! hi using 1
          omega
        · exact hmg
      have hmx : ∀ k, ‖multiplierX m k‖ ≤ (‖omega‖ * B) * weight k ^ (l + 1) := by
        intro k
        rw [multiplierX, norm_mul]
        calc
          _ ≤ (‖omega‖ * weight k) * (B * weight k ^ l) :=
            mul_le_mul (norm_freqX_le k) (hm k) (norm_nonneg _)
              (mul_nonneg (norm_nonneg _) (weight_pos k).le)
          _ = _ := by rw [pow_succ]; ring
      have hmy : ∀ k, ‖multiplierY m k‖ ≤ (‖omega‖ * B) * weight k ^ (l + 1) := by
        intro k
        rw [multiplierY, norm_mul]
        calc
          _ ≤ (‖omega‖ * weight k) * (B * weight k ^ l) :=
            mul_le_mul (norm_freqY_le k) (hm k) (norm_nonneg _)
              (mul_nonneg (norm_nonneg _) (weight_pos k).le)
          _ = _ := by rw [pow_succ]; ring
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
              (multiplierJetConstantTwo (P := P) n l * B *
                (‖(parameterBasis i, (0 : Plane))‖ * C))) +
            ‖torusLiftX (P := P)‖ *
              (multiplierJetConstantTwo (P := P) n (l + 1) * (‖omega‖ * B) * C) +
            ‖torusLiftY (P := P)‖ *
              (multiplierJetConstantTwo (P := P) n (l + 1) * (‖omega‖ * B) * C) := by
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
          rw [multiplierJetConstantTwo]
          have hs : (∑ i : BasisIndex P, ‖parameterLift i‖ *
              (multiplierJetConstantTwo (P := P) n l * B *
                (‖(parameterBasis i, (0 : Plane))‖ * C))) =
              (∑ i : BasisIndex P, ‖parameterLift i‖ * ‖(parameterBasis i, (0 : Plane))‖) *
                multiplierJetConstantTwo (P := P) n l * B * C := by
            simp only [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro i hi
            ring
          rw [hs]
          ring

theorem applyMultiplier_finiteJets_two (n l : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (m : Frequency → ℂ) (B : ℝ), 0 ≤ B →
      (∀ k, ‖m k‖ ≤ B * weight k ^ l) →
      ∀ (f : Source P) (S : Set P) (C : ℝ), ContDiff ℝ ∞ f → Periodic f → 0 ≤ C →
        JetBound f S (n + l + 2) C → JetBound (applyMultiplier m f) S n (K * B * C) := by
  let K := ∑ j ∈ Finset.range (n + 1), multiplierJetConstantTwo (P := P) j l
  have hK : 0 ≤ K := Finset.sum_nonneg (fun j hj => multiplierJetConstantTwo_nonneg j l)
  refine ⟨K, hK, ?_⟩
  intro m B hB hm f S C hf hp hC h j hj p hps Y
  apply (norm_jet_applyMultiplier_le_two j l hB hm hf hp hC
    (h.mono_order (by omega)) p hps Y).trans
  have hjK : multiplierJetConstantTwo (P := P) j l ≤ K :=
    Finset.single_le_sum (fun k hk => multiplierJetConstantTwo_nonneg k l)
      (Finset.mem_range.mpr (by omega))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hjK hB) hC

/-- Uniform full-tensor bound with three joint derivatives lost. The
constant is chosen before the source, parameter set, or input bound. -/
theorem inverse_finiteJets_three (d : Direction) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : Source P) (S : Set P) (C : ℝ),
      ContDiff ℝ ∞ f → Periodic f → 0 ≤ C →
      JetBound f S (n + 3) C → JetBound (inverse d f) S n (K * C) := by
  obtain ⟨K, hK, hb⟩ := applyMultiplier_finiteJets_two (P := P) n 1
  refine ⟨K * (6 * ‖omega⁻¹‖), by positivity, ?_⟩
  intro f S C hf hp hC h
  have hh := hb (multiplier d) (6 * ‖omega⁻¹‖) (by positivity)
    (fun k => by simpa only [pow_one] using norm_multiplier_le d k)
    f S C hf hp hC (by simpa only [Nat.add_assoc] using h)
  exact hh

#print axioms coefficient_moment_bound_two
#print axioms norm_jet_applyMultiplier_le_two
#print axioms applyMultiplier_finiteJets_two
#print axioms inverse_finiteJets_three

end ProofAudit.ThreeDerivativeJets
