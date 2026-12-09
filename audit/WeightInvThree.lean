import NavierStokes.SmoothFamilyTorusInverse

/-!
# NS-001 — Candidate for a four-derivative directional inverse estimate

This file is deliberately outside the upstream library globs. It is an
research file. Stage I was certified by Lean at commit d66f2911 (Actions run
48219769373); Stage II below is a separate candidate awaiting verification.
The original lemmas are untouched.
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


/-!
# Stage II: transfer the verified lattice improvement to full joint jets

Adapted from NavierStokes/SmoothFamilyTorusInverse.lean, upstream commit
f9e8bc5b38b6e212696e8a30e3e91517af887bbd, lines 688–875, under the
repository's existing license. The original module is unchanged.

The new constants and proof names are isolated. The induction uses the
same parameter and torus derivative operators. Only the base majorant
and the resulting loss are changed. No extra assumptions on the source,
parameter set, direction, or multiplier are introduced.
Stage II audit: run 48220439523 failed at multiplierJetConstantThree_nonneg.
The base case now proves nonnegativity of the infinite sum term by term,
using weight_pos, pow_nonneg, inv_nonneg, and tsum_nonneg. No theorem
statement is changed. A fresh clean check is required; the failed run
contained sorryAx in the two downstream declarations.
-/

namespace ProofAudit.FourDerivativeInverse

open Set Filter MeasureTheory
open NavierStokes
open NavierStokes.TorusInverse
open NavierStokes.SmoothFamilyTorusInverse
open NavierStokes.ParametricTorusInverse (PolynomialGrowth multiplierX multiplierY)
open scoped Topology ContDiff BigOperators

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [FiniteDimensional ℝ P]

omit [FiniteDimensional ℝ P] in
theorem coefficient_moment_bound_three {f : Source P} (hf : ContDiff ℝ ∞ f) (hp : Periodic f)
    {S : Set P} (l : ℕ) {C : ℝ} (h : JetBound f S (l + 3) C)
    (p : P) (hps : p ∈ S) :
    coeffSeminorm l (coefficient f p) ≤
      (3 ^ (l + 3) * C) * ∑' k : Frequency, (weight k ^ 3)⁻¹ := by
  apply ProofAudit.WeightInvThree.coefficient_seminorm_bound_three (slice_smooth hf p) (hp p) l
  · intro x hx y hy
    simpa only [slice, norm_iteratedFDeriv_zero] using h 0 (by omega) p hps (x, y)
  · intro x hx y hy
    rw [← slice_torusXJet hf (l + 3) p]
    exact (norm_torusXJet_le hf (l + 3) (p, (x, y))).trans
      (h (l + 3) le_rfl p hps (x, y))
  · intro x hx y hy
    change ‖SmoothFourierData.xJet (l + 3) (slice (swapTorus f) p) (x, y)‖ ≤ C
    rw [← slice_torusXJet (swapTorus_smooth hf) (l + 3) p]
    apply (norm_torusXJet_le (swapTorus_smooth hf) (l + 3) (p, (x, y))).trans
    rw [norm_jet_swapTorus]
    exact h (l + 3) le_rfl p hps (y, x)

noncomputable def multiplierJetConstantThree : ℕ → ℕ → ℝ
  | 0, l => 3 ^ (l + 3) * ∑' k : Frequency, (weight k ^ 3)⁻¹
  | n + 1, l =>
      (∑ i : BasisIndex P, ‖parameterLift i‖ * ‖(parameterBasis i, (0 : Plane))‖) *
        multiplierJetConstantThree n l +
      (‖torusLiftX (P := P)‖ + ‖torusLiftY (P := P)‖) * ‖omega‖ *
        multiplierJetConstantThree n (l + 1)

theorem multiplierJetConstantThree_nonneg (n l : ℕ) : 0 ≤ multiplierJetConstantThree (P := P) n l := by
  induction n generalizing l with
  | zero =>
      rw [multiplierJetConstantThree]
      exact mul_nonneg (by positivity)
        (tsum_nonneg fun k => inv_nonneg.mpr (pow_nonneg (weight_pos k).le 3))
  | succ n ih =>
      rw [multiplierJetConstantThree]
      exact add_nonneg (mul_nonneg (Finset.sum_nonneg fun i hi => by positivity) (ih l))
        (mul_nonneg (by positivity) (ih (l + 1)))

/-- The loss l+3 comes only from the order-l multiplier and the summable
two-dimensional lattice majorant; it does not grow with jet order. -/
theorem norm_jet_applyMultiplier_le_three (n l : ℕ) {m : Frequency → ℂ}
    {B : ℝ} (hB : 0 ≤ B) (hm : ∀ k, ‖m k‖ ≤ B * weight k ^ l)
    {f : Source P} (hf : ContDiff ℝ ∞ f) (hp : Periodic f)
    {S : Set P} {C : ℝ} (hC : 0 ≤ C) (h : JetBound f S (n + l + 3) C)
    (p : P) (hps : p ∈ S) (Y : Plane) :
    ‖iteratedFDeriv ℝ n (applyMultiplier m f) (p, Y)‖ ≤
      multiplierJetConstantThree (P := P) n l * B * C := by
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
        _ ≤ B * ((3 ^ (l + 3) * C) * ∑' k : Frequency, (weight k ^ 3)⁻¹) :=
          mul_le_mul_of_nonneg_left
            (coefficient_moment_bound_three hf hp l (by simpa only [zero_add] using h) p hps) hB
        _ = _ := by simp only [multiplierJetConstantThree]; ring
  | succ n ih =>
      let G (i : BasisIndex P) : Source P := parameterPartial (parameterBasis i) f
      have hG : ∀ i : BasisIndex P, ContDiff ℝ ∞ (G i) :=
        fun i => parameterPartial_smooth hf _
      have hPG : ∀ i : BasisIndex P, Periodic (G i) :=
        fun i => parameterPartial_periodic hp _
      have hGb : ∀ i : BasisIndex P,
          ‖iteratedFDeriv ℝ n (applyMultiplier m (G i)) (p, Y)‖ ≤
            multiplierJetConstantThree (P := P) n l * B *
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
      have hbshift : JetBound f S (n + (l + 1) + 3) C := by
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
              (multiplierJetConstantThree (P := P) n l * B *
                (‖(parameterBasis i, (0 : Plane))‖ * C))) +
            ‖torusLiftX (P := P)‖ *
              (multiplierJetConstantThree (P := P) n (l + 1) * (‖omega‖ * B) * C) +
            ‖torusLiftY (P := P)‖ *
              (multiplierJetConstantThree (P := P) n (l + 1) * (‖omega‖ * B) * C) := by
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
          rw [multiplierJetConstantThree]
          have hs : (∑ i : BasisIndex P, ‖parameterLift i‖ *
              (multiplierJetConstantThree (P := P) n l * B *
                (‖(parameterBasis i, (0 : Plane))‖ * C))) =
              (∑ i : BasisIndex P, ‖parameterLift i‖ * ‖(parameterBasis i, (0 : Plane))‖) *
                multiplierJetConstantThree (P := P) n l * B * C := by
            simp only [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro i hi
            ring
          rw [hs]
          ring

theorem applyMultiplier_finiteJets_three (n l : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (m : Frequency → ℂ) (B : ℝ), 0 ≤ B →
      (∀ k, ‖m k‖ ≤ B * weight k ^ l) →
      ∀ (f : Source P) (S : Set P) (C : ℝ), ContDiff ℝ ∞ f → Periodic f → 0 ≤ C →
        JetBound f S (n + l + 3) C → JetBound (applyMultiplier m f) S n (K * B * C) := by
  let K := ∑ j ∈ Finset.range (n + 1), multiplierJetConstantThree (P := P) j l
  have hK : 0 ≤ K := Finset.sum_nonneg (fun j hj => multiplierJetConstantThree_nonneg j l)
  refine ⟨K, hK, ?_⟩
  intro m B hB hm f S C hf hp hC h j hj p hps Y
  apply (norm_jet_applyMultiplier_le_three j l hB hm hf hp hC
    (h.mono_order (by omega)) p hps Y).trans
  have hjK : multiplierJetConstantThree (P := P) j l ≤ K :=
    Finset.single_le_sum (fun k hk => multiplierJetConstantThree_nonneg k l)
      (Finset.mem_range.mpr (by omega))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hjK hB) hC

/-- Uniform full-tensor bound with four joint derivatives lost. The
constant is chosen before the source, parameter set, or input bound. -/
theorem inverse_finiteJets_four (d : Direction) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : Source P) (S : Set P) (C : ℝ),
      ContDiff ℝ ∞ f → Periodic f → 0 ≤ C →
      JetBound f S (n + 4) C → JetBound (inverse d f) S n (K * C) := by
  obtain ⟨K, hK, hb⟩ := applyMultiplier_finiteJets_three (P := P) n 1
  refine ⟨K * (6 * ‖omega⁻¹‖), by positivity, ?_⟩
  intro f S C hf hp hC h
  have hh := hb (multiplier d) (6 * ‖omega⁻¹‖) (by positivity)
    (fun k => by simpa only [pow_one] using norm_multiplier_le d k)
    f S C hf hp hC (by simpa only [Nat.add_assoc] using h)
  exact hh

#print axioms coefficient_moment_bound_three
#print axioms norm_jet_applyMultiplier_le_three
#print axioms applyMultiplier_finiteJets_three
#print axioms inverse_finiteJets_four

end ProofAudit.FourDerivativeInverse
