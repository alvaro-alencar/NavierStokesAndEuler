import NavierStokes.TwoDerivative.TwoDerivativeJets
import NavierStokes.GaugeAliasDecay

/-!
# Direct powers of the torus inverse: an isolated candidate

The already certified weighted square budget and pointwise order-one bound
suffice for every positive integer power. No new lattice estimate is assumed.
-/
noncomputable section
namespace ProofAudit.DirectInversePowers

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
not n+2*r. The identification with the iterated IBP source is a separate
obligation; this statement refers to the actual Fourier multiplier. -/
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

section RadialBridge

open NavierStokes.JetBounds NavierStokes.UniformFourierAlias
open NavierStokes.GaugeAliasDecay (fiberShell)

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [FiniteDimensional ℝ S]

noncomputable def radialJet (f : ℝ × (S × Plane) → ℂ) : ℕ → ℝ × (S × Plane) → ℂ
  | 0 => f
  | p + 1 => RadialAlias.slowDeriv (radialJet f p)

omit [FiniteDimensional ℝ S] in
theorem radialJet_smooth {f : ℝ × (S × Plane) → ℂ} (hf : ContDiff ℝ ∞ f) (p : ℕ) :
    ContDiff ℝ ∞ (radialJet f p) := by
  induction p with
  | zero => exact hf
  | succ p ih =>
    exact TransportPrimitive.fixedDeriv_contDiff ih (1, 0)

omit [FiniteDimensional ℝ S] in
theorem radialJet_periodic {f : ℝ × (S × Plane) → ℂ}
    (hf : ContDiff ℝ ∞ f) (hp : Periodic (toProduct f)) (p : ℕ) :
    Periodic (toProduct (radialJet f p)) := by
  induction p with
  | zero => exact hp
  | succ p ih =>
    rw [radialJet, toProduct_slowDeriv (radialJet_smooth hf p)]
    exact parameterPartial_periodic ih (1, 0)

omit [FiniteDimensional ℝ S] in
theorem radialJet_bound {f : ℝ × (S × Plane) → ℂ} (hf : ContDiff ℝ ∞ f)
    {A : Set (ℝ × (S × Plane))} {C : ℝ} (p m : ℕ)
    (h : FiniteJetBound (m + p) f A C) :
    FiniteJetBound m (radialJet f p) A C := by
  induction p generalizing m with
  | zero => simpa only [Nat.add_zero, radialJet] using h
  | succ p ih =>
    have hh : FiniteJetBound (m + 1 + p) f A C := h.of_le (by omega)
    have hprev := ih (m + 1) hh
    exact finiteJetBound_fixedPartial (radialJet_smooth hf p) hprev
      ((1 : ℝ), (0 : S × Plane)) (by simp)

/-- The actual interleaved IBP source equals the direct multiplier power
applied to the actual repeated slow derivative. No global commutation
hypothesis on nonsmooth functions is introduced. -/
theorem toProduct_sourceJet_power (d : Direction) {a b : ℝ}
    {f : ℝ × (S × Plane) → ℂ} (hf : Admissible a b f) (p : ℕ) :
    toProduct (RadialAlias.sourceJet (familyInverse d) f p) =
      applyMultiplier (fun k => multiplier d k ^ p) (toProduct (radialJet f p)) := by
  induction p with
  | zero =>
    rw [RadialAlias.sourceJet_zero, radialJet]
    funext z
    change toProduct f z =
      series (fun k => multiplier d k ^ 0 * coefficient (toProduct f) z.1 k) z.2
    simp only [pow_zero, one_mul]
    exact (SmoothFourierData.series_coefficient (slice_smooth (toProduct_smooth hf.1) z.1)
      (hf.2.1 z.1) z.2).symm
  | succ p ih =>
    have hgood := sourceJet_mem (Admissible a b) (familyInverse d)
      (fun _ hh => admissible_step d hh) p hf
    have hi := familyInverse_smooth d hgood.1 hgood.2.1
    rw [RadialAlias.sourceJet_succ, toProduct_slowDeriv hi]
    have he : toProduct (familyInverse d (RadialAlias.sourceJet (familyInverse d) f p)) =
        inverse d (toProduct (RadialAlias.sourceJet (familyInverse d) f p)) :=
      toProduct_fromProduct _
    rw [he, ih, inverse_applyMultiplier (inverse_power_growth d p) d
      (toProduct_smooth (radialJet_smooth hf.1 p)) (radialJet_periodic hf.1 hf.2.1 p)]
    have hpow : (fun k => multiplier d k * multiplier d k ^ p) =
        (fun k => multiplier d k ^ (p + 1)) := by
      funext k
      rw [pow_succ']
    rw [hpow, parameterPartial_applyMultiplier (inverse_power_growth d (p + 1))
      (toProduct_smooth (radialJet_smooth hf.1 p)) (radialJet_periodic hf.1 hf.2.1 p)]
    rw [radialJet, toProduct_slowDeriv (radialJet_smooth hf.1 p)]

theorem sourceJet_finiteJets_fiber_direct (d : Direction) (a b : ℝ) (p m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : ℝ × (S × Plane) → ℂ), Admissible a b f →
      ∀ C : ℝ, 0 ≤ C → ∀ s : S,
      FiniteJetBound (m + 2 * p + 1) f (fiberShell a b s) C →
      FiniteJetBound m (RadialAlias.sourceJet (familyInverse d) f p) (fiberShell a b s) (K * C) := by
  cases p with
  | zero =>
    refine ⟨1, zero_le_one, ?_⟩
    intro f hf C hC s h
    simpa only [RadialAlias.sourceJet_zero, one_mul] using h.of_le (show m ≤ m + 2 * 0 + 1 by omega)
  | succ l =>
    obtain ⟨K, hK, hb⟩ := inverse_power_finiteJets (P := ℝ × S) d m l
    refine ⟨K, hK, ?_⟩
    intro f hf C hC s h
    have hrad : FiniteJetBound (m + l + 2) (radialJet f (l + 1)) (fiberShell a b s) C :=
      radialJet_bound hf.1 (l + 1) (m + l + 2) (h.of_le (by omega))
    have hin : JetBound (toProduct (radialJet f (l + 1))) (Icc a b ×ˢ ({s} : Set S))
        (m + l + 2) C := by
      intro j hj q hq Y
      rw [norm_iteratedFDeriv_toProduct]
      exact hrad j hj (q.1, (q.2, Y)) ⟨hq.1, Set.mem_singleton_iff.mp hq.2⟩
    have hout := hb (toProduct (radialJet f (l + 1))) (Icc a b ×ˢ ({s} : Set S)) C
      (toProduct_smooth (radialJet_smooth hf.1 (l + 1)))
      (radialJet_periodic hf.1 hf.2.1 (l + 1)) hC hin
    have he := congrArg fromProduct (toProduct_sourceJet_power d hf (l + 1))
    simp only [fromProduct_toProduct] at he
    intro j hj z hz
    rw [he, norm_iteratedFDeriv_fromProduct]
    exact hout j hj (z.1, z.2.1) ⟨hz.1, Set.mem_singleton_iff.mpr hz.2⟩ z.2.2

end RadialBridge

section ActualIntegrals

open NavierStokes.JetBounds NavierStokes.UniformFourierAlias
open NavierStokes.GaugeAliasDecay (fiberShell)
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

theorem totalIntegral_finiteJets_fiber_direct (d : Direction) {a b : ℝ}
    (hab : a ≤ b) (m p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : GaugeAliasDecay.Point S → ℂ), Admissible a b f →
      ∀ C : ℝ, 0 ≤ C → ∀ s : S,
      FiniteJetBound (m + 2 * p + 1) f (fiberShell a b s) C →
      ∀ M : ℝ, M ≠ 0 → ∀ j ≤ m, ∀ z : GaugeAliasDecay.Point S, z.2.1 = s →
        ‖iteratedFDeriv ℝ j (TransportPrimitive.totalIntegral M ((0 : S), vector d) f) z‖ ≤
          K * C * (|M|⁻¹) ^ p := by
  obtain ⟨B, hB, hb⟩ := sourceJet_finiteJets_fiber_direct (S := S) d a b p m
  refine ⟨B * (b - a), mul_nonneg hB (sub_nonneg.mpr hab), ?_⟩
  intro f hf C hC s hsource M hM j hj z hz
  have hgood (n : ℕ) := sourceJet_mem (Admissible a b) (familyInverse d)
    (fun _ hh => admissible_step d hh) n hf
  have hg := hgood p
  have hbound := hb f hf C hC s hsource
  have heq : TransportPrimitive.totalIntegral M ((0 : S), vector d) f = fun z =>
      (-M⁻¹) ^ p • TransportPrimitive.totalIntegral M ((0 : S), vector d)
        (RadialAlias.sourceJet (familyInverse d) f p) z := by
    funext w
    rw [TransportPrimitive.totalIntegral_eq_wholeAlias hf.1.continuous hf.2.2.2,
      TransportPrimitive.totalIntegral_eq_wholeAlias hg.1.continuous hg.2.2.2]
    exact RadialAlias.wholeAlias_sourceJet (familyInverse d) f p hM
      (fun n _ => (familyInverse_smooth d (hgood n).1 (hgood n).2.1).of_le (by simp))
      (fun n _ => familyInverse_supported d (hgood n).2.2.2)
      (fun n _ => familyInverse_solves d (hgood n).1 (hgood n).2.1 (hgood n).2.2.1)
  rw [heq, iteratedFDeriv_const_smul_apply'
    ((TransportPrimitive.totalIntegral_contDiff hg.1 hg.2.2.2).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)).contDiffAt]
  have hn := norm_smul ((-M⁻¹) ^ p : ℝ)
    (iteratedFDeriv ℝ j (TransportPrimitive.totalIntegral M ((0 : S), vector d)
      (RadialAlias.sourceJet (familyInverse d) f p)) z)
  rw [hn, Real.norm_eq_abs, abs_pow, abs_neg, abs_inv, mul_comm]
  have hnorm := PhysicalMeanDomain.totalIntegral_jet_bound_fiber (M := M) hab (vector d)
    hg.1 hg.2.2.2 j z (B * C) (fun R hR Y => hbound j hj (R, (z.2.1, Y)) ⟨hR, hz⟩)
  calc
    _ ≤ (B * C * (b - a)) * (|M|⁻¹) ^ p :=
      mul_le_mul_of_nonneg_right hnorm (by positivity)
    _ = _ := by ring

theorem real_totalIntegral_finiteJets_fiber_direct (d : Direction) {a b : ℝ}
    (hab : a ≤ b) (m p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : GaugeAliasDecay.Point S → ℝ), ContDiff ℝ ∞ f → SourcePeriodic f →
      (∀ q, sourceMean f q = 0) → RadialAlias.RadiallySupported a b f →
      ∀ C : ℝ, 0 ≤ C → ∀ s : S,
      FiniteJetBound (m + 2 * p + 1) f (fiberShell a b s) C →
      ∀ M : ℝ, M ≠ 0 → ∀ j ≤ m, ∀ z : GaugeAliasDecay.Point S, z.2.1 = s →
        ‖iteratedFDeriv ℝ j (TransportPrimitive.totalIntegral M ((0 : S), vector d) f) z‖ ≤
          K * C * (|M|⁻¹) ^ p := by
  obtain ⟨K, hK, hb⟩ := totalIntegral_finiteJets_fiber_direct (S := S) d hab m p
  refine ⟨K, hK, ?_⟩
  intro f hf hp hm hs C hC s hsource M hM j hj z hz
  rw [← norm_iteratedFDeriv_totalIntegral_complexify hf hs]
  apply hb (complexify f) (admissible_complexify hf hp hm hs) C hC s _ M hM j hj z hz
  intro i hi x hx
  rw [norm_iteratedFDeriv_complexify hf]
  exact hsource i hi x hx

end ActualIntegrals

end ProofAudit.DirectInversePowers

#print axioms ProofAudit.DirectInversePowers.squareBound_mul_linear
#print axioms ProofAudit.DirectInversePowers.squareBound_positive_powers
#print axioms ProofAudit.DirectInversePowers.inverse_power_growth
#print axioms ProofAudit.DirectInversePowers.inverse_power_squareBound
#print axioms ProofAudit.DirectInversePowers.inverse_power_finiteJets

#print axioms ProofAudit.DirectInversePowers.torusMode_mul
#print axioms ProofAudit.DirectInversePowers.torusCoefficient_series
#print axioms ProofAudit.DirectInversePowers.planeCoefficient_series
#print axioms ProofAudit.DirectInversePowers.coefficient_applyMultiplier
#print axioms ProofAudit.DirectInversePowers.inverse_applyMultiplier
#print axioms ProofAudit.DirectInversePowers.radialJet_smooth
#print axioms ProofAudit.DirectInversePowers.radialJet_periodic
#print axioms ProofAudit.DirectInversePowers.radialJet_bound
#print axioms ProofAudit.DirectInversePowers.toProduct_sourceJet_power
#print axioms ProofAudit.DirectInversePowers.sourceJet_finiteJets_fiber_direct
#print axioms ProofAudit.DirectInversePowers.totalIntegral_finiteJets_fiber_direct
#print axioms ProofAudit.DirectInversePowers.real_totalIntegral_finiteJets_fiber_direct
