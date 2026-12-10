import NavierStokes.Research.ZeroLossCentering
import NavierStokes.Research.DirectInversePowers

/-!
# Combined finite-order integration by parts

The budget m + 2*p + min p 1 is m + 2*p + 1 for positive p and m for p=0.
The existing physical operators and all hypotheses are unchanged.
This research module does not yet replace the production call sites.
-/

noncomputable section
open Set Filter Function MeasureTheory
open scoped ContDiff Interval Topology BigOperators

namespace ProofAudit.CombinedIBP

open NavierStokes
open NavierStokes.TorusInverse NavierStokes.JetBounds NavierStokes.UniformFourierAlias
open NavierStokes.GaugeAliasDecay (Point fiberShell normalizeSource_mean_integral pressureMass_localize)
open ProofAudit.ZeroLossCentering (realCenterSource_finiteJets_zero realCenterSource_finiteJets_fiber_zero)

section FixedFiber
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

theorem sourceJet_finiteJets_fiber_sharp (d : Direction) (a b : ℝ) (p m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : ℝ × (S × Plane) → ℂ), Admissible a b f →
      ∀ C : ℝ, 0 ≤ C → ∀ s : S,
      FiniteJetBound (m + 2 * p + min p 1) f (fiberShell a b s) C →
      FiniteJetBound m (RadialAlias.sourceJet (familyInverse d) f p) (fiberShell a b s) (K * C) := by
  cases p with
  | zero =>
    simpa using (GaugeAliasDecay.sourceJet_finiteJets_fiber_loss_three (S := S) d a b 0 m)
  | succ p =>
    simpa only [show min (p + 1) 1 = 1 by omega] using
      (DirectInversePowers.sourceJet_finiteJets_fiber_direct (S := S) d a b (p + 1) m)

theorem totalIntegral_finiteJets_fiber_sharp (d : Direction) {a b : ℝ}
    (hab : a ≤ b) (m p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : GaugeAliasDecay.Point S → ℂ), Admissible a b f →
      ∀ C : ℝ, 0 ≤ C → ∀ s : S,
      FiniteJetBound (m + 2 * p + min p 1) f (fiberShell a b s) C →
      ∀ M : ℝ, M ≠ 0 → ∀ j ≤ m, ∀ z : GaugeAliasDecay.Point S, z.2.1 = s →
        ‖iteratedFDeriv ℝ j (TransportPrimitive.totalIntegral M ((0 : S), vector d) f) z‖ ≤
          K * C * (|M|⁻¹) ^ p := by
  obtain ⟨B, hB, hb⟩ := sourceJet_finiteJets_fiber_sharp (S := S) d a b p m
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

theorem real_totalIntegral_finiteJets_fiber_sharp (d : Direction) {a b : ℝ}
    (hab : a ≤ b) (m p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : GaugeAliasDecay.Point S → ℝ), ContDiff ℝ ∞ f → SourcePeriodic f →
      (∀ q, sourceMean f q = 0) → RadialAlias.RadiallySupported a b f →
      ∀ C : ℝ, 0 ≤ C → ∀ s : S,
      FiniteJetBound (m + 2 * p + min p 1) f (fiberShell a b s) C →
      ∀ M : ℝ, M ≠ 0 → ∀ j ≤ m, ∀ z : GaugeAliasDecay.Point S, z.2.1 = s →
        ‖iteratedFDeriv ℝ j (TransportPrimitive.totalIntegral M ((0 : S), vector d) f) z‖ ≤
          K * C * (|M|⁻¹) ^ p := by
  obtain ⟨K, hK, hb⟩ := totalIntegral_finiteJets_fiber_sharp (S := S) d hab m p
  refine ⟨K, hK, ?_⟩
  intro f hf hp hm hs C hC s hsource M hM j hj z hz
  rw [← norm_iteratedFDeriv_totalIntegral_complexify hf hs]
  apply hb (complexify f) (admissible_complexify hf hp hm hs) C hC s _ M hM j hj z hz
  intro i hi x hx
  rw [norm_iteratedFDeriv_complexify hf]
  exact hsource i hi x hx

theorem totalIntegral_finiteJets_sharp (d : Direction) {a b : ℝ} (hab : a ≤ b) (m p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : ℝ × (S × Plane) → ℂ), Admissible a b f →
      ∀ C : ℝ, 0 ≤ C → FiniteJetBound (m + 2 * p + min p 1) f (Prod.fst ⁻¹' Icc a b) C →
      ∀ M : ℝ, M ≠ 0 → ∀ j ≤ m, ∀ z : ℝ × (S × Plane),
        ‖iteratedFDeriv ℝ j (TransportPrimitive.totalIntegral M ((0 : S), vector d) f) z‖ ≤
          K * C * (|M|⁻¹) ^ p := by
  obtain ⟨K, hK, hb⟩ := totalIntegral_finiteJets_fiber_sharp (S := S) d hab m p
  refine ⟨K, hK, ?_⟩
  intro f hf C hC hsource M hM j hj z
  exact hb f hf C hC z.2.1
    (fun i hi w hw => hsource i hi w hw.1) M hM j hj z rfl

theorem exactAlias_finiteJets_sharp (d : Direction) {a b : ℝ} {χ : ℝ → ℝ}
    (hab : a ≤ b) (hχ : ContDiff ℝ ∞ χ)
    (hleft : ∀ u ≤ a, χ u = 0) (hright : ∀ u, b ≤ u → χ u = 1) (m p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : ℝ × (S × Plane) → ℂ), Admissible a b f →
      ∀ C : ℝ, 0 ≤ C → FiniteJetBound (m + 2 * p + min p 1) f (Prod.fst ⁻¹' Icc a b) C →
      ∀ M : ℝ, M ≠ 0 → ∀ j ≤ m, ∀ z : ℝ × (S × Plane),
        ‖iteratedFDeriv ℝ j (exactAlias χ M ((0 : S), vector d) f) z‖ ≤
          K * C * (|M|⁻¹) ^ p := by
  obtain ⟨A, hA, ha⟩ := exactAlias_sourceJet_bound (E := S × Plane) (F := ℂ)
    hab hχ hleft hright m
  obtain ⟨B, hB, hb⟩ := sourceJet_finiteJets_fiber_sharp (S := S) d a b p m
  refine ⟨A * B, mul_nonneg hA hB, ?_⟩
  intro f hf C hC hsource M hM j hj z
  have hgood (n : ℕ) := sourceJet_mem (Admissible a b) (familyInverse d)
    (fun _ hh => admissible_step d hh) n hf
  have hs : FiniteJetBound m (RadialAlias.sourceJet (familyInverse d) f p)
      (Prod.fst ⁻¹' Icc a b) (B * C) := by
    intro i hi w hw
    exact hb f hf C hC w.2.1 (fun k hk x hx => hsource k hk x hx.1)
      i hi w ⟨hw, rfl⟩
  have h := ha M ((0 : S), vector d) (familyInverse d) f p (B * C)
    hM (mul_nonneg hB hC) hf.1 hf.2.2.2
    (fun n _ => familyInverse_smooth d (hgood n).1 (hgood n).2.1)
    (fun n _ => familyInverse_supported d (hgood n).2.2.2)
    (fun n _ => familyInverse_solves d (hgood n).1 (hgood n).2.1 (hgood n).2.2.1)
    hs j hj z
  simpa only [mul_assoc] using h

theorem real_totalIntegral_finiteJets_sharp (d : Direction) {a b : ℝ} (hab : a ≤ b) (m p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : ℝ × (S × Plane) → ℝ), ContDiff ℝ ∞ f → SourcePeriodic f →
      (∀ q, sourceMean f q = 0) → RadialAlias.RadiallySupported a b f →
      ∀ C : ℝ, 0 ≤ C → FiniteJetBound (m + 2 * p + min p 1) f (Prod.fst ⁻¹' Icc a b) C →
      ∀ M : ℝ, M ≠ 0 → ∀ j ≤ m, ∀ z : ℝ × (S × Plane),
        ‖iteratedFDeriv ℝ j (TransportPrimitive.totalIntegral M ((0 : S), vector d) f) z‖ ≤
          K * C * (|M|⁻¹) ^ p := by
  obtain ⟨K, hK, hb⟩ := totalIntegral_finiteJets_sharp (S := S) d hab m p
  refine ⟨K, hK, ?_⟩
  intro f hf hp hm hs C hC hsource M hM j hj z
  rw [← norm_iteratedFDeriv_totalIntegral_complexify hf hs]
  apply hb (complexify f) (admissible_complexify hf hp hm hs) C hC _ M hM j hj z
  intro i hi x hx
  rw [norm_iteratedFDeriv_complexify hf]
  exact hsource i hi x hx

theorem real_exactAlias_finiteJets_sharp (d : Direction) {a b : ℝ} {χ : ℝ → ℝ}
    (hab : a ≤ b) (hχ : ContDiff ℝ ∞ χ)
    (hleft : ∀ u ≤ a, χ u = 0) (hright : ∀ u, b ≤ u → χ u = 1) (m p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : ℝ × (S × Plane) → ℝ), ContDiff ℝ ∞ f → SourcePeriodic f →
      (∀ q, sourceMean f q = 0) → RadialAlias.RadiallySupported a b f →
      ∀ C : ℝ, 0 ≤ C → FiniteJetBound (m + 2 * p + min p 1) f (Prod.fst ⁻¹' Icc a b) C →
      ∀ M : ℝ, M ≠ 0 → ∀ j ≤ m, ∀ z : ℝ × (S × Plane),
        ‖iteratedFDeriv ℝ j (exactAlias χ M ((0 : S), vector d) f) z‖ ≤ K * C * (|M|⁻¹) ^ p := by
  obtain ⟨K, hK, hb⟩ := exactAlias_finiteJets_sharp (S := S) d hab hχ hleft hright m p
  refine ⟨K, hK, ?_⟩
  intro f hf hp hm hs C hC hsource M hM j hj z
  rw [← norm_iteratedFDeriv_exactAlias_complexify hχ hf hs]
  apply hb (complexify f) (admissible_complexify hf hp hm hs) C hC _ M hM j hj z
  intro i hi x hx
  rw [norm_iteratedFDeriv_complexify hf]
  exact hsource i hi x hx

theorem real_exactAlias_finiteJets_of_integratedMean_zero_sharp (d : Direction)
    {a b : ℝ} {χ : ℝ → ℝ} (hab : a ≤ b) (hχ : ContDiff ℝ ∞ χ)
    (hleft : ∀ u ≤ a, χ u = 0) (hright : ∀ u, b ≤ u → χ u = 1) (m p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : ℝ × (S × Plane) → ℝ), ContDiff ℝ ∞ f → SourcePeriodic f →
      (∀ s, (∫ U in a..b, sourceMean f (U, s)) = 0) → RadialAlias.RadiallySupported a b f →
      ∀ C : ℝ, 0 ≤ C → FiniteJetBound (m + 2 * p + min p 1) f (Prod.fst ⁻¹' Icc a b) C →
      ∀ M : ℝ, M ≠ 0 → ∀ j ≤ m, ∀ z : ℝ × (S × Plane),
        ‖iteratedFDeriv ℝ j (exactAlias χ M ((0 : S), vector d) f) z‖ ≤ K * C * (|M|⁻¹) ^ p := by
  obtain ⟨A, hA, ha⟩ := real_exactAlias_finiteJets_sharp (S := S) d hab hχ hleft hright m p
  obtain ⟨B, hB, hb⟩ := realCenterSource_finiteJets_zero (S := S) a b (m + 2 * p + min p 1)
  refine ⟨A * B, mul_nonneg hA hB, ?_⟩
  intro f hf hp hm hs C hC hsource M hM j hj z
  rw [exactAlias_eq_realCenterSource χ hf hp hs hm]
  have h := ha (realCenterSource f) (realCenterSource_smooth hf hp) (realCenterSource_periodic hp)
    (realCenterSource_zeroMean hf hp) (realCenterSource_supported hs) (B * C) (mul_nonneg hB hC)
    (hb f C hf hp hC hsource) M hM j hj z
  simpa only [mul_assoc] using h

theorem real_totalIntegral_finiteJets_fiber_of_mass_zero_sharp (d : Direction) {a b : ℝ}
    (hab : a ≤ b) (m p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : Point S → ℝ), ContDiff ℝ ∞ f → SourcePeriodic f →
      (∀ s, (∫ R in a..b, sourceMean f (R, s)) = 0) → RadialAlias.RadiallySupported a b f →
      ∀ C : ℝ, 0 ≤ C → ∀ s : S,
      FiniteJetBound (m + 2 * p + min p 1) f (fiberShell a b s) C →
      ∀ M : ℝ, M ≠ 0 → ∀ j ≤ m, ∀ z : Point S, z.2.1 = s →
        ‖iteratedFDeriv ℝ j (TransportPrimitive.totalIntegral M ((0 : S), vector d) f) z‖ ≤
          K * C * (|M|⁻¹) ^ p := by
  obtain ⟨A, hA, ha⟩ := real_totalIntegral_finiteJets_fiber_sharp (S := S) d hab m p
  obtain ⟨B, hB, hb⟩ := realCenterSource_finiteJets_fiber_zero (S := S) a b (m + 2 * p + min p 1)
  refine ⟨A * B, mul_nonneg hA hB, ?_⟩
  intro f hf hp hm hs C hC s hsource M hM j hj z hz
  have he : TransportPrimitive.totalIntegral M ((0 : S), vector d) f =
      TransportPrimitive.totalIntegral M ((0 : S), vector d) (realCenterSource f) :=
    funext fun x => (totalIntegral_realCenterSource hf hp hs hm x).symm
  rw [he]
  have hh := ha (realCenterSource f) (realCenterSource_smooth hf hp) (realCenterSource_periodic hp)
    (realCenterSource_zeroMean hf hp) (realCenterSource_supported hs) (B * C) (mul_nonneg hB hC) s
    (hb f hf hp C hC s hsource) M hM j hj z hz
  simpa only [mul_assoc] using hh

theorem physicalTotal_finiteJets_fiber_sharp (direction : Direction) {c e d : ℝ}
    (hc : 0 < c) (hce : c < e) (hd : 0 < d) (rlo rhi : ℝ) (m p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : Point S → ℝ), ContDiff ℝ ∞ f →
      RadialAlias.RadiallySupported c e f → SourcePeriodic f →
      (∀ s, PressureStream.pressureMass f s = 0) → ∀ A : ℝ, 0 ≤ A → ∀ s : S,
      (∀ j ≤ m + 2 * p + min p 1, ∀ R ∈ Ioo c e, ∀ Y : Plane,
        ‖iteratedFDeriv ℝ j f (R, (s, Y))‖ ≤ A) →
      ∀ M : ℝ, M ≠ 0 → ∀ z : Point S, z.1 ∈ Icc rlo rhi → z.2.1 = s → ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (PressureStream.physicalTotal d c M ((0 : S), vector direction) f) z‖ ≤
          K * A * (|M|⁻¹) ^ p := by
  obtain ⟨KN, hKN, hbN⟩ := VariableGaugeMean.normalizeSource_unweighted_fiber (S := S)
    hc hce hd (m + 2 * p + min p 1)
  obtain ⟨KT, hKT, hbT⟩ := real_totalIntegral_finiteJets_fiber_of_mass_zero_sharp (S := S) direction
    (Real.rpow_le_rpow hc.le hce.le hd.le) m p
  obtain ⟨KP, hKP, hbP⟩ := RadialPullback.radial_comp_finiteJets_uniform
    (E := S × Plane) (V := ℝ) rlo rhi (RadialPullback.powerChart_contDiff hc d) m
  refine ⟨KP * KT * KN, mul_nonneg (mul_nonneg hKP hKT) hKN, ?_⟩
  intro f hf hs hp hm A hA s hin M hM z hz hzs j hj
  have hN := RadialPullback.normalizeSource_contDiff hc hd hf
  have hsN := RadialPullback.normalizeSource_supported hc hce hd hs
  have hpN := TemporalMeanUpdate.normalizeSource_periodic d c hp
  have hmN (t : S) : (∫ u in (c ^ d)..(e ^ d),
      sourceMean (RadialPullback.normalizeSource d c f) (u, t)) = 0 := by
    rw [normalizeSource_mean_integral hc hce hd hf hs, hm]
  have hbound : FiniteJetBound (m + 2 * p + min p 1) (RadialPullback.normalizeSource d c f)
      (fiberShell (c ^ d) (e ^ d) s) (KN * A) := by
    intro k hk w hw
    exact hbN f hf hs A hA s hin w hw.2 k hk
  have htot := hbT _ hN hpN hmN hsN (KN * A) (mul_nonneg hKN hA) s hbound M hM
  have hA' : 0 ≤ KT * (KN * A) * (|M|⁻¹) ^ p := by positivity
  have hh := hbP (TransportPrimitive.totalIntegral M ((0 : S), vector direction)
    (RadialPullback.normalizeSource d c f)) (TransportPrimitive.totalIntegral_contDiff hN hsN)
    z hz _ hA' (fun k hk => htot k hk (RadialPullback.liftChart
      (RadialPullback.powerChart d c) z) hzs) j hj
  exact hh.trans_eq (by ring)

theorem physicalTotal_finiteJets_local_sharp (direction : Direction) {c e d : ℝ}
    (hc : 0 < c) (hce : c < e) (hd : 0 < d) (rlo rhi : ℝ) (m p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (U : Set S), IsOpen U → ∀ (f : Point S → ℝ),
      ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U) →
      PhysicalMeanDomain.SupportedOn c e U f → PhysicalMeanDomain.PeriodicOn U f →
      (∀ s ∈ U, PressureStream.pressureMass f s = 0) → ∀ A : ℝ, 0 ≤ A →
      ∀ M : ℝ, M ≠ 0 → ∀ z : Point S, z.2.1 ∈ U → z.1 ∈ Icc rlo rhi →
      (∀ j ≤ m + 2 * p + min p 1, ∀ R ∈ Ioo c e, ∀ Y : Plane,
        ‖iteratedFDeriv ℝ j f (R, (z.2.1, Y))‖ ≤ A) → ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (PressureStream.physicalTotal d c M ((0 : S), vector direction) f) z‖ ≤
          K * A * (|M|⁻¹) ^ p := by
  obtain ⟨K, hK, hb⟩ := physicalTotal_finiteJets_fiber_sharp (S := S) direction hc hce hd rlo rhi m p
  refine ⟨K, hK, ?_⟩
  intro U hU f hf hs hp hm A hA M hM z hz hR hin j hj
  obtain ⟨χ, _, hχs, hχf, he⟩ := PhysicalMeanDomain.exists_fiber_localization hU hz hf
  have hχsup := PhysicalMeanDomain.localize_supported hχs hs
  have hχper := PhysicalMeanDomain.localize_periodic hχs hp
  have hχmass (s : S) : PressureStream.pressureMass (PhysicalMeanDomain.localize χ f) s = 0 := by
    rw [pressureMass_localize]
    by_cases hc : χ s = 0
    · rw [hc, zero_mul]
    · rw [hm s (hχs (subset_tsupport χ hc)), mul_zero]
  have hbound := hb (PhysicalMeanDomain.localize χ f) hχf hχsup hχper hχmass A hA z.2.1
    (fun k hk R hR Y => by rw [he.jet_eq k R Y]; exact hin k hk R hR Y)
    M hM z hR rfl j hj
  rw [((VariableGaugeMean.physicalTotal_fiberLocal d c M (vector direction)).germ he).jet_eq
    j z.1 z.2.2] at hbound
  exact hbound

end FixedFiber

section UniformFamily
open NavierStokes.WeightedClasses NavierStokes.WeightedRadialPrimitive
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

theorem meanClass_alias_superflat_sharp (d : Direction) {a b cL cR h α : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hcL : 0 < cL) (hcR : 0 < cR) (hh : 0 < h)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hleft : ∀ u ≤ a, χ u = 0) (hright : ∀ u, b ≤ u → χ u = 1)
    {f : ℕ → ℝ × (S × Plane) → ℂ}
    (hf : MeanClass (chartStrip a b cL cR ha hcL hcR h hh) α f)
    (hgood : ∀ n, Admissible a b (f n))
    {M : ℕ → ℝ} {κ A growth : ℝ} (hκ : 0 < κ)
    (hM : ∀ᶠ n in atTop, M n ≠ 0)
    (hfrequency : ∀ᶠ n in atTop, |M n|⁻¹ ≤
      A * ChartScales.epsilon h n ^ κ * ChartScales.S n ^ growth) (m N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ j ≤ m, ∀ z : ℝ × (S × Plane),
      ‖iteratedFDeriv ℝ j (exactAlias χ (M n) ((0 : S), vector d) (f n)) z‖ ≤
        C * ChartScales.epsilon h n ^ N := by
  obtain ⟨p, hp⟩ := frequency_gain_absorbs_family_growth (α := α) hh hκ hfrequency N
  obtain ⟨K, hK, hbound⟩ := exactAlias_finiteJets_sharp (S := S) d hab hχ hleft hright m p
  obtain ⟨C, hC, q, hsource⟩ := meanClass_global_finiteJets ha hcL hcR
    (ChartScales.epsilon h) bandSlow (ChartScales.epsilon_pos h)
    (ChartScales.epsilon_le_one h hh.le) one_le_bandSlow hf
    (fun n => (hgood n).2.2.2) (fun n => (hgood n).1) (m + 2 * p + min p 1)
  refine ⟨K * C, mul_nonneg hK hC, ?_⟩
  filter_upwards [hM, hp q (K * C) (mul_nonneg hK hC)] with n hn hgain
  intro j hj z
  have hεα : 0 < ChartScales.epsilon h n ^ α :=
    Real.rpow_pos_of_pos (ChartScales.epsilon_pos h n) α
  have hslow : 0 ≤ bandSlow n := zero_le_one.trans (one_le_bandSlow n)
  have hb := hbound (f n) (hgood n) (C * ChartScales.epsilon h n ^ α * bandSlow n ^ q)
    (by positivity) (fun i hi x _ => hsource n i hi x (Set.mem_univ x)) (M n) hn j hj z
  calc
    _ ≤ K * (C * ChartScales.epsilon h n ^ α * bandSlow n ^ q) * (|M n|⁻¹) ^ p := hb
    _ = (K * C) * ChartScales.epsilon h n ^ α * bandSlow n ^ q * (|M n|⁻¹) ^ p := by ring
    _ ≤ (K * C) * ChartScales.epsilon h n ^ N := hgain

end UniformFamily

section MovingAlias
open NavierStokes.VariableGaugeMean NavierStokes.LocalSignedRequest NavierStokes.WeightedClasses

theorem compactAlias_finiteJets_local_sharp {coord a b d : ℝ} (U : SlowRegion coord)
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) (direction : Direction) (m p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : GaugeAliasDecay.Point TorusInverse.Plane → ℝ),
      ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U.carrier) →
      SupportedGauge a b (qLength coord) U.carrier f → PhysicalMeanDomain.PeriodicOn U.carrier f →
      (∀ s ∈ U.carrier, PressureStream.pressureMass f s = 0) →
      ∀ A : ℝ, 0 ≤ A → ∀ M : ℝ, M ≠ 0 → ∀ z : GaugeAliasDecay.Point TorusInverse.Plane, z.2.1 ∈ U.carrier →
      (∀ j ≤ m + 2 * p + min p 1, ∀ R : ℝ, ∀ Y : TorusInverse.Plane,
        ‖iteratedFDeriv ℝ j f (R, (z.2.1, Y))‖ ≤ A) → ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (compactAlias d a b M (qLength coord) (vector direction) f) z‖ ≤
          K * A * (|M|⁻¹) ^ p := by
  obtain ⟨c, e, _, hc, hce, _, hl, hleft, hright, _⟩ := qLength_reference_bounds U ha hab
  obtain ⟨K, hK, hbK⟩ := physicalTotal_finiteJets_local_sharp (S := TorusInverse.Plane) direction hc hce hd c e m p
  let V : Set (GaugeAliasDecay.Point TorusInverse.Plane) := {z | z.2.1 ∈ U.carrier ∧ z.1 ∈ Icc c e}
  obtain ⟨B, hB, hbB⟩ := cutoffRadialDerivative_q_finiteJets U.coord_pos U.coord_lt_one U.qlo_pos
    ha d b (V := V) (fun z hz => U.time_pos z.2.1 hz.1) (fun z hz => U.q_mem z.2.1 hz.1)
    (fun _ hz => hz.2) m
  have hC := cutoffRadialDerivative_contDiffOn ha d b
    ((qLength_contDiffOn U.coord_pos U.coord_lt_one).mono (fun s hs => U.time_pos s hs)) hl
  refine ⟨(2 : ℝ) ^ m * B * K, by positivity, ?_⟩
  intro f hf hs hp hm A hA M hM z hz hin j hj
  have hfixed : PhysicalMeanDomain.SupportedOn c e U.carrier f := fun x hx hn =>
    ⟨(hleft _ hx).trans (hs x hx hn).1, (hs x hx hn).2.trans (hright _ hx)⟩
  have hAfixed : PhysicalMeanDomain.SupportedOn c e U.carrier
      (compactAlias d a b M (qLength coord) (vector direction) f) := fun x hx hn =>
    ⟨(hleft _ hx).trans (compactAlias_q_supportedGauge U ha hab hd M (vector direction) f x hx hn).1,
      (compactAlias_q_supportedGauge U ha hab hd M (vector direction) f x hx hn).2.trans (hright _ hx)⟩
  by_cases hr : z.1 ∈ Ioo c e
  · have hJ := physicalTotal_contDiffOn (M := M) hc hce hd (vector direction) U.isOpen hf hfixed
    have he : compactAlias d a b M (qLength coord) (vector direction) f =ᶠ[𝓝 z]
        (fun x => cutoffRadialDerivative d a b (qLength coord) x *
          PressureStream.physicalTotal d c M ((0 : TorusInverse.Plane), vector direction) f x) := by
      filter_upwards [(PhysicalMeanDomain.slowDomain_open U.isOpen).mem_nhds hz] with x hx
      exact compactAlias_reference hc ha hab hd (qLength coord) (vector direction) hl hleft hs x hx
    rw [MeanRankUpdate.iteratedFDeriv_congr_germ he j]
    have hh := product_jet_bound (PhysicalMeanDomain.slowDomain_open U.isOpen) hC hJ hz hj hB
      (show 0 ≤ K * A * (|M|⁻¹) ^ p by positivity)
      (fun i hi => hbB i hi z ⟨hz, hr.1.le, hr.2.le⟩)
      (fun i hi => hbK U.carrier U.isOpen f hf hfixed hp hm A hA M hM z hz
        ⟨hr.1.le, hr.2.le⟩ (fun k hk R _ Y => hin k hk R Y) i hi)
    exact hh.trans_eq (by ring)
  · rw [PhysicalMeanDomain.jet_zero_outside U.isOpen
      (compactAlias_q_contDiffOn U ha hab hd M (vector direction) hf hs) hAfixed hz hr j, norm_zero]
    positivity

theorem localBandJets_compactAlias_gain_sharp {coord a b d α κ B : ℝ} (U : SlowRegion coord)
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) (direction : Direction)
    (ε L M : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)
    (hκ : 0 < κ) (hB : 0 ≤ B) (q : ℕ) (hM : ∀ n, M n ≠ 0)
    (hfreq : ∀ n, |M n|⁻¹ ≤ B * ε n ^ κ * L n ^ q)
    {f : ℕ → GaugeAliasDecay.Point TorusInverse.Plane → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : ∀ n, SupportedGauge a b (qLength coord) U.carrier (f n))
    (hp : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier (f n))
    (hm : ∀ n s, s ∈ U.carrier → PressureStream.pressureMass (f n) s = 0)
    (hsource : PhysicalMeanDomain.LocalBandJets U.carrier ε L α f) (β : ℝ) :
    PhysicalMeanDomain.LocalBandJets U.carrier ε L β
      (fun n => compactAlias d a b (M n) (qLength coord) (vector direction) (f n)) := by
  obtain ⟨p, hpnat⟩ := exists_nat_gt ((β - α) / κ)
  have horder : β ≤ α + κ * (p : ℝ) := by
    have hh := (div_lt_iff₀ hκ).mp hpnat
    nlinarith
  intro m
  obtain ⟨K, hK, hbK⟩ := compactAlias_finiteJets_local_sharp U ha hab hd direction m p
  obtain ⟨C, hC, k, hbC⟩ := hsource (m + 2 * p + min p 1)
  refine ⟨K * C * B ^ p, by positivity, k + q * p, ?_⟩
  intro n z hz j hj
  have hA : 0 ≤ C * ε n ^ α * L n ^ k :=
    mul_nonneg (mul_nonneg hC (Real.rpow_pos_of_pos (hε n) α).le)
      (pow_nonneg (zero_le_one.trans (hL n)) _)
  have hbound := hbK (f n) (hf n) (hs n) (hp n) (hm n) _ hA (M n) (hM n) z hz
    (fun i hi R Y => hbC n (R, (z.2.1, Y)) hz i hi) j hj
  have hpow := pow_le_pow_left₀ (inv_nonneg.mpr (abs_nonneg (M n))) (hfreq n) p
  have hLn : 0 ≤ L n := zero_le_one.trans (hL n)
  calc
    _ ≤ K * (C * ε n ^ α * L n ^ k) * (|M n|⁻¹) ^ p := hbound
    _ ≤ K * (C * ε n ^ α * L n ^ k) * (B * ε n ^ κ * L n ^ q) ^ p :=
      mul_le_mul_of_nonneg_left hpow (mul_nonneg hK hA)
    _ = (K * C * B ^ p) * ε n ^ (α + κ * (p : ℝ)) * L n ^ (k + q * p) := by
      rw [Real.rpow_add (hε n), Real.rpow_mul_natCast (hε n).le, pow_add, pow_mul, mul_pow, mul_pow]
      ring
    _ ≤ (K * C * B ^ p) * ε n ^ β * L n ^ (k + q * p) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge (hε n) (hεone n) horder) (by positivity))
        (pow_nonneg hLn _)

end MovingAlias

end ProofAudit.CombinedIBP
