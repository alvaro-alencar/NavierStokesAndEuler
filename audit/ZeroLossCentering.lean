import NavierStokes.GaugeAliasDecay

/-!
# Research candidate: zero loss for torus centering

Use translations on the unit interval, rather than the general Fourier
multiplier estimate. No changes to production modules.
-/

noncomputable section
open Set Filter Function MeasureTheory
open scoped ContDiff Interval Topology BigOperators

namespace ProofAudit.ZeroLossCentering

open NavierStokes
open NavierStokes.TorusInverse NavierStokes.JetBounds NavierStokes.UniformFourierAlias
open NavierStokes.GaugeAliasDecay (Point fiberShell real_totalIntegral_finiteJets_fiber_loss_three)

section Average

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def translateAverage (v : E) (f : E → F) (z : E) : F :=
  ∫ u in (0 : ℝ)..1, f (z + u • v)

theorem translateIntegrand_smooth {f : E → F} (hf : ContDiff ℝ ∞ f) (v : E) :
    ContDiff ℝ ∞ (fun p : E × ℝ => f (p.1 + p.2 • v)) :=
  hf.comp (contDiff_fst.add (contDiff_snd.smul contDiff_const))

theorem parameterDerivative_translate {f : E → F} (hf : ContDiff ℝ ∞ f)
    (v : E) (z : E) (u : ℝ) :
    TransportPrimitive.parameterDerivative (fun p : E × ℝ => f (p.1 + p.2 • v)) (z, u) =
      fderiv ℝ f (z + u • v) := by
  apply (TransportPrimitive.parameter_hasFDerivAt (translateIntegrand_smooth hf v) z u).unique
  simpa only [id_eq, ContinuousLinearMap.comp_id, Function.comp_def] using
    ((hf.differentiable (by simp)) (z + u • v)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).add_const (u • v))

theorem translateAverage_hasFDerivAt {f : E → F} (hf : ContDiff ℝ ∞ f)
    (v : E) (z : E) :
    HasFDerivAt (translateAverage v f) (translateAverage v (fderiv ℝ f) z) z := by
  have h := TransportPrimitive.parameterIntegral_hasFDerivAt (translateIntegrand_smooth hf v) 0 1 z
  simp_rw [parameterDerivative_translate hf] at h
  exact h

variable [CompleteSpace F]

theorem translateAverage_contDiff {f : E → F} (hf : ContDiff ℝ ∞ f) (v : E) :
    ContDiff ℝ ∞ (translateAverage v f) :=
  TransportPrimitive.parameterIntegral_contDiff (translateIntegrand_smooth hf v) 0 1

/-- All joint Fréchet derivative tensors commute with this normalized average. -/
theorem iteratedFDeriv_translateAverage {f : E → F} (hf : ContDiff ℝ ∞ f)
    (v : E) (n : ℕ) (z : E) :
    iteratedFDeriv ℝ n (translateAverage v f) z =
      translateAverage v (iteratedFDeriv ℝ n f) z := by
  induction n generalizing z with
  | zero =>
    let L := (continuousMultilinearCurryFin0 ℝ E F).symm
    change L (∫ u in (0 : ℝ)..1, f (z + u • v)) =
      ∫ u in (0 : ℝ)..1, L (f (z + u • v))
    exact (L.toContinuousLinearEquiv.toContinuousLinearMap.intervalIntegral_comp_comm
      (μ := volume) (a := (0 : ℝ)) (b := 1)
      ((hf.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable _ _)).symm
  | succ n ih =>
    let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) F).symm
    have heq : iteratedFDeriv ℝ n (translateAverage v f) =
        translateAverage v (iteratedFDeriv ℝ n f) := funext ih
    have hfn : ContDiff ℝ ∞ (iteratedFDeriv ℝ n f) :=
      hf.iteratedFDeriv_right (by exact_mod_cast (le_top : (⊤ : ℕ∞) + (n : ℕ∞) ≤ ⊤))
    change L (fderiv ℝ (iteratedFDeriv ℝ n (translateAverage v f)) z) =
      ∫ u in (0 : ℝ)..1, L (fderiv ℝ (iteratedFDeriv ℝ n f) (z + u • v))
    rw [heq, (translateAverage_hasFDerivAt hfn v z).fderiv]
    change L (∫ u in (0 : ℝ)..1, fderiv ℝ (iteratedFDeriv ℝ n f) (z + u • v)) = _
    exact (L.toContinuousLinearEquiv.toContinuousLinearMap.intervalIntegral_comp_comm
      (μ := volume) (a := (0 : ℝ)) (b := 1)
      (((hfn.fderiv_right (m := ∞) (by simp)).continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable _ _)).symm

theorem norm_jet_translateAverage_le {f : E → F} (hf : ContDiff ℝ ∞ f)
    (v : E) (n : ℕ) (z : E) (C : ℝ)
    (h : ∀ u : ℝ, ‖iteratedFDeriv ℝ n f (z + u • v)‖ ≤ C) :
    ‖iteratedFDeriv ℝ n (translateAverage v f) z‖ ≤ C := by
  rw [iteratedFDeriv_translateAverage hf]
  unfold translateAverage
  simpa using (intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (C := C)
    (f := fun u => iteratedFDeriv ℝ n f (z + u • v)) (fun u _ => h u))

end Average

section Centering

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

noncomputable def liftedAverage (f : P × Plane → ℝ) : P × Plane → ℝ :=
  translateAverage ((0 : P), ((0 : ℝ), (1 : ℝ)))
    (translateAverage ((0 : P), ((1 : ℝ), (0 : ℝ))) f)

theorem liftedAverage_eq_mean {f : P × Plane → ℝ} (hp : ParameterPeriodic f)
    (z : P × Plane) : liftedAverage f z = parameterMean f z.1 := by
  rcases z with ⟨q, x, y⟩
  have h := FourierAlias.torusMean_translate (hp q) (x, y)
  change (∫ b in (0 : ℝ)..1, ∫ a in (0 : ℝ)..1, f (q, (a, b) + (x, y))) =
    parameterMean f q at h
  simpa only [liftedAverage, translateAverage, Prod.smul_mk, smul_zero, smul_eq_mul,
    mul_one, mul_zero, Prod.mk_add_mk, zero_add, add_zero, add_comm, add_left_comm, add_assoc] using h

theorem liftedAverage_smooth {f : P × Plane → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (liftedAverage f) :=
  translateAverage_contDiff (translateAverage_contDiff hf _) _

theorem norm_jet_liftedAverage_le {f : P × Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (z : P × Plane) (C : ℝ)
    (h : ∀ Y : Plane, ‖iteratedFDeriv ℝ n f (z.1, Y)‖ ≤ C) :
    ‖iteratedFDeriv ℝ n (liftedAverage f) z‖ ≤ C := by
  unfold liftedAverage
  apply norm_jet_translateAverage_le (translateAverage_contDiff hf _)
  intro y
  apply norm_jet_translateAverage_le hf
  intro x
  rcases z with ⟨q, Y⟩
  simpa only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero] using
    h (Y + y • ((0 : ℝ), (1 : ℝ)) + x • ((1 : ℝ), (0 : ℝ)))

/-- Centering on the unit torus has zero derivative loss and constant at most 2. -/
theorem realCentered_jet_le_two {f : P × Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : ParameterPeriodic f) (n : ℕ) (z : P × Plane) (C : ℝ)
    (h : ∀ Y : Plane, ‖iteratedFDeriv ℝ n f (z.1, Y)‖ ≤ C) :
    ‖iteratedFDeriv ℝ n (realCentered f) z‖ ≤ 2 * C := by
  have he : realCentered f = f - liftedAverage f := by
    funext w
    change f w - parameterMean f w.1 = f w - liftedAverage f w
    rw [liftedAverage_eq_mean hp]
  rw [he, iteratedFDeriv_sub_apply
    (hf.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))).contDiffAt
    ((liftedAverage_smooth hf).of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))).contDiffAt]
  have h1 : ‖iteratedFDeriv ℝ n f z‖ ≤ C := by
    rcases z with ⟨q, Y⟩
    exact h Y
  have h2 := norm_jet_liftedAverage_le hf n z C h
  exact (norm_sub_le _ _).trans (by linarith)

theorem realCentered_finiteJets_zero (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : P × Plane → ℝ) (A : Set P) (C : ℝ),
      ContDiff ℝ ∞ f → ParameterPeriodic f → 0 ≤ C →
      (∀ j ≤ m, ∀ p ∈ A, ∀ Y, ‖iteratedFDeriv ℝ j f (p, Y)‖ ≤ C) →
      ∀ j ≤ m, ∀ p ∈ A, ∀ Y, ‖iteratedFDeriv ℝ j (realCentered f) (p, Y)‖ ≤ K * C := by
  refine ⟨2, by norm_num, ?_⟩
  intro f A C hf hp _ hsource j hj p hpA Y
  exact realCentered_jet_le_two hf hp j (p, Y) C (hsource j hj p hpA)

end Centering

section Consequences

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

omit [FiniteDimensional ℝ S] in
theorem realCenterSource_finiteJets_zero (a b : ℝ) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : ℝ × (S × Plane) → ℝ) (C : ℝ),
      ContDiff ℝ ∞ f → SourcePeriodic f → 0 ≤ C →
      FiniteJetBound (m) f (Prod.fst ⁻¹' Icc a b) C →
      FiniteJetBound m (realCenterSource f) (Prod.fst ⁻¹' Icc a b) (K * C) := by
  obtain ⟨K, hK, hb⟩ := realCentered_finiteJets_zero (P := ℝ × S) m
  refine ⟨K, hK, ?_⟩
  intro f C hf hp hC hsource
  have hin : ∀ j ≤ m, ∀ p ∈ (Prod.fst ⁻¹' Icc a b : Set (ℝ × S)), ∀ Y,
      ‖iteratedFDeriv ℝ j (toProduct f) (p, Y)‖ ≤ C := by
    intro j hj p hpA Y
    rw [norm_iteratedFDeriv_toProduct]
    exact hsource j hj (p.1, (p.2, Y)) hpA
  have hout := hb (toProduct f) (Prod.fst ⁻¹' Icc a b) C (toProduct_smooth hf)
    (fun p => hp p.1 p.2) hC hin
  intro j hj z hz
  change ‖iteratedFDeriv ℝ j (fromProduct (realCentered (toProduct f))) z‖ ≤ _
  rw [norm_iteratedFDeriv_fromProduct]
  exact hout j hj (z.1, z.2.1) hz z.2.2

omit [FiniteDimensional ℝ S] in
theorem realCenterSource_finiteJets_fiber_zero (a b : ℝ) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : Point S → ℝ), ContDiff ℝ ∞ f → SourcePeriodic f →
      ∀ C : ℝ, 0 ≤ C → ∀ s : S,
      FiniteJetBound (m) f (fiberShell a b s) C →
      FiniteJetBound m (realCenterSource f) (fiberShell a b s) (K * C) := by
  obtain ⟨K, hK, hb⟩ := realCentered_finiteJets_zero (P := ℝ × S) m
  refine ⟨K, hK, ?_⟩
  intro f hf hp C hC s hsource
  have hin : ∀ j ≤ m, ∀ p ∈ Icc a b ×ˢ ({s} : Set S), ∀ Y,
      ‖iteratedFDeriv ℝ j (toProduct f) (p, Y)‖ ≤ C := by
    intro j hj q hq Y
    rw [norm_iteratedFDeriv_toProduct]
    exact hsource j hj (q.1, (q.2, Y)) ⟨hq.1, Set.mem_singleton_iff.mp hq.2⟩
  have hout := hb (toProduct f) (Icc a b ×ˢ ({s} : Set S)) C (toProduct_smooth hf)
    (fun q => hp q.1 q.2) hC hin
  intro j hj z hz
  change ‖iteratedFDeriv ℝ j (fromProduct (realCentered (toProduct f))) z‖ ≤ _
  rw [norm_iteratedFDeriv_fromProduct]
  exact hout j hj (z.1, z.2.1) ⟨hz.1, Set.mem_singleton_iff.mpr hz.2⟩ z.2.2

theorem real_exactAlias_finiteJets_of_integratedMean_zero_center_zero (d : Direction)
    {a b : ℝ} {χ : ℝ → ℝ} (hab : a ≤ b) (hχ : ContDiff ℝ ∞ χ)
    (hleft : ∀ u ≤ a, χ u = 0) (hright : ∀ u, b ≤ u → χ u = 1) (m p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : ℝ × (S × Plane) → ℝ), ContDiff ℝ ∞ f → SourcePeriodic f →
      (∀ s, (∫ U in a..b, sourceMean f (U, s)) = 0) → RadialAlias.RadiallySupported a b f →
      ∀ C : ℝ, 0 ≤ C → FiniteJetBound (m + 3 * p) f (Prod.fst ⁻¹' Icc a b) C →
      ∀ M : ℝ, M ≠ 0 → ∀ j ≤ m, ∀ z : ℝ × (S × Plane),
        ‖iteratedFDeriv ℝ j (exactAlias χ M ((0 : S), vector d) f) z‖ ≤ K * C * (|M|⁻¹) ^ p := by
  obtain ⟨A, hA, ha⟩ := real_exactAlias_finiteJets_loss_three (S := S) d hab hχ hleft hright m p
  obtain ⟨B, hB, hb⟩ := realCenterSource_finiteJets_zero (S := S) a b (m + 3 * p)
  refine ⟨A * B, mul_nonneg hA hB, ?_⟩
  intro f hf hp hm hs C hC hsource M hM j hj z
  rw [exactAlias_eq_realCenterSource χ hf hp hs hm]
  have h := ha (realCenterSource f) (realCenterSource_smooth hf hp) (realCenterSource_periodic hp)
    (realCenterSource_zeroMean hf hp) (realCenterSource_supported hs) (B * C) (mul_nonneg hB hC)
    (hb f C hf hp hC hsource) M hM j hj z
  simpa only [mul_assoc] using h

theorem real_totalIntegral_finiteJets_fiber_of_mass_zero_center_zero (d : Direction) {a b : ℝ}
    (hab : a ≤ b) (m p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : Point S → ℝ), ContDiff ℝ ∞ f → SourcePeriodic f →
      (∀ s, (∫ R in a..b, sourceMean f (R, s)) = 0) → RadialAlias.RadiallySupported a b f →
      ∀ C : ℝ, 0 ≤ C → ∀ s : S,
      FiniteJetBound (m + 3 * p) f (fiberShell a b s) C →
      ∀ M : ℝ, M ≠ 0 → ∀ j ≤ m, ∀ z : Point S, z.2.1 = s →
        ‖iteratedFDeriv ℝ j (TransportPrimitive.totalIntegral M ((0 : S), vector d) f) z‖ ≤
          K * C * (|M|⁻¹) ^ p := by
  obtain ⟨A, hA, ha⟩ := real_totalIntegral_finiteJets_fiber_loss_three (S := S) d hab m p
  obtain ⟨B, hB, hb⟩ := realCenterSource_finiteJets_fiber_zero (S := S) a b (m + 3 * p)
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

end Consequences


section PhysicalIntegral

open NavierStokes.GaugeAliasDecay (normalizeSource_mean_integral pressureMass_localize)

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

theorem physicalTotal_finiteJets_fiber_center_zero (direction : Direction) {c e d : ℝ}
    (hc : 0 < c) (hce : c < e) (hd : 0 < d) (rlo rhi : ℝ) (m p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : Point S → ℝ), ContDiff ℝ ∞ f →
      RadialAlias.RadiallySupported c e f → SourcePeriodic f →
      (∀ s, PressureStream.pressureMass f s = 0) → ∀ A : ℝ, 0 ≤ A → ∀ s : S,
      (∀ j ≤ m + 3 * p, ∀ R ∈ Ioo c e, ∀ Y : Plane,
        ‖iteratedFDeriv ℝ j f (R, (s, Y))‖ ≤ A) →
      ∀ M : ℝ, M ≠ 0 → ∀ z : Point S, z.1 ∈ Icc rlo rhi → z.2.1 = s → ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (PressureStream.physicalTotal d c M ((0 : S), vector direction) f) z‖ ≤
          K * A * (|M|⁻¹) ^ p := by
  obtain ⟨KN, hKN, hbN⟩ := VariableGaugeMean.normalizeSource_unweighted_fiber (S := S)
    hc hce hd (m + 3 * p)
  obtain ⟨KT, hKT, hbT⟩ := real_totalIntegral_finiteJets_fiber_of_mass_zero_center_zero (S := S) direction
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
  have hbound : FiniteJetBound (m + 3 * p) (RadialPullback.normalizeSource d c f)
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

theorem physicalTotal_finiteJets_local_center_zero (direction : Direction) {c e d : ℝ}
    (hc : 0 < c) (hce : c < e) (hd : 0 < d) (rlo rhi : ℝ) (m p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (U : Set S), IsOpen U → ∀ (f : Point S → ℝ),
      ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U) →
      PhysicalMeanDomain.SupportedOn c e U f → PhysicalMeanDomain.PeriodicOn U f →
      (∀ s ∈ U, PressureStream.pressureMass f s = 0) → ∀ A : ℝ, 0 ≤ A →
      ∀ M : ℝ, M ≠ 0 → ∀ z : Point S, z.2.1 ∈ U → z.1 ∈ Icc rlo rhi →
      (∀ j ≤ m + 3 * p, ∀ R ∈ Ioo c e, ∀ Y : Plane,
        ‖iteratedFDeriv ℝ j f (R, (z.2.1, Y))‖ ≤ A) → ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (PressureStream.physicalTotal d c M ((0 : S), vector direction) f) z‖ ≤
          K * A * (|M|⁻¹) ^ p := by
  obtain ⟨K, hK, hb⟩ := physicalTotal_finiteJets_fiber_center_zero (S := S) direction hc hce hd rlo rhi m p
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

end PhysicalIntegral

section MovingAlias

open NavierStokes.VariableGaugeMean NavierStokes.LocalSignedRequest NavierStokes.WeightedClasses

theorem compactAlias_finiteJets_local_center_zero {coord a b d : ℝ} (U : SlowRegion coord)
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) (direction : Direction) (m p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : GaugeAliasDecay.Point TorusInverse.Plane → ℝ),
      ContDiffOn ℝ ∞ f (PhysicalMeanDomain.slowDomain U.carrier) →
      SupportedGauge a b (qLength coord) U.carrier f → PhysicalMeanDomain.PeriodicOn U.carrier f →
      (∀ s ∈ U.carrier, PressureStream.pressureMass f s = 0) →
      ∀ A : ℝ, 0 ≤ A → ∀ M : ℝ, M ≠ 0 → ∀ z : GaugeAliasDecay.Point TorusInverse.Plane, z.2.1 ∈ U.carrier →
      (∀ j ≤ m + 3 * p, ∀ R : ℝ, ∀ Y : TorusInverse.Plane,
        ‖iteratedFDeriv ℝ j f (R, (z.2.1, Y))‖ ≤ A) → ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (compactAlias d a b M (qLength coord) (vector direction) f) z‖ ≤
          K * A * (|M|⁻¹) ^ p := by
  obtain ⟨c, e, _, hc, hce, _, hl, hleft, hright, _⟩ := qLength_reference_bounds U ha hab
  obtain ⟨K, hK, hbK⟩ := physicalTotal_finiteJets_local_center_zero (S := TorusInverse.Plane) direction hc hce hd c e m p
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

end MovingAlias

end ProofAudit.ZeroLossCentering

#print axioms ProofAudit.ZeroLossCentering.iteratedFDeriv_translateAverage
#print axioms ProofAudit.ZeroLossCentering.norm_jet_translateAverage_le
#print axioms ProofAudit.ZeroLossCentering.liftedAverage_eq_mean
#print axioms ProofAudit.ZeroLossCentering.norm_jet_liftedAverage_le
#print axioms ProofAudit.ZeroLossCentering.realCentered_jet_le_two
#print axioms ProofAudit.ZeroLossCentering.realCentered_finiteJets_zero
#print axioms ProofAudit.ZeroLossCentering.realCenterSource_finiteJets_zero
#print axioms ProofAudit.ZeroLossCentering.realCenterSource_finiteJets_fiber_zero
#print axioms ProofAudit.ZeroLossCentering.real_exactAlias_finiteJets_of_integratedMean_zero_center_zero
#print axioms ProofAudit.ZeroLossCentering.real_totalIntegral_finiteJets_fiber_of_mass_zero_center_zero

#print axioms ProofAudit.ZeroLossCentering.physicalTotal_finiteJets_fiber_center_zero
#print axioms ProofAudit.ZeroLossCentering.physicalTotal_finiteJets_local_center_zero
#print axioms ProofAudit.ZeroLossCentering.compactAlias_finiteJets_local_center_zero
