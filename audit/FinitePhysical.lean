import audit.FiniteMassIdentity

/-! Finite-order physical normalization: actual coordinate map and Jacobian,
compact-strip boundary control and the physical total integral. Candidates
adapt the already checked smooth proofs without changing the operators. -/
noncomputable section
namespace ProofAudit.FinitePhysical
open NavierStokes NavierStokes.RadialPullback NavierStokes.WeightedRadialPrimitive
open NavierStokes.TorusInverse NavierStokes.JetBounds NavierStokes.UniformFourierAlias
open NavierStokes.GaugeAliasDecay (Point fiberShell)
open NavierStokes.PressureStream (Lift pressureMass torusAverage torusAverage_supported)
open ProofAudit.FiniteMassIdentity ProofAudit.FiniteRealFiberEndpoint
open Set Filter Function MeasureTheory
open scoped ContDiff Interval Topology BigOperators

section Radial
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem normalizeSource_contDiff_finite {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (n : ℕ)
    {g : ℝ × E → V} (hg : ContDiff ℝ (n : ℕ∞) g) :
    ContDiff ℝ (n : ℕ∞) (normalizeSource d a g) :=
  (((sourceMultiplier_contDiff ha hd).of_le (by simp)).comp contDiff_fst).smul
    (hg.comp ((liftChart_contDiff (inverseChart_contDiff ha d)).of_le (by simp)))

theorem normalizeSource_continuous {a d : ℝ} (ha : 0 < a) (hd : 0 < d)
    {g : ℝ × E → V} (hg : Continuous g) : Continuous (normalizeSource d a g) :=
  (normalizeSource_contDiff_finite ha hd 0 (contDiff_zero.mpr hg)).continuous


theorem radial_comp_finiteJets_uniform_finite (a b : ℝ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (F : ℝ × E → V), ContDiff ℝ (m : ℕ∞) F →
      ∀ (z : ℝ × E), z.1 ∈ Icc a b → ∀ C : ℝ, 0 ≤ C →
      (∀ i : ℕ, i ≤ m → ‖iteratedFDeriv ℝ i F (liftChart φ z)‖ ≤ C) →
      ∀ j : ℕ, j ≤ m → ‖iteratedFDeriv ℝ j (F ∘ liftChart φ) z‖ ≤ K * C := by
  obtain ⟨B, hB, hb⟩ := liftChart_positive_jets_bound (E := E) a b hφ m
  refine ⟨(m.factorial : ℝ) * B ^ m, mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans hB) _), ?_⟩
  intro F hF z hz C hC hsource j hj
  have h := norm_iteratedFDeriv_comp_le hF ((liftChart_contDiff hφ).of_le (by simp)) (by exact_mod_cast hj) z
    (fun i hi => hsource i (hi.trans hj)) (fun i hi hij =>
      (hb i hi (hij.trans hj) z hz).trans (by
        calc
          B = B ^ (1 : ℕ) := by simp
          _ ≤ B ^ i := pow_le_pow_right₀ hB hi))
  calc
    _ ≤ (j.factorial : ℝ) * C * B ^ j := h
    _ ≤ (m.factorial : ℝ) * C * B ^ m :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj) hC)
        (pow_le_pow_right₀ hB hj) (pow_nonneg (zero_le_one.trans hB) _)
        (mul_nonneg (Nat.cast_nonneg _) hC)
    _ = ((m.factorial : ℝ) * B ^ m) * C := by ring

theorem radial_multiplier_finiteJets_uniform_finite (a b : ℝ) {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (F : ℝ × E → V), ContDiff ℝ (m : ℕ∞) F →
      ∀ (z : ℝ × E), z.1 ∈ Icc a b → ∀ C : ℝ, 0 ≤ C →
      (∀ i : ℕ, i ≤ m → ‖iteratedFDeriv ℝ i F z‖ ≤ C) →
      ∀ j : ℕ, j ≤ m →
        ‖iteratedFDeriv ℝ j (fun y : ℝ × E => h y.1 • F y) z‖ ≤ K * C := by
  obtain ⟨B, hB, hb⟩ := cutoff_finiteJet_bound (E := E) a b h hh m
  refine ⟨(2 : ℝ) ^ m * B, mul_nonneg (by positivity) hB, ?_⟩
  intro F hF z hz C hC hsource j hj
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun y : ℝ × E => h y.1) z‖ * ‖iteratedFDeriv ℝ (j - i) F z‖ :=
      norm_iteratedFDeriv_smul_le (((hh.comp contDiff_fst) : ContDiff ℝ ∞ (fun y : ℝ × E => h y.1)).of_le (by simp)) hF z (by exact_mod_cast hj)
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * B * C := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hb i ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hj) z hz)
          (Nat.cast_nonneg _))
        (hsource (j - i) ((Nat.sub_le _ _).trans hj)) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) hB)
    _ = (2 : ℝ) ^ j * B * C := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      exact_mod_cast Nat.sum_range_choose j
    _ ≤ ((2 : ℝ) ^ m * B) * C :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hB) hC

theorem normalized_radial_integral_continuous {a R d : ℝ} (ha : 0 < a) (hd : 0 < d) (hR : a ≤ R)
    {g : ℝ × E → V} (hg : Continuous g) (M U₀ : ℝ) (v Y : E) :
    (∫ U in (a ^ d)..(R ^ d), normalizeSource d a g (U, Y + (M * (U - U₀)) • v)) =
      ∫ s in a..R, g (s, Y + (M * (s ^ d - U₀)) • v) := by
  let F : ℝ → V := fun U => normalizeSource d a g (U, Y + (M * (U - U₀)) • v)
  have hF : Continuous F := (normalizeSource_continuous ha hd hg).comp
    (continuous_id.prodMk (continuous_const.add
      ((continuous_const.mul (continuous_id.sub continuous_const)).smul continuous_const)))
  rw [← power_substitution ha hR F hF]
  apply intervalIntegral.integral_congr
  intro s hs
  have has : a ≤ s := by
    have hs' : s ∈ Icc a R := by simpa only [uIcc_of_le hR] using hs
    exact hs'.1
  dsimp only [F]
  rw [normalizeSource_at_power ha hd has, smul_smul,
    mul_inv_cancel₀ (radialJacobian_pos hd (ha.trans_le has)).ne', one_smul]

end Radial

section Physical
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

theorem pressureMass_eq_interval_continuous {a b : ℝ} {f : Lift S → ℝ}
    (hf : Continuous f) (hp : SourcePeriodic f) (hs : RadialAlias.RadiallySupported a b f) (s : S) :
    pressureMass f s = ∫ r in a..b, torusAverage f (r, s) := by
  symm
  apply intervalIntegral.integral_eq_integral_of_support_subset
  have hcont : Continuous (fun r => torusAverage f (r, s)) :=
    (sourceMean_continuous hf hp).comp (continuous_id.prodMk continuous_const)
  have hopen : support (fun r => torusAverage f (r, s)) ⊆ Ioo a b := by
    simpa only [interior_Icc] using hcont.isOpen_support.subset_interior_iff.mpr
      (show support (fun r => torusAverage f (r, s)) ⊆ Icc a b from
        fun r hr => torusAverage_supported hs hr)
  exact hopen.trans Ioo_subset_Ioc_self

theorem normalizeSource_mean_integral_continuous {c e d : ℝ} (hc : 0 < c) (hce : c < e) (hd : 0 < d)
    {f : Point S → ℝ} (hf : Continuous f) (hp : SourcePeriodic f) (hs : RadialAlias.RadiallySupported c e f) (s : S) :
    (∫ u in (c ^ d)..(e ^ d), sourceMean (RadialPullback.normalizeSource d c f) (u, s)) =
      PressureStream.pressureMass f s := by
  have he (u : ℝ) : sourceMean (RadialPullback.normalizeSource d c f) (u, s) =
      RadialPullback.normalizeSource d c (PressureStream.torusAverage f) (u, s) := by
    change PressureStream.torusAverage (RadialPullback.normalizeSource d c f) (u, s) = _
    rw [TemporalMeanUpdate.normalizeSource_torusAverage]
    rfl
  simp_rw [he]
  have hi := normalized_radial_integral_continuous hc hd hce.le
    (sourceMean_continuous hf hp) 0 0 (0 : S) s
  simp only [zero_mul, zero_smul, add_zero] at hi
  change (∫ u in (c ^ d)..(e ^ d),
    RadialPullback.normalizeSource d c (PressureStream.torusAverage f) (u, s)) =
      ∫ r in c..e, PressureStream.torusAverage f (r, s) at hi
  exact hi.trans (pressureMass_eq_interval_continuous hf hp hs s).symm

theorem normalizeSource_unweighted_fiber_finite {c e d : ℝ} (hc : 0 < c) (hce : c < e)
    (hd : 0 < d) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : PressureStream.Lift S → ℝ), ContDiff ℝ (m : ℕ∞) f →
      RadialAlias.RadiallySupported c e f → ∀ A : ℝ, 0 ≤ A → ∀ s : S,
      (∀ j ≤ m, ∀ R ∈ Ioo c e, ∀ Y : PressureStream.Plane,
        ‖iteratedFDeriv ℝ j f (R, (s, Y))‖ ≤ A) →
      ∀ z : PressureStream.Lift S, z.2.1 = s → ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (normalizeSource d c f) z‖ ≤ K * A := by
  obtain ⟨KC, hKC, hbC⟩ := radial_comp_finiteJets_uniform_finite
    (E := S × PressureStream.Plane) (V := ℝ) (c ^ d) (e ^ d) (inverseChart_contDiff hc d) m
  obtain ⟨KM, hKM, hbM⟩ := radial_multiplier_finiteJets_uniform_finite
    (E := S × PressureStream.Plane) (V := ℝ) (c ^ d) (e ^ d) (sourceMultiplier_contDiff hc hd) m
  refine ⟨KM * KC, mul_nonneg hKM hKC, ?_⟩
  intro f hf hs A hA s hin z hz j hj
  by_cases hR : z.1 ∈ Ioo (c ^ d) (e ^ d)
  · have hr := inverseChart_mem hc hce hd hR
    have hcomp (i : ℕ) (hi : i ≤ m) :
        ‖iteratedFDeriv ℝ i (f ∘ liftChart (inverseChart d c)) z‖ ≤ KC * A :=
      hbC f hf z ⟨hR.1.le, hR.2.le⟩ A hA
        (fun k hk => by
          change ‖iteratedFDeriv ℝ k f (inverseChart d c z.1, (z.2.1, z.2.2))‖ ≤ A
          rw [hz]
          exact hin k hk _ hr z.2.2) i hi
    have hmul := hbM (f ∘ liftChart (inverseChart d c))
      (hf.comp ((liftChart_contDiff (inverseChart_contDiff hc d)).of_le (by simp)))
      z ⟨hR.1.le, hR.2.le⟩ (KC * A) (mul_nonneg hKC hA) hcomp j hj
    change ‖iteratedFDeriv ℝ j (normalizeSource d c f) z‖ ≤ KM * (KC * A) at hmul
    simpa only [mul_assoc] using hmul
  · have hN := normalizeSource_contDiff_finite hc hd m hf
    rw [MeanMomentBounds.supported_zero_outside_open
      (hN.continuous_iteratedFDeriv (by exact_mod_cast hj))
      (TransportPrimitive.iteratedFDeriv_supported (normalizeSource_supported hc hce hd hs) j) hR,
      norm_zero]
    exact mul_nonneg (mul_nonneg hKM hKC) hA

theorem physicalTotal_contDiff_finite {c e d M : ℝ} (hc : 0 < c) (hce : c < e)
    (hd : 0 < d) (n : ℕ) (v : S × Plane) {f : Point S → ℝ}
    (hf : ContDiff ℝ (n : ℕ∞) f) (hs : RadialAlias.RadiallySupported c e f) :
    ContDiff ℝ (n : ℕ∞) (PressureStream.physicalTotal d c M v f) :=
  (real_totalIntegral_contDiff_finite n (normalizeSource_contDiff_finite hc hd n hf)
    (normalizeSource_supported hc hce hd hs)).comp
      ((liftChart_contDiff (powerChart_contDiff hc d)).of_le (by simp))

theorem physicalTotal_endpoint_fiber_finite (direction : Direction) {c e d : ℝ}
    (hc : 0 < c) (hce : c < e) (hd : 0 < d) (rlo rhi : ℝ) (m p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : Point S → ℝ), ContDiff ℝ ((m + 2 * p : ℕ) : ℕ∞) f →
      RadialAlias.RadiallySupported c e f → SourcePeriodic f →
      (∀ s, PressureStream.pressureMass f s = 0) → ∀ A : ℝ, 0 ≤ A → ∀ s : S,
      (∀ j ≤ m + 2 * p, ∀ R ∈ Ioo c e, ∀ Y : Plane,
        ‖iteratedFDeriv ℝ j f (R, (s, Y))‖ ≤ A) →
      ∀ M : ℝ, M ≠ 0 → ∀ z : Point S, z.1 ∈ Icc rlo rhi → z.2.1 = s → ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (PressureStream.physicalTotal d c M ((0 : S), vector direction) f) z‖ ≤
          K * A * (|M|⁻¹) ^ p := by
  obtain ⟨KN, hKN, hbN⟩ := normalizeSource_unweighted_fiber_finite (S := S)
    hc hce hd (m + 2 * p)
  obtain ⟨KT, hKT, hbT⟩ := real_totalIntegral_endpoint_fiber_of_mass_zero_finite (S := S) direction
    (Real.rpow_le_rpow hc.le hce.le hd.le) m p
  obtain ⟨KP, hKP, hbP⟩ := radial_comp_finiteJets_uniform_finite
    (E := S × Plane) (V := ℝ) rlo rhi (RadialPullback.powerChart_contDiff hc d) m
  refine ⟨KP * KT * KN, mul_nonneg (mul_nonneg hKP hKT) hKN, ?_⟩
  intro f hf hs hp hm A hA s hin M hM z hz hzs j hj
  have hN := normalizeSource_contDiff_finite hc hd (m + 2 * p) hf
  have hsN := RadialPullback.normalizeSource_supported hc hce hd hs
  have hpN := TemporalMeanUpdate.normalizeSource_periodic d c hp
  have hmN (t : S) : (∫ u in (c ^ d)..(e ^ d),
      sourceMean (RadialPullback.normalizeSource d c f) (u, t)) = 0 := by
    rw [normalizeSource_mean_integral_continuous hc hce hd hf.continuous hp hs, hm]
  have hbound : FiniteJetBound (m + 2 * p) (RadialPullback.normalizeSource d c f)
      (fiberShell (c ^ d) (e ^ d) s) (KN * A) := by
    intro k hk w hw
    exact hbN f hf hs A hA s hin w hw.2 k hk
  have htot := hbT _ hN hpN hmN hsN (KN * A) (mul_nonneg hKN hA) s hbound M hM
  have hA' : 0 ≤ KT * (KN * A) * (|M|⁻¹) ^ p := by positivity
  have hh := hbP (TransportPrimitive.totalIntegral M ((0 : S), vector direction)
    (RadialPullback.normalizeSource d c f)) (real_totalIntegral_contDiff_finite m (hN.of_le (by exact_mod_cast (show m ≤ m + 2 * p by omega))) hsN)
    z hz _ hA' (fun k hk => htot k hk (RadialPullback.liftChart
      (RadialPullback.powerChart d c) z) hzs) j hj
  exact hh.trans_eq (by ring)

end Physical
end ProofAudit.FinitePhysical

#print axioms ProofAudit.FinitePhysical.normalizeSource_contDiff_finite

#print axioms ProofAudit.FinitePhysical.normalizeSource_continuous

#print axioms ProofAudit.FinitePhysical.radial_comp_finiteJets_uniform_finite

#print axioms ProofAudit.FinitePhysical.radial_multiplier_finiteJets_uniform_finite

#print axioms ProofAudit.FinitePhysical.normalized_radial_integral_continuous

#print axioms ProofAudit.FinitePhysical.pressureMass_eq_interval_continuous

#print axioms ProofAudit.FinitePhysical.normalizeSource_mean_integral_continuous

#print axioms ProofAudit.FinitePhysical.normalizeSource_unweighted_fiber_finite

#print axioms ProofAudit.FinitePhysical.physicalTotal_contDiff_finite

#print axioms ProofAudit.FinitePhysical.physicalTotal_endpoint_fiber_finite
