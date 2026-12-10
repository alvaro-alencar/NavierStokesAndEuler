import NavierStokes.GaugeAliasDecay

/-!
# Three derivative orders per radial integration by parts

Research candidate, separate from the verified inverse estimate.
Reuse the existing inverse and integration-by-parts identities. The certified
two-order inverse bound plus one slow derivative gives a budget of m + 3*p.
The four-order mean subtraction budget is retained in this stage.
No original theorem is replaced. CI must verify the new statements.
-/

noncomputable section

open Set Function Filter MeasureTheory
open scoped ContDiff Interval Topology BigOperators

namespace NavierStokes.UniformFourierAlias

open TorusInverse JetBounds
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

theorem totalIntegral_finiteJets_loss_three (d : Direction) {a b : ℝ} (hab : a ≤ b) (m p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : ℝ × (S × Plane) → ℂ), Admissible a b f →
      ∀ C : ℝ, 0 ≤ C → FiniteJetBound (m + 3 * p) f (Prod.fst ⁻¹' Icc a b) C →
      ∀ M : ℝ, M ≠ 0 → ∀ j ≤ m, ∀ z : ℝ × (S × Plane),
        ‖iteratedFDeriv ℝ j (TransportPrimitive.totalIntegral M ((0 : S), vector d) f) z‖ ≤
          K * C * (|M|⁻¹) ^ p := by
  apply totalIntegral_uniform_of_inverse (Admissible a b) (familyInverse d) 2 hab
    (fun _ hf => ⟨hf.1, hf.2.2.2⟩)
    (fun _ hf => familyInverse_smooth d hf.1 hf.2.1)
    (fun _ hf => familyInverse_supported d hf.2.2.2)
    (fun _ hf => familyInverse_solves d hf.1 hf.2.1 hf.2.2.1)
    (fun _ hf => admissible_step d hf) _ m p
  intro k
  obtain ⟨K, hK, hb⟩ := familyInverse_finiteJets_two (S := S) d a b k
  exact ⟨K, hK, fun f hf C hC hsource => hb f C hf.1 hf.2.1 hC hsource⟩

theorem exactAlias_finiteJets_loss_three (d : Direction) {a b : ℝ} {χ : ℝ → ℝ}
    (hab : a ≤ b) (hχ : ContDiff ℝ ∞ χ)
    (hleft : ∀ u ≤ a, χ u = 0) (hright : ∀ u, b ≤ u → χ u = 1) (m p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : ℝ × (S × Plane) → ℂ), Admissible a b f →
      ∀ C : ℝ, 0 ≤ C → FiniteJetBound (m + 3 * p) f (Prod.fst ⁻¹' Icc a b) C →
      ∀ M : ℝ, M ≠ 0 → ∀ j ≤ m, ∀ z : ℝ × (S × Plane),
        ‖iteratedFDeriv ℝ j (exactAlias χ M ((0 : S), vector d) f) z‖ ≤
          K * C * (|M|⁻¹) ^ p := by
  apply exactAlias_uniform_of_inverse (Admissible a b) (familyInverse d) 2 hab hχ hleft hright
    (fun _ hf => ⟨hf.1, hf.2.2.2⟩)
    (fun _ hf => familyInverse_smooth d hf.1 hf.2.1)
    (fun _ hf => familyInverse_supported d hf.2.2.2)
    (fun _ hf => familyInverse_solves d hf.1 hf.2.1 hf.2.2.1)
    (fun _ hf => admissible_step d hf) _ m p
  intro k
  obtain ⟨K, hK, hb⟩ := familyInverse_finiteJets_two (S := S) d a b k
  exact ⟨K, hK, fun f hf C hC hsource => hb f C hf.1 hf.2.1 hC hsource⟩

theorem real_totalIntegral_finiteJets_loss_three (d : Direction) {a b : ℝ} (hab : a ≤ b) (m p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : ℝ × (S × Plane) → ℝ), ContDiff ℝ ∞ f → SourcePeriodic f →
      (∀ q, sourceMean f q = 0) → RadialAlias.RadiallySupported a b f →
      ∀ C : ℝ, 0 ≤ C → FiniteJetBound (m + 3 * p) f (Prod.fst ⁻¹' Icc a b) C →
      ∀ M : ℝ, M ≠ 0 → ∀ j ≤ m, ∀ z : ℝ × (S × Plane),
        ‖iteratedFDeriv ℝ j (TransportPrimitive.totalIntegral M ((0 : S), vector d) f) z‖ ≤
          K * C * (|M|⁻¹) ^ p := by
  obtain ⟨K, hK, hb⟩ := totalIntegral_finiteJets_loss_three (S := S) d hab m p
  refine ⟨K, hK, ?_⟩
  intro f hf hp hm hs C hC hsource M hM j hj z
  rw [← norm_iteratedFDeriv_totalIntegral_complexify hf hs]
  apply hb (complexify f) (admissible_complexify hf hp hm hs) C hC _ M hM j hj z
  intro i hi x hx
  rw [norm_iteratedFDeriv_complexify hf]
  exact hsource i hi x hx

theorem real_exactAlias_finiteJets_loss_three (d : Direction) {a b : ℝ} {χ : ℝ → ℝ}
    (hab : a ≤ b) (hχ : ContDiff ℝ ∞ χ)
    (hleft : ∀ u ≤ a, χ u = 0) (hright : ∀ u, b ≤ u → χ u = 1) (m p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : ℝ × (S × Plane) → ℝ), ContDiff ℝ ∞ f → SourcePeriodic f →
      (∀ q, sourceMean f q = 0) → RadialAlias.RadiallySupported a b f →
      ∀ C : ℝ, 0 ≤ C → FiniteJetBound (m + 3 * p) f (Prod.fst ⁻¹' Icc a b) C →
      ∀ M : ℝ, M ≠ 0 → ∀ j ≤ m, ∀ z : ℝ × (S × Plane),
        ‖iteratedFDeriv ℝ j (exactAlias χ M ((0 : S), vector d) f) z‖ ≤ K * C * (|M|⁻¹) ^ p := by
  obtain ⟨K, hK, hb⟩ := exactAlias_finiteJets_loss_three (S := S) d hab hχ hleft hright m p
  refine ⟨K, hK, ?_⟩
  intro f hf hp hm hs C hC hsource M hM j hj z
  rw [← norm_iteratedFDeriv_exactAlias_complexify hχ hf hs]
  apply hb (complexify f) (admissible_complexify hf hp hm hs) C hC _ M hM j hj z
  intro i hi x hx
  rw [norm_iteratedFDeriv_complexify hf]
  exact hsource i hi x hx

theorem real_exactAlias_finiteJets_of_integratedMean_zero_loss_three (d : Direction)
    {a b : ℝ} {χ : ℝ → ℝ} (hab : a ≤ b) (hχ : ContDiff ℝ ∞ χ)
    (hleft : ∀ u ≤ a, χ u = 0) (hright : ∀ u, b ≤ u → χ u = 1) (m p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : ℝ × (S × Plane) → ℝ), ContDiff ℝ ∞ f → SourcePeriodic f →
      (∀ s, (∫ U in a..b, sourceMean f (U, s)) = 0) → RadialAlias.RadiallySupported a b f →
      ∀ C : ℝ, 0 ≤ C → FiniteJetBound (m + 3 * p + 4) f (Prod.fst ⁻¹' Icc a b) C →
      ∀ M : ℝ, M ≠ 0 → ∀ j ≤ m, ∀ z : ℝ × (S × Plane),
        ‖iteratedFDeriv ℝ j (exactAlias χ M ((0 : S), vector d) f) z‖ ≤ K * C * (|M|⁻¹) ^ p := by
  obtain ⟨A, hA, ha⟩ := real_exactAlias_finiteJets_loss_three (S := S) d hab hχ hleft hright m p
  obtain ⟨B, hB, hb⟩ := realCenterSource_finiteJets (S := S) a b (m + 3 * p)
  refine ⟨A * B, mul_nonneg hA hB, ?_⟩
  intro f hf hp hm hs C hC hsource M hM j hj z
  rw [exactAlias_eq_realCenterSource χ hf hp hs hm]
  have h := ha (realCenterSource f) (realCenterSource_smooth hf hp) (realCenterSource_periodic hp)
    (realCenterSource_zeroMean hf hp) (realCenterSource_supported hs) (B * C) (mul_nonneg hB hC)
    (hb f C hf hp hC hsource) M hM j hj z
  simpa only [mul_assoc] using h

end NavierStokes.UniformFourierAlias

namespace NavierStokes.GaugeAliasDecay

open TorusInverse JetBounds UniformFourierAlias
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

theorem sourceJet_finiteJets_fiber_loss_three (d : Direction) (a b : ℝ) (p m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : Point S → ℂ), Admissible a b f →
      ∀ C : ℝ, 0 ≤ C → ∀ s : S,
      FiniteJetBound (m + 3 * p) f (fiberShell a b s) C →
      FiniteJetBound m (RadialAlias.sourceJet (familyInverse d) f p) (fiberShell a b s) (K * C) := by
  induction p generalizing m with
  | zero =>
    refine ⟨1, zero_le_one, ?_⟩
    intro f _ C _ s hb
    simpa only [Nat.mul_zero, Nat.add_zero, RadialAlias.sourceJet_zero, one_mul] using hb
  | succ p ih =>
    obtain ⟨A, hA, ha⟩ := ih (m + 1 + 2)
    obtain ⟨B, hB, hb⟩ := familyInverse_finiteJets_fiber_two (S := S) d a b (m + 1)
    refine ⟨B * A, mul_nonneg hB hA, ?_⟩
    intro f hf C hC s hsource
    have hg := sourceJet_mem (Admissible a b) (familyInverse d)
      (fun _ hh => admissible_step d hh) p hf
    have hin : FiniteJetBound (m + 1 + 2 + 3 * p) f (fiberShell a b s) C := by
      convert! hsource using 1
      omega
    have hprev := ha f hf C hC s hin
    have hi := hb _ hg.1 hg.2.1 (A * C) (mul_nonneg hA hC) s hprev
    have hd := finiteJetBound_fixedPartial (familyInverse_smooth d hg.1 hg.2.1) hi
      ((1 : ℝ), (0 : S × Plane)) (by simp)
    rw [RadialAlias.sourceJet_succ]
    simp only [mul_assoc]
    exact hd

theorem totalIntegral_finiteJets_fiber_loss_three (d : Direction) {a b : ℝ}
    (hab : a ≤ b) (m p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : Point S → ℂ), Admissible a b f →
      ∀ C : ℝ, 0 ≤ C → ∀ s : S,
      FiniteJetBound (m + 3 * p) f (fiberShell a b s) C →
      ∀ M : ℝ, M ≠ 0 → ∀ j ≤ m, ∀ z : Point S, z.2.1 = s →
        ‖iteratedFDeriv ℝ j (TransportPrimitive.totalIntegral M ((0 : S), vector d) f) z‖ ≤
          K * C * (|M|⁻¹) ^ p := by
  obtain ⟨B, hB, hb⟩ := sourceJet_finiteJets_fiber_loss_three (S := S) d a b p m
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

theorem real_totalIntegral_finiteJets_fiber_loss_three (d : Direction) {a b : ℝ}
    (hab : a ≤ b) (m p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : Point S → ℝ), ContDiff ℝ ∞ f → SourcePeriodic f →
      (∀ q, sourceMean f q = 0) → RadialAlias.RadiallySupported a b f →
      ∀ C : ℝ, 0 ≤ C → ∀ s : S,
      FiniteJetBound (m + 3 * p) f (fiberShell a b s) C →
      ∀ M : ℝ, M ≠ 0 → ∀ j ≤ m, ∀ z : Point S, z.2.1 = s →
        ‖iteratedFDeriv ℝ j (TransportPrimitive.totalIntegral M ((0 : S), vector d) f) z‖ ≤
          K * C * (|M|⁻¹) ^ p := by
  obtain ⟨K, hK, hb⟩ := totalIntegral_finiteJets_fiber_loss_three (S := S) d hab m p
  refine ⟨K, hK, ?_⟩
  intro f hf hp hm hs C hC s hsource M hM j hj z hz
  rw [← norm_iteratedFDeriv_totalIntegral_complexify hf hs]
  apply hb (complexify f) (admissible_complexify hf hp hm hs) C hC s _ M hM j hj z hz
  intro i hi x hx
  rw [norm_iteratedFDeriv_complexify hf]
  exact hsource i hi x hx

theorem real_totalIntegral_finiteJets_fiber_of_mass_zero_loss_three (d : Direction) {a b : ℝ}
    (hab : a ≤ b) (m p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : Point S → ℝ), ContDiff ℝ ∞ f → SourcePeriodic f →
      (∀ s, (∫ R in a..b, sourceMean f (R, s)) = 0) → RadialAlias.RadiallySupported a b f →
      ∀ C : ℝ, 0 ≤ C → ∀ s : S,
      FiniteJetBound (m + 3 * p + 4) f (fiberShell a b s) C →
      ∀ M : ℝ, M ≠ 0 → ∀ j ≤ m, ∀ z : Point S, z.2.1 = s →
        ‖iteratedFDeriv ℝ j (TransportPrimitive.totalIntegral M ((0 : S), vector d) f) z‖ ≤
          K * C * (|M|⁻¹) ^ p := by
  obtain ⟨A, hA, ha⟩ := real_totalIntegral_finiteJets_fiber_loss_three (S := S) d hab m p
  obtain ⟨B, hB, hb⟩ := realCenterSource_finiteJets_fiber (S := S) a b (m + 3 * p)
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

end NavierStokes.GaugeAliasDecay
