import audit.FinitePhysical

/-! Finite-order slow localization and moving physical cutoff. The auxiliary
smooth bump is identically one on the relevant fiber germ; no derivative of
the bump enters the endpoint constant. Actual operators remain unchanged. -/
noncomputable section
namespace ProofAudit.FinitePhysicalLocal
open NavierStokes NavierStokes.TorusInverse NavierStokes.JetBounds NavierStokes.UniformFourierAlias
open NavierStokes.GaugeAliasDecay (Point fiberShell pressureMass_localize)
open ProofAudit.FinitePhysical
open Set Filter Function MeasureTheory
open scoped ContDiff Interval Topology BigOperators

section Localization
open NavierStokes.PhysicalMeanDomain
variable {S V : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem localize_contDiff_finite (n : ℕ) {U : Set S} (hU : IsOpen U) {c : S → ℝ}
    (hc : ContDiff ℝ ∞ c) (hcs : tsupport c ⊆ U) {f : PressureStream.Lift S → V}
    (hf : ContDiffOn ℝ (n : ℕ∞) f (slowDomain U)) : ContDiff ℝ (n : ℕ∞) (localize c f) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p.2.1 ∈ tsupport c
  · have hcn : ContDiff ℝ (n : ℕ∞) c := hc.of_le (by simp)
    exact ((hcn.comp (contDiff_fst.comp contDiff_snd)).contDiffAt).smul
      (hf.contDiffAt ((slowDomain_open hU).mem_nhds (hcs hp)))
  · have hz : c =ᶠ[𝓝 p.2.1] 0 := (notMem_tsupport_iff_eventuallyEq.mp hp)
    have he : localize c f =ᶠ[𝓝 p] fun _ => 0 := by
      have hm : Tendsto (fun q : PressureStream.Lift S => q.2.1) (𝓝 p) (𝓝 p.2.1) :=
        continuous_snd.fst.continuousAt
      filter_upwards [hm.eventually hz] with q hq
      simp only [localize, hq, Pi.zero_apply, zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq he

theorem exists_fiber_localization_finite [FiniteDimensional ℝ S] (n : ℕ)
    {U : Set S} (hU : IsOpen U) {s : S} (hs : s ∈ U) {f : PressureStream.Lift S → V}
    (hf : ContDiffOn ℝ (n : ℕ∞) f (slowDomain U)) :
    ∃ c : S → ℝ, ContDiff ℝ ∞ c ∧ tsupport c ⊆ U ∧
      ContDiff ℝ (n : ℕ∞) (localize c f) ∧ FiberGerm s (localize c f) f := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hs)
  let c : ContDiffBump s :=
    { rIn := ρ / 4, rOut := ρ / 2, rIn_pos := by positivity,
      rIn_lt_rOut := by linarith }
  have hcs : tsupport c ⊆ U := by
    rw [c.tsupport_eq]
    intro t ht
    exact hball ((Metric.closedBall_subset_ball (by dsimp [c]; linarith)) ht)
  refine ⟨c, c.contDiff, hcs, localize_contDiff_finite n hU c.contDiff hcs hf, ?_⟩
  filter_upwards [c.eventuallyEq_one] with t ht
  intro r Y
  simp only [localize, ht, Pi.one_apply, one_smul]

variable [FiniteDimensional ℝ S]

theorem jet_zero_outside_finite (n : ℕ) {a b : ℝ} {U : Set S} (hU : IsOpen U)
    {f : PressureStream.Lift S → V} (hf : ContDiffOn ℝ (n : ℕ∞) f (slowDomain U))
    (hs : SupportedOn a b U f) {p : PressureStream.Lift S} (hp : p.2.1 ∈ U)
    (hr : p.1 ∉ Ioo a b) (j : ℕ) (hj : j ≤ n) : iteratedFDeriv ℝ j f p = 0 := by
  obtain ⟨c, _, hcs, hcf, he⟩ := exists_fiber_localization_finite n hU hp hf
  rw [← he.jet_eq j p.1 p.2.2]
  exact MeanMomentBounds.supported_zero_outside_open
    (hcf.continuous_iteratedFDeriv (by exact_mod_cast hj))
    (TransportPrimitive.iteratedFDeriv_supported (localize_supported hcs hs) j) hr

end Localization

section Physical
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

theorem physicalTotal_contDiffOn_finite {c e d M : ℝ} (hc : 0 < c) (hce : c < e) (hd : 0 < d)
    (n : ℕ) (v : PressureStream.Plane) {U : Set S} (hU : IsOpen U) {f : Point S → ℝ}
    (hf : ContDiffOn ℝ (n : ℕ∞) f (PhysicalMeanDomain.slowDomain U))
    (hs : PhysicalMeanDomain.SupportedOn c e U f) :
    ContDiffOn ℝ (n : ℕ∞) (PressureStream.physicalTotal d c M ((0 : S), v) f)
      (PhysicalMeanDomain.slowDomain U) := by
  intro z hz
  obtain ⟨χ, _, hχs, hχf, he⟩ := exists_fiber_localization_finite n hU hz hf
  exact ((physicalTotal_contDiff_finite hc hce hd n ((0 : S), v) hχf
    (PhysicalMeanDomain.localize_supported hχs hs)).contDiffAt.congr_of_eventuallyEq
    (((VariableGaugeMean.physicalTotal_fiberLocal d c M v).germ he).eventuallyEq z.1 z.2.2).symm).contDiffWithinAt

theorem physicalTotal_endpoint_local_finite (direction : Direction) {c e d : ℝ}
    (hc : 0 < c) (hce : c < e) (hd : 0 < d) (rlo rhi : ℝ) (m p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (U : Set S), IsOpen U → ∀ (f : Point S → ℝ),
      ContDiffOn ℝ ((m + 2 * p : ℕ) : ℕ∞) f (PhysicalMeanDomain.slowDomain U) →
      PhysicalMeanDomain.SupportedOn c e U f → PhysicalMeanDomain.PeriodicOn U f →
      (∀ s ∈ U, PressureStream.pressureMass f s = 0) → ∀ A : ℝ, 0 ≤ A →
      ∀ M : ℝ, M ≠ 0 → ∀ z : Point S, z.2.1 ∈ U → z.1 ∈ Icc rlo rhi →
      (∀ j ≤ m + 2 * p, ∀ R ∈ Ioo c e, ∀ Y : Plane,
        ‖iteratedFDeriv ℝ j f (R, (z.2.1, Y))‖ ≤ A) → ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (PressureStream.physicalTotal d c M ((0 : S), vector direction) f) z‖ ≤
          K * A * (|M|⁻¹) ^ p := by
  obtain ⟨K, hK, hb⟩ := physicalTotal_endpoint_fiber_finite (S := S) direction hc hce hd rlo rhi m p
  refine ⟨K, hK, ?_⟩
  intro U hU f hf hs hp hm A hA M hM z hz hR hin j hj
  obtain ⟨χ, _, hχs, hχf, he⟩ := exists_fiber_localization_finite (m + 2 * p) hU hz hf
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

end Physical

section Product
theorem product_jet_bound_finite {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {m : ℕ} {U : Set D} (hU : IsOpen U) {f g : D → ℝ}
    (hf : ContDiffOn ℝ (m : ℕ∞) f U) (hg : ContDiffOn ℝ (m : ℕ∞) g U) {z : D} (hz : z ∈ U)
    {j : ℕ} (hj : j ≤ m) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hfa : ∀ i ≤ m, ‖iteratedFDeriv ℝ i f z‖ ≤ A)
    (hgb : ∀ i ≤ m, ‖iteratedFDeriv ℝ i g z‖ ≤ B) :
    ‖iteratedFDeriv ℝ j (fun x => f x * g x) z‖ ≤ (2 : ℝ) ^ m * A * B := by
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i f z‖ * ‖iteratedFDeriv ℝ (j - i) g z‖ :=
      JetBounds.norm_iteratedFDeriv_mul_le_on hU hf hg hz
        (by exact_mod_cast hj)
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * A * B := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hfa i ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hj))
          (Nat.cast_nonneg _))
        (hgb (j - i) ((Nat.sub_le _ _).trans hj)) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) hA)
    _ = (2 : ℝ) ^ j * A * B := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      exact_mod_cast Nat.sum_range_choose j
    _ ≤ (2 : ℝ) ^ m * A * B :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hA) hB

end Product

section Moving
open NavierStokes.VariableGaugeMean NavierStokes.LocalSignedRequest NavierStokes.WeightedClasses
variable {coord a b d : ℝ}

theorem compactAlias_q_contDiffOn_finite (U : SlowRegion coord) (ha : 0 < a) (hab : a < b) (hd : 0 < d) (n : ℕ) (M : ℝ) (v : PressureStream.Plane) {f : GaugeAliasDecay.Point TorusInverse.Plane → ℝ}
    (hf : ContDiffOn ℝ (n : ℕ∞) f (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : SupportedGauge a b (qLength coord) U.carrier f) :
    ContDiffOn ℝ (n : ℕ∞) (compactAlias d a b M (qLength coord) v f)
      (PhysicalMeanDomain.slowDomain U.carrier) := by
  obtain ⟨c, e, L, hc, hce, _, hl, hleft, hright, _⟩ := qLength_reference_bounds U ha hab
  have hfixed : PhysicalMeanDomain.SupportedOn c e U.carrier f := fun z hz hn =>
    ⟨(hleft _ hz).trans (hs z hz hn).1, (hs z hz hn).2.trans (hright _ hz)⟩
  have hC := cutoffRadialDerivative_contDiffOn ha d b
    ((qLength_contDiffOn U.coord_pos U.coord_lt_one).mono (fun s hs => U.time_pos s hs)) hl
  have hJ := physicalTotal_contDiffOn_finite (M := M) hc hce hd n v U.isOpen hf hfixed
  apply ((hC.of_le (by simp)).mul hJ).congr
  intro z hz
  exact compactAlias_reference hc ha hab hd (qLength coord) v hl hleft hs z hz

theorem compactAlias_endpoint_local_finite {coord a b d : ℝ} (U : SlowRegion coord)
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) (direction : Direction) (m p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : GaugeAliasDecay.Point TorusInverse.Plane → ℝ),
      ContDiffOn ℝ ((m + 2 * p : ℕ) : ℕ∞) f (PhysicalMeanDomain.slowDomain U.carrier) →
      SupportedGauge a b (qLength coord) U.carrier f → PhysicalMeanDomain.PeriodicOn U.carrier f →
      (∀ s ∈ U.carrier, PressureStream.pressureMass f s = 0) →
      ∀ A : ℝ, 0 ≤ A → ∀ M : ℝ, M ≠ 0 → ∀ z : GaugeAliasDecay.Point TorusInverse.Plane, z.2.1 ∈ U.carrier →
      (∀ j ≤ m + 2 * p, ∀ R : ℝ, ∀ Y : TorusInverse.Plane,
        ‖iteratedFDeriv ℝ j f (R, (z.2.1, Y))‖ ≤ A) → ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (compactAlias d a b M (qLength coord) (vector direction) f) z‖ ≤
          K * A * (|M|⁻¹) ^ p := by
  obtain ⟨c, e, _, hc, hce, _, hl, hleft, hright, _⟩ := qLength_reference_bounds U ha hab
  obtain ⟨K, hK, hbK⟩ := physicalTotal_endpoint_local_finite (S := TorusInverse.Plane) direction hc hce hd c e m p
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
  have hfm : ContDiffOn ℝ (m : ℕ∞) f (PhysicalMeanDomain.slowDomain U.carrier) :=
    hf.of_le (by exact_mod_cast (show m ≤ m + 2 * p by omega))
  by_cases hr : z.1 ∈ Ioo c e
  · have hJ := physicalTotal_contDiffOn_finite (M := M) hc hce hd m (vector direction) U.isOpen hfm hfixed
    have he : compactAlias d a b M (qLength coord) (vector direction) f =ᶠ[𝓝 z]
        (fun x => cutoffRadialDerivative d a b (qLength coord) x *
          PressureStream.physicalTotal d c M ((0 : TorusInverse.Plane), vector direction) f x) := by
      filter_upwards [(PhysicalMeanDomain.slowDomain_open U.isOpen).mem_nhds hz] with x hx
      exact compactAlias_reference hc ha hab hd (qLength coord) (vector direction) hl hleft hs x hx
    rw [MeanRankUpdate.iteratedFDeriv_congr_germ he j]
    have hh := product_jet_bound_finite (PhysicalMeanDomain.slowDomain_open U.isOpen) (hC.of_le (by simp)) hJ hz hj hB
      (show 0 ≤ K * A * (|M|⁻¹) ^ p by positivity)
      (fun i hi => hbB i hi z ⟨hz, hr.1.le, hr.2.le⟩)
      (fun i hi => hbK U.carrier U.isOpen f hf hfixed hp hm A hA M hM z hz
        ⟨hr.1.le, hr.2.le⟩ (fun k hk R _ Y => hin k hk R Y) i hi)
    exact hh.trans_eq (by ring)
  · rw [jet_zero_outside_finite m U.isOpen
      (compactAlias_q_contDiffOn_finite U ha hab hd m M (vector direction) hfm hs) hAfixed hz hr j hj, norm_zero]
    positivity

end Moving

end ProofAudit.FinitePhysicalLocal

#print axioms ProofAudit.FinitePhysicalLocal.localize_contDiff_finite
#print axioms ProofAudit.FinitePhysicalLocal.exists_fiber_localization_finite
#print axioms ProofAudit.FinitePhysicalLocal.jet_zero_outside_finite
#print axioms ProofAudit.FinitePhysicalLocal.physicalTotal_contDiffOn_finite
#print axioms ProofAudit.FinitePhysicalLocal.physicalTotal_endpoint_local_finite
#print axioms ProofAudit.FinitePhysicalLocal.product_jet_bound_finite
#print axioms ProofAudit.FinitePhysicalLocal.compactAlias_q_contDiffOn_finite
#print axioms ProofAudit.FinitePhysicalLocal.compactAlias_endpoint_local_finite
