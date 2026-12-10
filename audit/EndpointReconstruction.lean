import audit.EndpointOscillatory

/-! Actual reconstruction of a translated integral from its oscillatory
Fourier coefficients. The auxiliary smoothness majorant is used only to
justify the exchange of sum and integral, not in the final quantitative
bound. -/

noncomputable section
namespace ProofAudit.EndpointReconstruction
open NavierStokes NavierStokes.TorusInverse
open ProofAudit.EndpointOscillatory
open Set MeasureTheory
open scoped ContDiff Interval BigOperators Topology

noncomputable def translatedTerm (d : Direction) (M : ℝ)
    (f : ParametricTorusInverse.Source) (z : ℝ × Plane)
    (k : Frequency) (t : ℝ) : ℂ :=
  ParametricTorusInverse.coefficient f t k *
    mode k (z.2 + (M * (t - z.1)) • vector d)

theorem translatedTerm_continuous (d : Direction) (M : ℝ)
    {f : ParametricTorusInverse.Source} (hf : ContDiff ℝ ∞ f)
    (z : ℝ × Plane) (k : Frequency) :
    Continuous (translatedTerm d M f z k) := by
  unfold translatedTerm
  exact (ParametricTorusInverse.coefficient_smooth hf k).continuous.mul
    ((continuous_mode k).comp
      (continuous_const.add ((continuous_const.mul
        (continuous_id.sub continuous_const)).smul continuous_const)))

theorem translatedTerm_norm (d : Direction) (M : ℝ)
    (f : ParametricTorusInverse.Source) (z : ℝ × Plane) (k : Frequency) (t : ℝ) :
    ‖translatedTerm d M f z k t‖ = ‖ParametricTorusInverse.coefficient f t k‖ := by
  rw [translatedTerm, norm_mul, norm_mode, mul_one]

theorem translatedTerm_sum (d : Direction) (M : ℝ)
    {f : ParametricTorusInverse.Source} (hf : ContDiff ℝ ∞ f)
    (hp : ParametricTorusInverse.Periodic f) (z : ℝ × Plane) (t : ℝ) :
    (∑' k : Frequency, translatedTerm d M f z k t) =
      f (t, z.2 + (M * (t - z.1)) • vector d) :=
  SmoothFourierData.series_coefficient (ParametricTorusInverse.slice_smooth hf t)
    (hp t) _

theorem translatedTerm_integral (d : Direction) (M a b : ℝ)
    (f : ParametricTorusInverse.Source) (z : ℝ × Plane) (k : Frequency) :
    (∫ t in a..b, translatedTerm d M f z k t) =
      mode k (z.2 - (M * z.1) • vector d) *
        oscIntegral a b (omega * (M : ℂ) * (symbol d k : ℂ))
          (fun t => ParametricTorusInverse.coefficient f t k) := by
  have he (t : ℝ) : z.2 + (M * (t - z.1)) • vector d =
      (z.2 - (M * z.1) • vector d) + (M * t) • vector d := by
    rw [mul_sub, sub_smul]
    abel
  have hkernel (t : ℝ) : oscKernel (omega * (symbol d k : ℂ)) (M * t) =
      oscKernel (omega * (M : ℂ) * (symbol d k : ℂ)) t := by
    unfold oscKernel
    congr 1
    push_cast
    ring
  have hfun : translatedTerm d M f z k =
      fun t => mode k (z.2 - (M * z.1) • vector d) *
        (ParametricTorusInverse.coefficient f t k *
          oscKernel (omega * (M : ℂ) * (symbol d k : ℂ)) t) := by
    funext t
    rw [translatedTerm, he, mode_translate_direction, hkernel]
    ring
  rw [hfun, intervalIntegral.integral_const_mul]
  rfl

/-- Smoothness supplies a summable majorant on the compact radial interval.
It does not enter the quantitative endpoint constant. -/
theorem translatedTerm_integral_norm_summable (d : Direction) (M : ℝ)
    {a b : ℝ} (hab : a ≤ b)
    {f : ParametricTorusInverse.Source} (hf : ContDiff ℝ ∞ f)
    (hp : ParametricTorusInverse.Periodic f) (z : ℝ × Plane) :
    Summable (fun k : Frequency =>
      ∫ t in a..b, ‖translatedTerm d M f z k t‖) := by
  obtain ⟨C, hC, hbound⟩ :=
    ParametricTorusInverse.exists_uniform_coefficient_bound hf hp 4 a b
  have hpoint (k : Frequency) (t : ℝ) (ht : t ∈ Icc a b) :
      ‖translatedTerm d M f z k t‖ ≤ C * (weight k ^ 4)⁻¹ := by
    rw [translatedTerm_norm, ← div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos (weight_pos k) 4)).mpr
    simpa only [mul_comm] using hbound t ht k
  apply Summable.of_nonneg_of_le
    (g := fun k : Frequency => ∫ t in a..b, ‖translatedTerm d M f z k t‖)
  · intro k
    rw [intervalIntegral.integral_of_le hab]
    exact integral_nonneg (fun t => norm_nonneg _)
  · intro k
    calc
      _ ≤ ∫ _ in a..b, C * (weight k ^ 4)⁻¹ :=
        intervalIntegral.integral_mono_on hab
          ((translatedTerm_continuous d M hf z k).norm.intervalIntegrable a b)
          (continuous_const.intervalIntegrable a b) (hpoint k)
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]
  · exact (SmoothFourierData.summable_weight_inv_four.mul_left C).mul_left (b-a)

/-- Reconstruction uses the actual Fourier coefficients, with both the
summability and the interchange of summation and integration proved. -/
theorem totalIntegral_eq_tsum_translatedTerm (d : Direction) (M : ℝ)
    {a b : ℝ} (hab : a ≤ b)
    {f : ParametricTorusInverse.Source} (hf : ContDiff ℝ ∞ f)
    (hp : ParametricTorusInverse.Periodic f)
    (hs : RadialAlias.RadiallySupported a b f) (z : ℝ × Plane) :
    TransportPrimitive.totalIntegral M (vector d) f z =
      ∑' k : Frequency, ∫ t in a..b, translatedTerm d M f z k t := by
  have hi (k : Frequency) :
      Integrable (translatedTerm d M f z k) (volume.restrict (Ioc a b)) :=
    ((translatedTerm_continuous d M hf z k).intervalIntegrable a b).1
  have hn := translatedTerm_integral_norm_summable d M hab hf hp z
  simp_rw [intervalIntegral.integral_of_le hab] at hn
  rw [TransportPrimitive.totalIntegral_eq_radialInterval hf.continuous hs,
    intervalIntegral.integral_of_le hab]
  simp_rw [intervalIntegral.integral_of_le hab]
  rw [integral_tsum_of_summable_integral_norm hi hn]
  simp_rw [translatedTerm_sum d M hf hp z]

theorem oscIntegral_coeff_summable_norm (d : Direction) (M : ℝ)
    {a b : ℝ} (hab : a ≤ b)
    {f : ParametricTorusInverse.Source} (hf : ContDiff ℝ ∞ f)
    (hp : ParametricTorusInverse.Periodic f) (z : ℝ × Plane) :
    Summable (fun k : Frequency =>
      ‖oscIntegral a b (omega * (M : ℂ) * (symbol d k : ℂ))
        (fun t => ParametricTorusInverse.coefficient f t k)‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _
    (translatedTerm_integral_norm_summable d M hab hf hp z)
  intro k
  have h := intervalIntegral.norm_integral_le_integral_norm
    (μ := volume) (f := translatedTerm d M f z k) hab
  rw [translatedTerm_integral, norm_mul, norm_mode, one_mul] at h
  exact h

/-- The desired operator bound follows from any uniform finite-set bound
on actual oscillatory coefficient integrals. The zero mode is included
only when it vanishes, as required by the existing mean condition. -/
theorem totalIntegral_norm_le_of_finite_osc_sums (d : Direction) (M : ℝ)
    {a b K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K)
    {f : ParametricTorusInverse.Source} (hf : ContDiff ℝ ∞ f)
    (hp : ParametricTorusInverse.Periodic f)
    (hs : RadialAlias.RadiallySupported a b f)
    (hmean : ParametricTorusInverse.ZeroMean f)
    (hfinite : ∀ s : Finset Frequency, (∀ k ∈ s, k ≠ 0) →
      ∑ k ∈ s, ‖oscIntegral a b (omega * (M : ℂ) * (symbol d k : ℂ))
        (fun t => ParametricTorusInverse.coefficient f t k)‖ ≤ K)
    (z : ℝ × Plane) :
    ‖TransportPrimitive.totalIntegral M (vector d) f z‖ ≤ K := by
  classical
  let A : Frequency → ℂ := fun k =>
    oscIntegral a b (omega * (M : ℂ) * (symbol d k : ℂ))
      (fun t => ParametricTorusInverse.coefficient f t k)
  have hz : A 0 = 0 := by
    have he : ∀ t : ℝ, ParametricTorusInverse.coefficient f t 0 = 0 := hmean
    simp [A, oscIntegral, he]
  have hall (s : Finset Frequency) : ∑ k ∈ s, ‖A k‖ ≤ K := by
    have he : ∑ k ∈ s, ‖A k‖ = ∑ k ∈ s.filter (fun k => k ≠ 0), ‖A k‖ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k hk
      by_cases h : k = 0
      · simp [h, hz]
      · simp [h]
    rw [he]
    exact hfinite _ (fun k hk => (Finset.mem_filter.mp hk).2)
  have hsum : Summable (fun k => ‖A k‖) :=
    oscIntegral_coeff_summable_norm d M hab hf hp z
  have hsums : ∑' k : Frequency, ‖A k‖ ≤ K :=
    tsum_le_of_sum_le' hK hall
  rw [totalIntegral_eq_tsum_translatedTerm d M hab hf hp hs z]
  simp_rw [translatedTerm_integral]
  have hn : Summable (fun k : Frequency =>
      ‖mode k (z.2 - (M * z.1) • vector d) * A k‖) := by
    simpa only [norm_mul, norm_mode, one_mul] using hsum
  change ‖∑' k : Frequency, mode k (z.2 - (M * z.1) • vector d) * A k‖ ≤ K
  exact (norm_tsum_le_tsum_norm hn).trans (by simpa only [norm_mul, norm_mode, one_mul] using hsums)

end ProofAudit.EndpointReconstruction

#print axioms ProofAudit.EndpointReconstruction.translatedTerm_continuous
#print axioms ProofAudit.EndpointReconstruction.translatedTerm_norm
#print axioms ProofAudit.EndpointReconstruction.translatedTerm_sum
#print axioms ProofAudit.EndpointReconstruction.translatedTerm_integral
#print axioms ProofAudit.EndpointReconstruction.translatedTerm_integral_norm_summable
#print axioms ProofAudit.EndpointReconstruction.totalIntegral_eq_tsum_translatedTerm
#print axioms ProofAudit.EndpointReconstruction.oscIntegral_coeff_summable_norm
#print axioms ProofAudit.EndpointReconstruction.totalIntegral_norm_le_of_finite_osc_sums
