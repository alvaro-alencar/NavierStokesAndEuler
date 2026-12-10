import audit.EndpointResonantPhase
import audit.EndpointPellScale
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Mul

/-! An actual complex-valued counterexample to every smaller integer
derivative budget for the translated full-line operator. The lower
bound and the input growth refer to the same source and norm as the
upper estimate. No restriction on the output point is needed.
The analogous real-valued statement is a separate transfer obligation. -/
noncomputable section
namespace ProofAudit.EndpointSharpness
open NavierStokes NavierStokes.TorusInverse NavierStokes.JetBounds
open ProofAudit.EndpointResonance ProofAudit.EndpointResonantPhase
open ProofAudit.EndpointPell ProofAudit.EndpointPellScale
open Set MeasureTheory
open scoped ContDiff Interval BigOperators

/-- Choose a nonnegative real bump, positive throughout the open interval,
and regard it as complex-valued. No existence assumption on the source
is left in the obstruction theorem. -/
theorem exists_nonzero_integral_bump {a b : ℝ} (hab : a < b) :
    ∃ ψ : ℝ → ℂ, ContDiff ℝ ∞ ψ ∧ Function.support ψ ⊆ Icc a b ∧
      0 < ‖∫ t in a..b, ψ t‖ := by
  obtain ⟨g, hgs, hgd, hgr⟩ :
      ∃ g : ℝ → ℝ, Function.support g = Ioo a b ∧ ContDiff ℝ ∞ g ∧
        Set.range g ⊆ Icc 0 1 :=
    (isOpen_Ioo : IsOpen (Ioo a b)).exists_contDiff_support_eq
  have hgn (t : ℝ) : 0 ≤ g t := (hgr (mem_range_self t)).1
  have hgp (t : ℝ) (ht : t ∈ Ioo a b) : 0 < g t := by
    have hn : t ∈ Function.support g := hgs.symm ▸ ht
    exact lt_of_le_of_ne (hgn t) (Ne.symm hn)
  have hi : 0 < ∫ t in a..b, g t :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (hgd.continuous.intervalIntegrable a b) hgp hab
  refine ⟨fun t => (g t : ℂ), Complex.ofRealCLM.contDiff.comp hgd, ?_, ?_⟩
  · intro t ht
    have ht' : t ∈ Function.support g := by
      intro hz
      exact ht (by simp [hz])
    rw [hgs] at ht'
    exact ⟨ht'.1.le, ht'.2.le⟩
  · have hgint : IntervalIntegrable g volume a b :=
      hgd.continuous.intervalIntegrable a b
    have he := Complex.ofRealCLM.intervalIntegral_comp_comm (μ := volume) hgint
    change (∫ t in a..b, (g t : ℂ)) = ((∫ t in a..b, g t) : ℂ) at he
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hi]
    exact hi

theorem compact_bump_jets {a b : ℝ} {ψ : ℝ → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ j ≤ r, ∀ t ∈ Icc a b, ‖iteratedFDeriv ℝ j ψ t‖ ≤ C := by
  have hsingle (j : ℕ) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ‖iteratedFDeriv ℝ j ψ t‖ ≤ C := by
    have hd : ContDiff ℝ ∞ (iteratedFDeriv ℝ j ψ) :=
      hψ.iteratedFDeriv_right (by exact_mod_cast (le_top : (⊤ : ℕ∞) + (j : ℕ∞) ≤ ⊤))
    have hh := (isCompact_Icc (a := a) (b := b)).bddAbove_image
      (hd.continuous.norm.continuousOn)
    obtain ⟨C, hC⟩ := hh
    refine ⟨max C 0, le_max_right _ _, ?_⟩
    intro t ht
    exact (hC (mem_image_of_mem _ ht)).trans (le_max_left _ _)
  induction r with
  | zero =>
    obtain ⟨C, hC, hb⟩ := hsingle 0
    refine ⟨C, hC, ?_⟩
    intro j hj t ht
    have he : j = 0 := by omega
    rw [he]
    exact hb t ht
  | succ r ih =>
    obtain ⟨C, hC, hb⟩ := ih
    obtain ⟨D, hD, hd⟩ := hsingle (r+1)
    refine ⟨max C D, hC.trans (le_max_left _ _), ?_⟩
    intro j hj t ht
    by_cases h : j ≤ r
    · exact (hb j h t ht).trans (le_max_left _ _)
    · have he : j = r+1 := by omega
      rw [he]
      exact (hd t ht).trans (le_max_right _ _)

theorem norm_jet_radial_bump_le {ψ : ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (j : ℕ) (z : D) :
    ‖iteratedFDeriv ℝ j (fun x : D => ψ x.1) z‖ ≤
      ‖iteratedFDeriv ℝ j ψ z.1‖ := by
  let L := ContinuousLinearMap.fst ℝ ℝ Plane
  change ‖iteratedFDeriv ℝ j (ψ ∘ L) z‖ ≤ _
  rw [L.iteratedFDeriv_comp_right hψ z (by exact_mod_cast le_top)]
  have hn := (iteratedFDeriv ℝ j ψ (L z)).norm_compContinuousLinearMap_le
    (fun _ : Fin j => L)
  have hL : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound zero_le_one
    intro x
    change ‖x.1‖ ≤ 1 * ‖x‖
    rw [one_mul, Prod.norm_def]
    exact le_max_left _ _
  have hprod : (∏ _ : Fin j, ‖L‖) ≤ 1 := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) hL
  calc
    _ ≤ ‖iteratedFDeriv ℝ j ψ (L z)‖ * ∏ _ : Fin j, ‖L‖ := hn
    _ ≤ ‖iteratedFDeriv ℝ j ψ (L z)‖ * 1 :=
      mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = _ := by rw [mul_one]; rfl

/-- The input bound uses exactly r derivatives and grows at most as
weight(k)^r, with constants independent of k, M and direction. -/
theorem resonance_input_finiteJets {a b : ℝ} {ψ : ℝ → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) (r : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (d : Direction) (k : Frequency) (M : ℝ),
      |M| * |symbol d k| = weight k →
      FiniteJetBound r (resonanceSource d k M ψ)
        (Prod.fst ⁻¹' Icc a b) (A * weight k ^ r) := by
  obtain ⟨C, hC, hjet⟩ := compact_bump_jets (a := a) (b := b) hψ r
  let P : ℝ := max 1 (3 * ‖omega‖)
  let B := ContinuousLinearMap.mul ℝ ℂ
  have hP : 1 ≤ P := le_max_left _ _
  have hP0 : 0 ≤ P := zero_le_one.trans hP
  refine ⟨‖B‖ * (2 : ℝ)^r * C * P^r, by positivity, ?_⟩
  intro d k M hscale j hj z hz
  let g : D → ℂ := fun x => ψ x.1
  let e : D → ℂ := fun x => Complex.exp (movingPhase d k M x)
  have hg : ContDiff ℝ ∞ g := hψ.comp contDiff_fst
  have he : ContDiff ℝ ∞ e := Complex.contDiff_exp.comp (movingPhase d k M).contDiff
  have hw : 1 ≤ weight k := by unfold weight; linarith [abs_nonneg (k.1 : ℝ), abs_nonneg (k.2 : ℝ)]
  have hPw : 1 ≤ P * weight k := by
    calc
      1 ≤ P := hP
      _ = P * 1 := by ring
      _ ≤ P * weight k := mul_le_mul_of_nonneg_left hw hP0
  have hb (n : ℕ) (hn : n ≤ r) : ‖iteratedFDeriv ℝ n g z‖ ≤ C :=
    (norm_jet_radial_bump_le hψ n z).trans (hjet n hn z.1 hz)
  have hp (n : ℕ) (hn : n ≤ r) :
      ‖iteratedFDeriv ℝ n e z‖ ≤ (P * weight k)^r := by
    calc
      _ ≤ (3 * ‖omega‖ * weight k)^n := movingPhase_exp_jet_le d k M hscale n z
      _ ≤ (P * weight k)^n :=
        pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right (le_max_right 1 (3 * ‖omega‖)) (weight_pos k).le) n
      _ ≤ _ := pow_le_pow_right₀ hPw hn
  have hf : resonanceSource d k M ψ = fun x => B (g x) (e x) := by
    funext x
    rw [show B (g x) (e x) = ψ x.1 * Complex.exp (movingPhase d k M x) from rfl,
      movingPhase_apply]
    rfl
  rw [hf]
  have hprod := norm_iteratedFDeriv_bilinear_le_on B isOpen_univ
    hg.contDiffOn he.contDiffOn (mem_univ z)
    (n := j) (by exact_mod_cast le_top : (j : WithTop ℕ∞) ≤ ∞)
  have hsum : (∑ i ∈ Finset.range (j+1), (j.choose i : ℝ)) = (2 : ℝ)^j := by
    exact_mod_cast Nat.sum_range_choose j
  calc
    _ ≤ ‖B‖ * ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i g z‖ * ‖iteratedFDeriv ℝ (j-i) e z‖ := hprod
    _ ≤ ‖B‖ * ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) *
        C * (P * weight k)^r := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg B)
      apply Finset.sum_le_sum
      intro i hi
      have hin : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hb i (hin.trans hj)) (Nat.cast_nonneg _))
        (hp (j-i) ((Nat.sub_le _ _).trans hj)) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) hC)
    _ = ‖B‖ * ((2 : ℝ)^j * C * (P * weight k)^r) := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, hsum]
    _ ≤ ‖B‖ * ((2 : ℝ)^r * C * (P * weight k)^r) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg B)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hC) (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- No smaller integer total derivative budget gives the same uniform
M^{-p} gain for smooth complex sources on a nonempty compact radial strip.
The proof chooses an actual compact bump and the certified Pell modes. -/
theorem no_smaller_budget_complex (d : Direction) {a b : ℝ}
    (hab : a < b) (m p : ℕ) (hp : 0 < p) :
    ¬ ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : D → ℂ),
      ContDiff ℝ ∞ f → ParametricTorusInverse.Periodic f →
      ParametricTorusInverse.ZeroMean f → RadialAlias.RadiallySupported a b f →
      ∀ C : ℝ, 0 ≤ C → FiniteJetBound (m + 2*p - 1) f (Prod.fst ⁻¹' Icc a b) C →
      ∀ M : ℝ, M ≠ 0 →
      FiniteJetBound m (TransportPrimitive.totalIntegral M (vector d) f)
        Set.univ (K * C * |M|⁻¹ ^ p) := by
  rintro ⟨K, hK, hest⟩
  obtain ⟨ψ, hψ, hs, hmass⟩ := exists_nonzero_integral_bump hab
  obtain ⟨A, hA, hin⟩ := resonance_input_finiteJets (a := a) (b := b) hψ (m+2*p-1)
  let B : ℝ := ‖∫ t in a..b, ψ t‖ * ‖omega‖^m
  have hB : 0 < B := mul_pos hmass (pow_pos (norm_pos_iff.mpr omega_ne_zero) _)
  apply no_uniform_smaller_budget_of_growth d m p hp hA hB hK
  intro n hn
  let k := pellFrequency d n
  let M := resonanceM d n
  let f := resonanceSource d k M ψ
  have hM : 0 < M := resonanceM_pos d n hn
  have hscale : |M| * |symbol d k| = weight k := by
    rw [abs_of_pos hM]
    exact resonanceM_mul_symbol_abs d n hn
  have hinput := hin d k M hscale
  have hout := hest f (resonanceSource_smooth d k M hψ)
    (resonanceSource_periodic d k M ψ)
    (resonanceSource_zeroMean d (pellFrequency_ne_zero d n hn) M ψ)
    (resonanceSource_supported d k M hs) (A * weight k^(m+2*p-1))
    (mul_nonneg hA (pow_nonneg (weight_pos k).le _)) hinput M (ne_of_gt hM) m le_rfl (0,0) (mem_univ _)
  have hlower := resonance_output_jet_lower d k M hscale m hψ hs (0,0)
  change B * weight k^m ≤ K * A * weight k^(m+2*p-1) * M⁻¹^p
  calc
    _ = ‖∫ t in a..b, ψ t‖ * (‖omega‖ * weight k)^m := by
      dsimp [B]
      rw [mul_pow]
      ring
    _ ≤ ‖iteratedFDeriv ℝ m (TransportPrimitive.totalIntegral M (vector d) f) (0,0)‖ := hlower
    _ ≤ K * (A * weight k^(m+2*p-1)) * |M|⁻¹^p := hout
    _ = _ := by rw [abs_of_pos hM]; ring

end ProofAudit.EndpointSharpness

#print axioms ProofAudit.EndpointSharpness.exists_nonzero_integral_bump
#print axioms ProofAudit.EndpointSharpness.compact_bump_jets
#print axioms ProofAudit.EndpointSharpness.norm_jet_radial_bump_le
#print axioms ProofAudit.EndpointSharpness.resonance_input_finiteJets
#print axioms ProofAudit.EndpointSharpness.no_smaller_budget_complex
