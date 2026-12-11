import audit.FiniteJointEndpoint
import audit.EndpointFiber

/-! Finite regularity on an arbitrary slow fiber. Evaluate the ambient
derivative before restriction to the slow point. This preserves slow
directions and uses the scalar finite endpoint with no additional order. -/

noncomputable section
namespace ProofAudit.FiniteFiberEndpoint
open NavierStokes NavierStokes.TorusInverse NavierStokes.JetBounds
open NavierStokes.UniformFourierAlias
open NavierStokes.GaugeAliasDecay (fiberShell)
open ProofAudit.EndpointFiber ProofAudit.EndpointFiniteCoefficient
open ProofAudit.EndpointFiniteMixed
open Set Filter MeasureTheory
open scoped ContDiff Interval Topology BigOperators

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

theorem totalIntegral_contDiff_finite (n : ℕ) {a b M : ℝ} {v : S × Plane}
    {f : FiberPoint S → ℂ} (hf : ContDiff ℝ (n : ℕ∞) f)
    (hs : RadialAlias.RadiallySupported a b f) :
    ContDiff ℝ (n : ℕ∞) (TransportPrimitive.totalIntegral M v f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  have hg : ContDiff ℝ (n : ℕ∞)
      (fun p : FiberPoint S × ℝ => f (TransportPrimitive.shift M v p.1 p.2)) :=
    hf.comp ((TransportPrimitive.shift_contDiff M v).of_le (by simp))
  exact (parameterIntegral_contDiff_finite n hg
    (a - z.1 - 1) (b - z.1 + 1)).contDiffAt.congr_of_eventuallyEq
      (TransportPrimitive.totalIntegral_eventually_eq_interval hs z)

theorem parameterDerivative_shifted_one {f : FiberPoint S → ℂ} (hf : ContDiff ℝ 1 f)
    (M : ℝ) (v : S × Plane) (z : FiberPoint S) (u : ℝ) :
    TransportPrimitive.parameterDerivative
      (fun p : FiberPoint S × ℝ => f (TransportPrimitive.shift M v p.1 p.2)) (z, u) =
        fderiv ℝ f (TransportPrimitive.shift M v z u) := by
  have hg : ContDiff ℝ 1 (fun p : FiberPoint S × ℝ => f (TransportPrimitive.shift M v p.1 p.2)) :=
    hf.comp ((TransportPrimitive.shift_contDiff M v).of_le (by simp))
  apply (parameter_hasFDerivAt_one hg z u).unique
  simpa only [id_eq, TransportPrimitive.shift, ContinuousLinearMap.comp_id, Function.comp_def] using
    ((hf.differentiable (by simp)) (TransportPrimitive.shift M v z u)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).add_const (u, (M * u) • v))

theorem totalIntegral_hasFDerivAt_one {a b M : ℝ} {v : S × Plane}
    {f : FiberPoint S → ℂ} (hf : ContDiff ℝ 1 f) (hs : RadialAlias.RadiallySupported a b f)
    (z : FiberPoint S) :
    HasFDerivAt (TransportPrimitive.totalIntegral M v f)
      (TransportPrimitive.totalIntegral M v (fderiv ℝ f) z) z := by
  have hg : ContDiff ℝ 1 (fun p : FiberPoint S × ℝ => f (TransportPrimitive.shift M v p.1 p.2)) :=
    hf.comp ((TransportPrimitive.shift_contDiff M v).of_le (by simp))
  have h := parameterIntegral_hasFDerivAt_one hg (a - z.1 - 1) (b - z.1 + 1) z
  simp_rw [parameterDerivative_shifted_one hf] at h
  rw [← TransportPrimitive.totalIntegral_eq_interval (TransportPrimitive.radialSupport_fderiv hs) z
    (by linarith : z.1 + (a - z.1 - 1) < a)
    (by linarith : b ≤ z.1 + (b - z.1 + 1))] at h
  exact h.congr_of_eventuallyEq (TransportPrimitive.totalIntegral_eventually_eq_interval hs z)

theorem fixedDeriv_totalIntegral_one {a b M : ℝ} {v : S × Plane}
    {f : FiberPoint S → ℂ} (hf : ContDiff ℝ 1 f) (hs : RadialAlias.RadiallySupported a b f)
    (w z : FiberPoint S) :
    TransportPrimitive.fixedDeriv w (TransportPrimitive.totalIntegral M v f) z =
      TransportPrimitive.totalIntegral M v (TransportPrimitive.fixedDeriv w f) z := by
  rw [TransportPrimitive.fixedDeriv, (totalIntegral_hasFDerivAt_one hf hs z).fderiv]
  exact ContinuousLinearMap.integral_apply
    (TransportPrimitive.shifted_integrable (M := M) (v := v)
      (hf.fderiv_right (m := 0) (by simp)).continuous
      (TransportPrimitive.radialSupport_fderiv hs) z) w

theorem fiberJetEval_succ_finite {f : FiberPoint S → ℂ} (j : ℕ)
    (hf : ContDiff ℝ ((j + 1 : ℕ) : ℕ∞) f) (w : Fin (j+1) → FiberPoint S) :
    fiberJetEval (j+1) w f = TransportPrimitive.fixedDeriv (w 0) (fiberJetEval j (Fin.tail w) f) := by
  funext z
  have hd : ContDiff ℝ 1 (iteratedFDeriv ℝ j f) :=
    hf.iteratedFDeriv_right (by exact_mod_cast (show 1 + j ≤ j + 1 by omega))
  exact ((hd.differentiable (by simp)) z).iteratedFDeriv_succ_apply_left'

theorem fiberJetEval_contDiff_finite {f : FiberPoint S → ℂ} (j : ℕ) :
    ∀ (r : ℕ) (w : Fin j → FiberPoint S), ContDiff ℝ ((r + j : ℕ) : ℕ∞) f →
      ContDiff ℝ (r : ℕ∞) (fiberJetEval j w f) := by
  induction j with
  | zero =>
    intro r w hf
    rw [fiberJetEval_zero]
    simpa using hf
  | succ j ih =>
    intro r w hf
    have hj : ContDiff ℝ ((j + 1 : ℕ) : ℕ∞) f :=
      hf.of_le (by exact_mod_cast (show j + 1 ≤ r + (j + 1) by omega))
    have ht : ContDiff ℝ (((r + 1) + j : ℕ) : ℕ∞) f := by
      rw [show (r + 1) + j = r + (j + 1) by omega]
      exact hf
    have hprev := ih (r+1) (Fin.tail w) ht
    rw [fiberJetEval_succ_finite j hj]
    exact (hprev.fderiv_right (by simp)).clm_apply contDiff_const

theorem fiberJetEval_supported_finite {a b : ℝ} {f : FiberPoint S → ℂ}
    (hs : RadialAlias.RadiallySupported a b f) (j : ℕ) :
    ∀ (w : Fin j → FiberPoint S), ContDiff ℝ (j : ℕ∞) f →
      RadialAlias.RadiallySupported a b (fiberJetEval j w f) := by
  induction j with
  | zero =>
    intro w _
    rw [fiberJetEval_zero]
    exact hs
  | succ j ih =>
    intro w hf
    rw [fiberJetEval_succ_finite j hf]
    exact TransportPrimitive.fixedDeriv_supported
      (ih (Fin.tail w) (hf.of_le (by exact_mod_cast Nat.le_succ j))) _

theorem fiberJetEval_finiteJets_finite {f : FiberPoint S → ℂ} {A : Set (FiberPoint S)} {C : ℝ} (j : ℕ) :
    ∀ (r : ℕ) (w : Fin j → FiberPoint S), ContDiff ℝ ((r+j : ℕ) : ℕ∞) f →
      FiniteJetBound (r+j) f A C →
        FiniteJetBound r (fiberJetEval j w f) A (C * ∏ i, ‖w i‖) := by
  induction j with
  | zero =>
    intro r w _ h
    rw [fiberJetEval_zero]
    simpa using h
  | succ j ih =>
    intro r w hf h
    have hj : ContDiff ℝ ((j + 1 : ℕ) : ℕ∞) f :=
      hf.of_le (by exact_mod_cast (show j + 1 ≤ r + (j + 1) by omega))
    have ht : ContDiff ℝ (((r + 1) + j : ℕ) : ℕ∞) f := by
      rw [show (r + 1) + j = r + (j + 1) by omega]
      exact hf
    have hprev := ih (r+1) (Fin.tail w) ht (h.of_le (by omega))
    have hreg := fiberJetEval_contDiff_finite j (r+1) (Fin.tail w) ht
    rw [fiberJetEval_succ_finite j hj]
    intro i hi z hz
    have hnext : ContDiff ℝ (((i+1 : ℕ) : ℕ∞)) (fiberJetEval j (Fin.tail w) f) :=
      hreg.of_le (by exact_mod_cast (show i+1 ≤ r+1 by omega))
    have hn := norm_jet_partial_finite (w 0) i
      (by simpa using hnext) z
    calc
      _ ≤ ‖w 0‖ * ‖iteratedFDeriv ℝ (i+1) (fiberJetEval j (Fin.tail w) f) z‖ := hn
      _ ≤ ‖w 0‖ * (C * ∏ l, ‖Fin.tail w l‖) :=
        mul_le_mul_of_nonneg_left (hprev (i+1) (by omega) z hz) (norm_nonneg _)
      _ = _ := by rw [Fin.prod_univ_succ]; simp only [Fin.tail]; ring

theorem fiberJetEval_totalIntegral_finite (d : Direction) (M : ℝ)
    {a b : ℝ} {f : FiberPoint S → ℂ} (hs : RadialAlias.RadiallySupported a b f) (j : ℕ) :
    ∀ (w : Fin j → FiberPoint S), ContDiff ℝ (j : ℕ∞) f →
      fiberJetEval j w (TransportPrimitive.totalIntegral M ((0 : S), vector d) f) =
        TransportPrimitive.totalIntegral M ((0 : S), vector d) (fiberJetEval j w f) := by
  induction j with
  | zero =>
    intro w _
    rw [fiberJetEval_zero, fiberJetEval_zero]
  | succ j ih =>
    intro w hf
    have hj : ContDiff ℝ (j : ℕ∞) f :=
      hf.of_le (by exact_mod_cast Nat.le_succ j)
    have hreg : ContDiff ℝ ((1+j : ℕ) : ℕ∞) f := by
      rw [Nat.add_comm 1 j]
      exact hf
    have ht : ContDiff ℝ 1 (fiberJetEval j (Fin.tail w) f) :=
      fiberJetEval_contDiff_finite j 1 (Fin.tail w) hreg
    rw [fiberJetEval_succ_finite j (totalIntegral_contDiff_finite (j+1) hf hs),
      ih (Fin.tail w) hj, fiberJetEval_succ_finite j hf]
    funext z
    exact fixedDeriv_totalIntegral_one ht (fiberJetEval_supported_finite hs j (Fin.tail w) hj) _ z

theorem fiberFixedDeriv_zeroMean_one {f : FiberPoint S → ℂ} (hf : ContDiff ℝ 1 f)
    (hp : SourcePeriodic f) (hm : ∀ q, sourceMean f q = 0) (w : FiberPoint S) :
    ∀ q, sourceMean (TransportPrimitive.fixedDeriv w f) q = 0 := by
  rintro ⟨U,s⟩
  let g : ℝ × Plane → ℂ := fun z => f ((U,(s,z.2)) + z.1 • w)
  have hg : ContDiff ℝ 1 g :=
    hf.comp ((contDiff_const.prodMk (contDiff_const.prodMk contDiff_snd)).add
      (contDiff_fst.smul contDiff_const))
  have hgm : ∀ t : ℝ, ParametricTorusInverse.coefficient g t 0 = 0 := by
    intro t
    change SmoothFourierData.coefficient (fun Y => f ((U,(s,Y)) + t • w)) 0 = 0
    rw [SmoothFourierData.coefficient_zero_eq_integral]
    change FourierAlias.torusMean
      (fun Y => f (U + t*w.1, (s + t • w.2.1, Y + t • w.2.2))) = 0
    rw [FourierAlias.torusMean_translate (hp (U+t*w.1) (s+t • w.2.1)) (t • w.2.2)]
    exact hm (U+t*w.1, s+t • w.2.1)
  have hpartial : ParametricTorusInverse.slice (ParametricTorusInverse.parameterPartial g) 0 =
      fun Y => TransportPrimitive.fixedDeriv w f (U,(s,Y)) := by
    funext Y
    have h1 := parameter_slice_hasDerivAt_one hg 0 Y
    have h2 : HasDerivAt (fun t : ℝ => g (t,Y)) (fderiv ℝ f (U,(s,Y)) w) 0 := by
      have h := ((hf.differentiable (by simp)) (U,(s,Y))).hasFDerivAt
      have hpath : HasDerivAt (fun t : ℝ => (U,(s,Y)) + t • w) w 0 := by
        simpa only [id_eq, one_smul] using
          (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (U,(s,Y)))
      have hpoint : HasFDerivAt f (fderiv ℝ f (U,(s,Y))) ((U,(s,Y)) + (0 : ℝ) • w) := by
        simpa only [zero_smul, add_zero] using h
      change HasDerivAt (fun t : ℝ => f ((U,(s,Y)) + t • w)) (fderiv ℝ f (U,(s,Y)) w) 0
      exact hpoint.comp_hasDerivAt (0 : ℝ) hpath
    exact h1.unique h2
  have hd := (coefficient_hasDerivAt_one hg 0 0).deriv
  have he : (fun t => ParametricTorusInverse.coefficient g t 0) = fun _ => (0 : ℂ) := funext hgm
  rw [he, deriv_const] at hd
  change 0 = SmoothFourierData.coefficient
    (ParametricTorusInverse.slice (ParametricTorusInverse.parameterPartial g) 0) 0 at hd
  rw [hpartial, SmoothFourierData.coefficient_zero_eq_integral] at hd
  exact hd.symm

theorem fiberJetEval_periodic_zeroMean_finite {f : FiberPoint S → ℂ}
    (hp : SourcePeriodic f) (hm : (∀ q, sourceMean f q = 0)) (j : ℕ) :
    ∀ (w : Fin j → FiberPoint S), ContDiff ℝ (j : ℕ∞) f →
      SourcePeriodic (fiberJetEval j w f) ∧
        (∀ q, sourceMean (fiberJetEval j w f) q = 0) := by
  induction j with
  | zero =>
    intro w _
    rw [fiberJetEval_zero]
    exact ⟨hp, hm⟩
  | succ j ih =>
    intro w hf
    obtain ⟨hp', hm'⟩ := ih (Fin.tail w) (hf.of_le (by exact_mod_cast Nat.le_succ j))
    have hreg : ContDiff ℝ ((1 + j : ℕ) : ℕ∞) f := by
      rw [Nat.add_comm 1 j]
      exact hf
    have ht : ContDiff ℝ 1 (fiberJetEval j (Fin.tail w) f) :=
      fiberJetEval_contDiff_finite j 1 (Fin.tail w) hreg
    rw [fiberJetEval_succ_finite j hf]
    exact ⟨fiberFixedDeriv_periodic hp' _,
      fiberFixedDeriv_zeroMean_one ht hp' hm' _⟩

theorem norm_radialSlice_jet_le_finite {f : FiberPoint S → ℂ} (j : ℕ) (hf : ContDiff ℝ (j : ℕ∞) f)
    (s : S) (z : ℝ × Plane) :
    ‖iteratedFDeriv ℝ j (radialSlice f s) z‖ ≤
      ‖iteratedFDeriv ℝ j f (z.1,(s,z.2))‖ := by
  let L : (ℝ × Plane) →L[ℝ] FiberPoint S :=
    (ContinuousLinearMap.fst ℝ ℝ Plane).prod
      ((0 : (ℝ × Plane) →L[ℝ] S).prod (ContinuousLinearMap.snd ℝ ℝ Plane))
  have hL (x : ℝ × Plane) : L x = (x.1, (0,x.2)) := rfl
  have hLn : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound zero_le_one
    intro x
    rw [hL]
    simp [Prod.norm_def]
  let g : FiberPoint S → ℂ := fun x => f (x + (0,(s,0)))
  have hg : ContDiff ℝ (j : ℕ∞) g := hf.comp (contDiff_id.add contDiff_const)
  have he : radialSlice f s = g ∘ L := by
    funext x
    change f (x.1,(s,x.2)) = f (L x + (0,(s,0)))
    rw [hL]
    simp
  rw [he, L.iteratedFDeriv_comp_right hg z (by simp)]
  have hn := (iteratedFDeriv ℝ j g (L z)).norm_compContinuousLinearMap_le
    (fun _ : Fin j => L)
  have hprod : (∏ _ : Fin j, ‖L‖) ≤ 1 := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) hLn
  calc
    _ ≤ ‖iteratedFDeriv ℝ j g (L z)‖ * ∏ _ : Fin j, ‖L‖ := hn
    _ ≤ ‖iteratedFDeriv ℝ j g (L z)‖ * 1 :=
      mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = _ := by
      rw [mul_one]
      change ‖iteratedFDeriv ℝ j (fun x => f (x + (0,(s,0)))) (L z)‖ = _
      rw [iteratedFDeriv_comp_add_right, hL]
      simp

theorem totalIntegral_endpoint_fiber_finite (d : Direction) {a b : ℝ}
    (hab : a ≤ b) (m p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : FiberPoint S → ℂ), ContDiff ℝ ((m + 2*p : ℕ) : ℕ∞) f →
      SourcePeriodic f → (∀ q, sourceMean f q = 0) →
      RadialAlias.RadiallySupported a b f →
      ∀ C : ℝ, 0 ≤ C → ∀ s : S,
      FiniteJetBound (m + 2*p) f (fiberShell a b s) C →
      ∀ M : ℝ, M ≠ 0 → ∀ j ≤ m, ∀ z : FiberPoint S, z.2.1 = s →
      ‖iteratedFDeriv ℝ j (TransportPrimitive.totalIntegral M ((0 : S), vector d) f) z‖ ≤
        K * C * |M|⁻¹ ^ p := by
  obtain ⟨K,hK,hb⟩ := ProofAudit.FiniteReconstructionBridge.totalIntegral_endpoint_zero_finite d hab p
  refine ⟨K,hK,?_⟩
  intro f hf hper hm hs C hC s h M hM j hj z hz
  apply ContinuousMultilinearMap.opNorm_le_bound (show 0 ≤ K*C*|M|⁻¹^p by positivity)
  intro w
  let g := fiberJetEval j w f
  have hjreg : ContDiff ℝ (j : ℕ∞) f :=
    hf.of_le (by exact_mod_cast (show j ≤ m + 2*p by omega))
  have hfull : ContDiff ℝ ((2*p+j : ℕ) : ℕ∞) f :=
    hf.of_le (by exact_mod_cast (show 2*p+j ≤ m + 2*p by omega))
  have hg : ContDiff ℝ ((2*p : ℕ) : ℕ∞) g :=
    fiberJetEval_contDiff_finite j (2*p) w hfull
  obtain ⟨hgp,hgm⟩ := fiberJetEval_periodic_zeroMean_finite hper hm j w hjreg
  have hgs : RadialAlias.RadiallySupported a b g := fiberJetEval_supported_finite hs j w hjreg
  have hjet : FiniteJetBound (2*p) g (fiberShell a b s) (C * ∏ i, ‖w i‖) :=
    fiberJetEval_finiteJets_finite j (2*p) w hfull
      (h.of_le (show 2*p+j ≤ m+2*p by omega))
  have hslice : FiniteJetBound (2*p) (radialSlice g s) (Prod.fst ⁻¹' Icc a b)
      (C * ∏ i, ‖w i‖) := by
    intro i hi x hx
    have hgi : ContDiff ℝ (i : ℕ∞) g :=
      hg.of_le (by exact_mod_cast hi)
    exact (norm_radialSlice_jet_le_finite i hgi s x).trans
      (hjet i hi (x.1,(s,x.2)) ⟨hx,rfl⟩)
  have hmean : ParametricTorusInverse.ZeroMean (radialSlice g s) := by
    intro U
    rw [ParametricTorusInverse.mean_eq_integral]
    exact hgm (U,s)
  have hsliceReg : ContDiff ℝ ((2*p : ℕ) : ℕ∞) (radialSlice g s) :=
    hg.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  have he := hb (radialSlice g s) hsliceReg (fun U => hgp U s)
    hmean (radialSlice_supported hgs s) (C * ∏ i, ‖w i‖) (by positivity)
    hslice M hM (z.1,z.2.2)
  change ‖fiberJetEval j w (TransportPrimitive.totalIntegral M ((0 : S), vector d) f) z‖ ≤ _
  rw [fiberJetEval_totalIntegral_finite d M hs j w hjreg]
  rcases z with ⟨U,q,Y⟩
  change q = s at hz
  subst q
  rw [totalIntegral_radialSlice]
  exact he.trans_eq (by ring)

end ProofAudit.FiniteFiberEndpoint

#print axioms ProofAudit.FiniteFiberEndpoint.totalIntegral_contDiff_finite
#print axioms ProofAudit.FiniteFiberEndpoint.parameterDerivative_shifted_one
#print axioms ProofAudit.FiniteFiberEndpoint.totalIntegral_hasFDerivAt_one
#print axioms ProofAudit.FiniteFiberEndpoint.fixedDeriv_totalIntegral_one
#print axioms ProofAudit.FiniteFiberEndpoint.fiberJetEval_succ_finite
#print axioms ProofAudit.FiniteFiberEndpoint.fiberJetEval_contDiff_finite
#print axioms ProofAudit.FiniteFiberEndpoint.fiberJetEval_supported_finite
#print axioms ProofAudit.FiniteFiberEndpoint.fiberJetEval_finiteJets_finite
#print axioms ProofAudit.FiniteFiberEndpoint.fiberJetEval_totalIntegral_finite
#print axioms ProofAudit.FiniteFiberEndpoint.fiberFixedDeriv_zeroMean_one
#print axioms ProofAudit.FiniteFiberEndpoint.fiberJetEval_periodic_zeroMean_finite
#print axioms ProofAudit.FiniteFiberEndpoint.norm_radialSlice_jet_le_finite
#print axioms ProofAudit.FiniteFiberEndpoint.totalIntegral_endpoint_fiber_finite
