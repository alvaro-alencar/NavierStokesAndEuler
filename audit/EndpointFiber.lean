import audit.EndpointJet
import NavierStokes.GaugeAliasDecay

/-! Transfer the certified joint endpoint to actual slow fibers.
Derivatives are evaluated in all ambient directions before restriction,
so slow-variable components are retained even at a single slow point. -/
noncomputable section
namespace ProofAudit.EndpointFiber

open NavierStokes NavierStokes.TorusInverse NavierStokes.JetBounds
open NavierStokes.UniformFourierAlias
open NavierStokes.GaugeAliasDecay (fiberShell)
open Set MeasureTheory
open scoped ContDiff Interval BigOperators

abbrev FiberPoint (S : Type) := ℝ × (S × Plane)
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

noncomputable def fiberJetEval (j : ℕ) (w : Fin j → FiberPoint S)
    (f : FiberPoint S → ℂ) (z : FiberPoint S) : ℂ :=
  iteratedFDeriv ℝ j f z w

theorem fiberJetEval_zero (w : Fin 0 → (FiberPoint S)) (f : (FiberPoint S) → ℂ) : fiberJetEval 0 w f = f := by
  funext z
  simp [fiberJetEval]

theorem fiberJetEval_succ {f : (FiberPoint S) → ℂ} (hf : ContDiff ℝ ∞ f)
    (j : ℕ) (w : Fin (j+1) → (FiberPoint S)) :
    fiberJetEval (j+1) w f = TransportPrimitive.fixedDeriv (w 0) (fiberJetEval j (Fin.tail w) f) := by
  funext z
  have hd : ContDiff ℝ ∞ (iteratedFDeriv ℝ j f) :=
    TransportPrimitive.iteratedFDeriv_contDiff hf j
  exact ((hd.differentiable (by simp)) z).iteratedFDeriv_succ_apply_left'

theorem fiberJetEval_smooth {f : (FiberPoint S) → ℂ} (hf : ContDiff ℝ ∞ f)
    (j : ℕ) (w : Fin j → (FiberPoint S)) : ContDiff ℝ ∞ (fiberJetEval j w f) := by
  induction j with
  | zero => rw [fiberJetEval_zero]; exact hf
  | succ j ih =>
    rw [fiberJetEval_succ hf]
    exact TransportPrimitive.fixedDeriv_contDiff (ih (Fin.tail w)) _

theorem fiberJetEval_supported {a b : ℝ} {f : (FiberPoint S) → ℂ}
    (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f)
    (j : ℕ) (w : Fin j → (FiberPoint S)) :
    RadialAlias.RadiallySupported a b (fiberJetEval j w f) := by
  induction j with
  | zero => rw [fiberJetEval_zero]; exact hs
  | succ j ih =>
    rw [fiberJetEval_succ hf]
    exact TransportPrimitive.fixedDeriv_supported (ih (Fin.tail w)) _

theorem fiberFixedDeriv_periodic {f : FiberPoint S → ℂ} (hp : SourcePeriodic f)
    (w : FiberPoint S) : SourcePeriodic (TransportPrimitive.fixedDeriv w f) := by
  intro U s Y k
  let a : FiberPoint S := (0, (0, ((k.1 : ℝ), (k.2 : ℝ))))
  have he : (fun z : FiberPoint S => f (z + a)) = f := by
    funext z
    simpa only [a, Prod.mk_add_mk, add_zero] using hp z.1 z.2.1 z.2.2 k
  have h := congrArg (fun g : FiberPoint S → ℂ => fderiv ℝ g (U,(s,Y))) he
  rw [fderiv_comp_add_right] at h
  simpa only [TransportPrimitive.fixedDeriv, a, Prod.mk_add_mk, add_zero] using
    congrArg (fun L : FiberPoint S →L[ℝ] ℂ => L w) h

theorem fiberJetEval_periodic {f : FiberPoint S → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : SourcePeriodic f) (j : ℕ) (w : Fin j → FiberPoint S) :
    SourcePeriodic (fiberJetEval j w f) := by
  induction j with
  | zero => rw [fiberJetEval_zero]; exact hp
  | succ j ih =>
    rw [fiberJetEval_succ hf]
    exact fiberFixedDeriv_periodic (ih (Fin.tail w)) _

theorem fiberFixedDeriv_zeroMean {f : FiberPoint S → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : SourcePeriodic f) (hm : ∀ q, sourceMean f q = 0) (w : FiberPoint S) :
    ∀ q, sourceMean (TransportPrimitive.fixedDeriv w f) q = 0 := by
  rintro ⟨U,s⟩
  let g : ℝ × Plane → ℂ := fun z => f ((U,(s,z.2)) + z.1 • w)
  have hg : ContDiff ℝ ∞ g :=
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
    have h1 := ParametricTorusInverse.parameter_slice_hasDerivAt hg 0 Y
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
  have hd := (ParametricTorusInverse.coefficient_hasDerivAt hg 0 0).deriv
  have he : (fun t => ParametricTorusInverse.coefficient g t 0) = fun _ => (0 : ℂ) := funext hgm
  rw [he, deriv_const] at hd
  change 0 = SmoothFourierData.coefficient
    (ParametricTorusInverse.slice (ParametricTorusInverse.parameterPartial g) 0) 0 at hd
  rw [hpartial, SmoothFourierData.coefficient_zero_eq_integral] at hd
  exact hd.symm

theorem fiberJetEval_zeroMean {f : FiberPoint S → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : SourcePeriodic f) (hm : ∀ q, sourceMean f q = 0)
    (j : ℕ) (w : Fin j → FiberPoint S) :
    ∀ q, sourceMean (fiberJetEval j w f) q = 0 := by
  induction j with
  | zero => rw [fiberJetEval_zero]; exact hm
  | succ j ih =>
    rw [fiberJetEval_succ hf]
    exact fiberFixedDeriv_zeroMean (fiberJetEval_smooth hf j (Fin.tail w))
      (fiberJetEval_periodic hf hp j (Fin.tail w)) (ih (Fin.tail w)) _

theorem fiberJetEval_finiteJets {f : (FiberPoint S) → ℂ} (hf : ContDiff ℝ ∞ f)
    (j r : ℕ) (w : Fin j → (FiberPoint S)) {A : Set (FiberPoint S)} {C : ℝ}
    (h : FiniteJetBound (r+j) f A C) :
    FiniteJetBound r (fiberJetEval j w f) A (C * ∏ i, ‖w i‖) := by
  induction j generalizing r with
  | zero =>
    rw [fiberJetEval_zero]
    simpa using h
  | succ j ih =>
    have hprev := ih (r+1) (Fin.tail w) (h.of_le (by omega))
    rw [fiberJetEval_succ hf]
    intro i hi z hz
    have hn := SmoothFamilyTorusInverse.norm_jet_partial
      (fiberJetEval_smooth hf j (Fin.tail w)) (w 0) i z
    calc
      _ ≤ ‖w 0‖ * ‖iteratedFDeriv ℝ (i+1) (fiberJetEval j (Fin.tail w) f) z‖ := hn
      _ ≤ ‖w 0‖ * (C * ∏ l, ‖Fin.tail w l‖) :=
        mul_le_mul_of_nonneg_left (hprev (i+1) (by omega) z hz) (norm_nonneg _)
      _ = _ := by rw [Fin.prod_univ_succ]; simp only [Fin.tail]; ring

theorem fiberJetEval_totalIntegral (d : Direction) (M : ℝ)
    {a b : ℝ} {f : (FiberPoint S) → ℂ} (hf : ContDiff ℝ ∞ f)
    (hs : RadialAlias.RadiallySupported a b f) (j : ℕ) (w : Fin j → (FiberPoint S)) :
    fiberJetEval j w (TransportPrimitive.totalIntegral M ((0 : S), vector d) f) =
      TransportPrimitive.totalIntegral M ((0 : S), vector d) (fiberJetEval j w f) := by
  induction j with
  | zero => rw [fiberJetEval_zero, fiberJetEval_zero]
  | succ j ih =>
    rw [fiberJetEval_succ (TransportPrimitive.totalIntegral_contDiff hf hs), ih (Fin.tail w),
      fiberJetEval_succ hf]
    funext z
    exact TransportPrimitive.fixedDeriv_totalIntegral
      (fiberJetEval_smooth hf j (Fin.tail w)) (fiberJetEval_supported hf hs j (Fin.tail w)) _ z

/-- Restriction to a slow fiber is an affine isometric embedding; taking
derivatives of the restricted scalar does not amplify the ambient jets. -/
theorem norm_radialSlice_jet_le {f : FiberPoint S → ℂ} (hf : ContDiff ℝ ∞ f)
    (s : S) (j : ℕ) (z : ℝ × Plane) :
    ‖iteratedFDeriv ℝ j (radialSlice f s) z‖ ≤
      ‖iteratedFDeriv ℝ j f (z.1,(s,z.2))‖ := by
  let L : (ℝ × Plane) →L[ℝ] FiberPoint S :=
    (ContinuousLinearMap.fst ℝ ℝ Plane).prod
      ((0 : (ℝ × Plane) →L[ℝ] S).prod (ContinuousLinearMap.snd ℝ ℝ Plane))
  have hL (x : ℝ × Plane) : L x = (x.1, (0,x.2)) := rfl
  have hLn : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound zero_le_one
    intro x
    rw [hL]
    simp [Prod.norm_def, max_eq_right (norm_nonneg x.2)]
  let g : FiberPoint S → ℂ := fun x => f (x + (0,(s,0)))
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_id.add contDiff_const)
  have he : radialSlice f s = g ∘ L := by
    funext x
    change f (x.1,(s,x.2)) = f (L x + (0,(s,0)))
    rw [hL]
    simp
  rw [he, L.iteratedFDeriv_comp_right hg z (by exact_mod_cast le_top)]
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

/-- All ambient jets, including slow directions, are bounded using only
the input jets on the same fixed slow fiber. -/
theorem totalIntegral_endpoint_fiber (d : Direction) {a b : ℝ}
    (hab : a ≤ b) (m p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : FiberPoint S → ℂ), ContDiff ℝ ∞ f →
      SourcePeriodic f → (∀ q, sourceMean f q = 0) →
      RadialAlias.RadiallySupported a b f →
      ∀ C : ℝ, 0 ≤ C → ∀ s : S,
      FiniteJetBound (m + 2*p) f (fiberShell a b s) C →
      ∀ M : ℝ, M ≠ 0 → ∀ j ≤ m, ∀ z : FiberPoint S, z.2.1 = s →
      ‖iteratedFDeriv ℝ j (TransportPrimitive.totalIntegral M ((0 : S), vector d) f) z‖ ≤
        K * C * |M|⁻¹ ^ p := by
  obtain ⟨K,hK,hb⟩ := ProofAudit.EndpointJet.totalIntegral_endpoint_zero d hab p
  refine ⟨K,hK,?_⟩
  intro f hf hper hm hs C hC s h M hM j hj z hz
  apply ContinuousMultilinearMap.opNorm_le_bound (show 0 ≤ K*C*|M|⁻¹^p by positivity)
  intro w
  let g := fiberJetEval j w f
  have hg : ContDiff ℝ ∞ g := fiberJetEval_smooth hf j w
  have hgp : SourcePeriodic g := fiberJetEval_periodic hf hper j w
  have hgm : ∀ q, sourceMean g q = 0 := fiberJetEval_zeroMean hf hper hm j w
  have hgs : RadialAlias.RadiallySupported a b g := fiberJetEval_supported hf hs j w
  have hjet := fiberJetEval_finiteJets hf j (2*p) w (h.of_le (by omega))
  have hslice : FiniteJetBound (2*p) (radialSlice g s) (Prod.fst ⁻¹' Icc a b)
      (C * ∏ i, ‖w i‖) := by
    intro i hi x hx
    exact (norm_radialSlice_jet_le hg s i x).trans
      (hjet i hi (x.1,(s,x.2)) ⟨hx,rfl⟩)
  have hmean : ParametricTorusInverse.ZeroMean (radialSlice g s) := by
    intro U
    rw [ParametricTorusInverse.mean_eq_integral]
    exact hgm (U,s)
  have he := hb (radialSlice g s) (radialSlice_smooth hg s) (fun U => hgp U s)
    hmean (radialSlice_supported hgs s) (C * ∏ i, ‖w i‖) (by positivity)
    hslice M hM (z.1,z.2.2)
  change ‖fiberJetEval j w (TransportPrimitive.totalIntegral M ((0 : S), vector d) f) z‖ ≤ _
  rw [fiberJetEval_totalIntegral d M hf hs j w]
  rcases z with ⟨U,q,Y⟩
  change q = s at hz
  subst q
  rw [totalIntegral_radialSlice]
  exact he.trans_eq (by ring)

theorem real_totalIntegral_endpoint_fiber (d : Direction) {a b : ℝ}
    (hab : a ≤ b) (m p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : FiberPoint S → ℝ), ContDiff ℝ ∞ f →
      SourcePeriodic f → (∀ q, sourceMean f q = 0) →
      RadialAlias.RadiallySupported a b f →
      ∀ C : ℝ, 0 ≤ C → ∀ s : S,
      FiniteJetBound (m + 2*p) f (fiberShell a b s) C →
      ∀ M : ℝ, M ≠ 0 → ∀ j ≤ m, ∀ z : FiberPoint S, z.2.1 = s →
      ‖iteratedFDeriv ℝ j (TransportPrimitive.totalIntegral M ((0 : S), vector d) f) z‖ ≤
        K * C * |M|⁻¹ ^ p := by
  obtain ⟨K,hK,hb⟩ := totalIntegral_endpoint_fiber (S := S) d hab m p
  refine ⟨K,hK,?_⟩
  intro f hf hp hm hs C hC s h M hM j hj z hz
  rw [← norm_iteratedFDeriv_totalIntegral_complexify hf hs]
  apply hb (complexify f) (complexify_smooth hf)
    (fun U s Y k => congrArg Complex.ofReal (hp U s Y k))
    (fun q => by rw [sourceMean_complexify,hm q,Complex.ofReal_zero])
    (complexify_supported hs) C hC s _ M hM j hj z hz
  intro i hi x hx
  rw [norm_iteratedFDeriv_complexify hf]
  exact h i hi x hx

end ProofAudit.EndpointFiber

#print axioms ProofAudit.EndpointFiber.fiberJetEval_zero
#print axioms ProofAudit.EndpointFiber.fiberJetEval_succ
#print axioms ProofAudit.EndpointFiber.fiberJetEval_smooth
#print axioms ProofAudit.EndpointFiber.fiberJetEval_supported
#print axioms ProofAudit.EndpointFiber.fiberFixedDeriv_periodic
#print axioms ProofAudit.EndpointFiber.fiberJetEval_periodic
#print axioms ProofAudit.EndpointFiber.fiberFixedDeriv_zeroMean
#print axioms ProofAudit.EndpointFiber.fiberJetEval_zeroMean
#print axioms ProofAudit.EndpointFiber.fiberJetEval_finiteJets
#print axioms ProofAudit.EndpointFiber.fiberJetEval_totalIntegral
#print axioms ProofAudit.EndpointFiber.norm_radialSlice_jet_le
#print axioms ProofAudit.EndpointFiber.totalIntegral_endpoint_fiber
#print axioms ProofAudit.EndpointFiber.real_totalIntegral_endpoint_fiber
