import NavierStokes.Endpoint.Fiber

/-! The complex admissible source and retained cutoff alias at the
oscillatory endpoint. The old inverse-power route is preserved.
The source remains smooth: only the quantitative derivative budget
is reduced, not the qualitative source class. -/

noncomputable section
namespace NavierStokes.Endpoint.Alias

open NavierStokes NavierStokes.TorusInverse NavierStokes.JetBounds
open NavierStokes.UniformFourierAlias
open Set
open scoped ContDiff BigOperators

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- The original admissible source class, now with the endpoint jet budget. -/
theorem totalIntegral_admissible_endpoint (d : Direction) {a b : ℝ}
    (hab : a ≤ b) (m p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : ℝ × (S × Plane) → ℂ), Admissible a b f →
      ∀ C : ℝ, 0 ≤ C → FiniteJetBound (m + 2*p) f (Prod.fst ⁻¹' Icc a b) C →
      ∀ M : ℝ, M ≠ 0 → ∀ j ≤ m, ∀ z : ℝ × (S × Plane),
        ‖iteratedFDeriv ℝ j (TransportPrimitive.totalIntegral M ((0 : S), vector d) f) z‖ ≤
          K * C * (|M|⁻¹) ^ p := by
  obtain ⟨K, hK, hb⟩ := NavierStokes.Endpoint.Fiber.totalIntegral_endpoint_fiber (S := S) d hab m p
  refine ⟨K, hK, ?_⟩
  intro f hf C hC h M hM j hj z
  have hp : SourcePeriodic f := fun U s => hf.2.1 (U,s)
  have hm : ∀ q, sourceMean f q = 0 := by
    intro q
    rw [← mean_toProduct]
    exact hf.2.2.1 q
  exact hb f hf.1 hp hm hf.2.2.2 C hC z.2.1
    (fun i hi x hx => h i hi x hx.1) M hM j hj z rfl

/-- The actual retained cutoff alias has the same endpoint jet budget,
by the existing radial multiplier estimate on the support interval. -/
theorem exactAlias_admissible_endpoint (d : Direction) {a b : ℝ} {χ : ℝ → ℝ}
    (hab : a ≤ b) (hχ : ContDiff ℝ ∞ χ)
    (hleft : ∀ u ≤ a, χ u = 0) (hright : ∀ u, b ≤ u → χ u = 1) (m p : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : ℝ × (S × Plane) → ℂ), Admissible a b f →
      ∀ C : ℝ, 0 ≤ C → FiniteJetBound (m + 2*p) f (Prod.fst ⁻¹' Icc a b) C →
      ∀ M : ℝ, M ≠ 0 → ∀ j ≤ m, ∀ z : ℝ × (S × Plane),
        ‖iteratedFDeriv ℝ j (exactAlias χ M ((0 : S), vector d) f) z‖ ≤
          K * C * (|M|⁻¹) ^ p := by
  obtain ⟨B, hB, hcut⟩ := RadialPullback.radial_multiplier_finiteJets_uniform
    (E := S × Plane) (V := ℂ) a b (contDiff_infty_iff_deriv.mp hχ).2 m
  obtain ⟨K, hK, hb⟩ := totalIntegral_admissible_endpoint (S := S) d hab m p
  refine ⟨B * K, mul_nonneg hB hK, ?_⟩
  intro f hf C hC h M hM j hj z
  by_cases hz : z.1 ∈ Icc a b
  · have hh := hcut (TransportPrimitive.totalIntegral M ((0 : S), vector d) f)
      (TransportPrimitive.totalIntegral_contDiff hf.1 hf.2.2.2) z hz
      (K * C * (|M|⁻¹)^p) (by positivity)
      (fun i hi => hb f hf C hC h M hM i hi z) j hj
    convert! hh using 1
    ring
  · have hsj := TransportPrimitive.iteratedFDeriv_supported
      (exactAlias_supported (M := M) (v := ((0 : S), vector d)) (f := f) hleft hright) j
    have heq : iteratedFDeriv ℝ j (exactAlias χ M ((0 : S), vector d) f) z = 0 := by
      by_contra hnonzero
      exact hz (hsj hnonzero)
    rw [heq, norm_zero]
    positivity

end NavierStokes.Endpoint.Alias
