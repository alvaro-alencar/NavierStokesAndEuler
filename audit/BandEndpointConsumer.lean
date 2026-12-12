import audit.FinitePhysicalLocal

/-! Fixed-order application to the actual moving alias and the band-frequency
majorant. In contrast with LocalBandJets, the input and output require only
a finite prefix of jets. -/
noncomputable section
namespace ProofAudit.BandEndpointConsumer
open NavierStokes NavierStokes.TorusInverse
open NavierStokes.GaugeAliasDecay (Point)
open NavierStokes.VariableGaugeMean NavierStokes.LocalSignedRequest
open scoped ContDiff

theorem compactAlias_band_gain_finite {coord a b d α κ B β : ℝ} (U : SlowRegion coord)
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) (direction : Direction)
    (ε L M : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)
    (hB : 0 ≤ B) (q m p : ℕ) (hM : ∀ n, M n ≠ 0)
    (hfreq : ∀ n, |M n|⁻¹ ≤ B * ε n ^ κ * L n ^ q)
    (horder : β ≤ α + κ * (p : ℝ))
    {f : ℕ → GaugeAliasDecay.Point TorusInverse.Plane → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ((m + 2 * p : ℕ) : ℕ∞) (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : ∀ n, SupportedGauge a b (qLength coord) U.carrier (f n))
    (hp : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier (f n))
    (hm : ∀ n s, s ∈ U.carrier → PressureStream.pressureMass (f n) s = 0)
    (hsource : ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ (n : ℕ) (z : GaugeAliasDecay.Point TorusInverse.Plane), z.2.1 ∈ U.carrier → ∀ j ≤ m + 2 * p,
      ‖iteratedFDeriv ℝ j (f n) z‖ ≤ C * ε n ^ α * L n ^ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ (n : ℕ) (z : GaugeAliasDecay.Point TorusInverse.Plane), z.2.1 ∈ U.carrier → ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j
        (compactAlias d a b (M n) (qLength coord) (vector direction) (f n)) z‖ ≤
          C * ε n ^ β * L n ^ k := by
  obtain ⟨K, hK, hbK⟩ := ProofAudit.FinitePhysicalLocal.compactAlias_endpoint_local_finite U ha hab hd direction m p
  obtain ⟨C, hC, k, hbC⟩ := hsource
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

end ProofAudit.BandEndpointConsumer

#print axioms ProofAudit.BandEndpointConsumer.compactAlias_band_gain_finite
