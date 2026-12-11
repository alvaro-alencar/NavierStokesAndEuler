import audit.EndpointPhysical

/-!
# Finite-order band gain at the oscillatory integral endpoint

For a fixed output order m and a chosen inverse-frequency power p, only
the quantitative source seminorm of order m+2p is required. Smoothness,
support, periodicity, integrated mass and the physical operator are kept
unchanged. This is not a finite-C^r existence theorem for the PDE.
The original all-order gain is recovered as a corollary.
-/

noncomputable section
namespace ProofAudit.EndpointBand

open NavierStokes NavierStokes.TorusInverse
open NavierStokes.GaugeAliasDecay (Point)
open NavierStokes.VariableGaugeMean NavierStokes.LocalSignedRequest NavierStokes.WeightedClasses
open ProofAudit.EndpointPhysical
open Set Filter Function MeasureTheory
open scoped ContDiff Topology Interval BigOperators

/-- Quantitative gain through order m from a single finite-order source bound. -/
theorem compactAlias_bandJets_endpoint {coord a b d α κ B : ℝ} (U : SlowRegion coord)
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) (direction : Direction)
    (ε L M : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)
    (hB : 0 ≤ B) (q : ℕ) (hM : ∀ n, M n ≠ 0)
    (hfreq : ∀ n, |M n|⁻¹ ≤ B * ε n ^ κ * L n ^ q)
    {f : ℕ → GaugeAliasDecay.Point TorusInverse.Plane → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : ∀ n, SupportedGauge a b (qLength coord) U.carrier (f n))
    (hp : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier (f n))
    (hm : ∀ n s, s ∈ U.carrier → PressureStream.pressureMass (f n) s = 0)
    (m p : ℕ) (β : ℝ) (horder : β ≤ α + κ * (p : ℝ))
    (hsource : ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ n z, z.2.1 ∈ U.carrier → ∀ j ≤ m + 2 * p,
      ‖iteratedFDeriv ℝ j (f n) z‖ ≤ C * ε n ^ α * L n ^ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ n z, z.2.1 ∈ U.carrier → ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j
        (compactAlias d a b (M n) (qLength coord) (vector direction) (f n)) z‖ ≤
          C * ε n ^ β * L n ^ k := by
  obtain ⟨K, hK, hbK⟩ := compactAlias_endpoint_local U ha hab hd direction m p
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

/-- All-order compatibility: select the finite gain before extracting the source norm. -/
theorem localBandJets_compactAlias_endpoint_gain {coord a b d α κ B : ℝ} (U : SlowRegion coord)
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) (direction : Direction)
    (ε L M : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεone : ∀ n, ε n ≤ 1) (hL : ∀ n, 1 ≤ L n)
    (hκ : 0 < κ) (hB : 0 ≤ B) (q : ℕ) (hM : ∀ n, M n ≠ 0)
    (hfreq : ∀ n, |M n|⁻¹ ≤ B * ε n ^ κ * L n ^ q)
    {f : ℕ → GaugeAliasDecay.Point TorusInverse.Plane → ℝ}
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (PhysicalMeanDomain.slowDomain U.carrier))
    (hs : ∀ n, SupportedGauge a b (qLength coord) U.carrier (f n))
    (hp : ∀ n, PhysicalMeanDomain.PeriodicOn U.carrier (f n))
    (hm : ∀ n s, s ∈ U.carrier → PressureStream.pressureMass (f n) s = 0)
    (hsource : PhysicalMeanDomain.LocalBandJets U.carrier ε L α f) (β : ℝ) :
    PhysicalMeanDomain.LocalBandJets U.carrier ε L β
      (fun n => compactAlias d a b (M n) (qLength coord) (vector direction) (f n)) := by
  obtain ⟨p, hpnat⟩ := exists_nat_gt ((β - α) / κ)
  have horder : β ≤ α + κ * (p : ℝ) := by
    have hh := (div_lt_iff₀ hκ).mp hpnat
    nlinarith
  intro m
  exact compactAlias_bandJets_endpoint U ha hab hd direction ε L M hε hεone hL
    hB q hM hfreq hf hs hp hm m p β horder (hsource (m + 2 * p))

end ProofAudit.EndpointBand

#print axioms ProofAudit.EndpointBand.compactAlias_bandJets_endpoint
#print axioms ProofAudit.EndpointBand.localBandJets_compactAlias_endpoint_gain
