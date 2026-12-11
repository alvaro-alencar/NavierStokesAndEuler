import audit.EndpointOscillatory
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Finite differentiability of the scalar oscillatory integration step

This module isolates the one-dimensional part of the regularity problem.
It uses the actual interval integral and phase from EndpointOscillatory.
Only C^q is assumed, and all boundary terms follow from closed-strip support.
No finite-regularity claim for the joint torus or physical estimate is made.
-/

noncomputable section
open Set Function MeasureTheory
open scoped ContDiff Interval

namespace ProofAudit.EndpointFiniteLine
open ProofAudit.EndpointOscillatory

/-- Differentiation does not enlarge the closed support interval. -/
theorem iteratedDeriv_supported {a b : ℝ} {g : ℝ → ℂ}
    (hs : Function.support g ⊆ Icc a b) (j : ℕ) :
    Function.support (iteratedDeriv j g) ⊆ Icc a b := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using hs
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact support_deriv_subset.trans (closure_minimal ih isClosed_Icc)

/-- Repeated integration by parts with exactly q continuous derivatives.
The closed radial support supplies every required zero boundary term. -/
theorem oscIntegral_ibp_finite {a b : ℝ} {c : ℂ} {g : ℝ → ℂ}
    (hc : c ≠ 0) (q : ℕ) (hg : ContDiff ℝ (q : ℕ) g)
    (hs : Function.support g ⊆ Icc a b) :
    oscIntegral a b c g =
      (-c⁻¹) ^ q * oscIntegral a b c (iteratedDeriv q g) := by
  induction q with
  | zero => simp only [pow_zero, one_mul, iteratedDeriv_zero]
  | succ q ih =>
    have hreg := contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp hg
    have hprev := ih hreg.1
    have hd := contDiff_one_iff_deriv.mp hreg.2
    have hb := NavierStokes.RadialAlias.endpoint_zero_of_support
      hreg.2.continuous (iteratedDeriv_supported hs q)
    have hstep := oscIntegral_ibp_once hc
      (fun t => (hd.1 t).hasDerivAt) hd.2 hb.1 hb.2
    rw [hprev, hstep, pow_succ, mul_assoc, iteratedDeriv_succ]

/-- Genuine inverse-frequency gain for a C^q scalar coefficient. -/
theorem oscIntegral_norm_le_finite {a b : ℝ} (hab : a ≤ b)
    {c : ℂ} (hc : c ≠ 0) (hre : c.re = 0)
    {g : ℝ → ℂ} (q : ℕ) (hg : ContDiff ℝ (q : ℕ) g)
    (hs : Function.support g ⊆ Icc a b) :
    ‖oscIntegral a b c g‖ ≤
      ‖c‖⁻¹ ^ q * (∫ t in a..b, ‖iteratedDeriv q g t‖) := by
  rw [oscIntegral_ibp_finite hc q hg hs, norm_mul, norm_pow, norm_neg, norm_inv]
  exact mul_le_mul_of_nonneg_left
    (oscIntegral_norm_le_integral_norm hab c hre (iteratedDeriv q g)) (by positivity)

end ProofAudit.EndpointFiniteLine

#print axioms ProofAudit.EndpointFiniteLine.iteratedDeriv_supported
#print axioms ProofAudit.EndpointFiniteLine.oscIntegral_ibp_finite
#print axioms ProofAudit.EndpointFiniteLine.oscIntegral_norm_le_finite
