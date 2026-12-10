import audit.EndpointPell

/-!
# Pell resonance scaling and the algebraic obstruction to smaller budgets

Only the arithmetic and the final contradiction are proved here. The
actual input and output jet estimates of the moving source are separate
analytic premises that must be discharged before claiming sharpness.
-/
noncomputable section
namespace ProofAudit.EndpointPellScale
open NavierStokes.TorusInverse ProofAudit.EndpointPell
open scoped BigOperators

noncomputable def resonanceM (d : Direction) (n : ℕ) : ℝ :=
  weight (pellFrequency d n) / |symbol d (pellFrequency d n)|

theorem resonanceM_pos (d : Direction) (n : ℕ) (hn : 0 < n) :
    0 < resonanceM d n :=
  div_pos (weight_pos _) (abs_pos.mpr (symbol_ne_zero d (pellFrequency_ne_zero d n hn)))

theorem resonanceM_mul_symbol_abs (d : Direction) (n : ℕ) (hn : 0 < n) :
    resonanceM d n * |symbol d (pellFrequency d n)| = weight (pellFrequency d n) := by
  unfold resonanceM
  exact div_mul_cancel₀ _ (abs_ne_zero.mpr (symbol_ne_zero d (pellFrequency_ne_zero d n hn)))

theorem resonanceM_lower (d : Direction) (n : ℕ) (hn : 0 < n) :
    weight (pellFrequency d n) ^ 2 / 2 ≤ resonanceM d n := by
  let W := weight (pellFrequency d n)
  let S := |symbol d (pellFrequency d n)|
  have hW : 0 < W := weight_pos _
  have hS : 0 < S := abs_pos.mpr (symbol_ne_zero d (pellFrequency_ne_zero d n hn))
  have hWS : S * W ≤ 2 := pellFrequency_symbol_weight_upper d n
  change W ^ 2 / 2 ≤ W / S
  apply (le_div_iff₀ hS).mpr
  nlinarith [mul_le_mul_of_nonneg_left hWS hW.le]

theorem resonanceM_upper (d : Direction) (n : ℕ) (hn : 0 < n) :
    resonanceM d n ≤ 6 * weight (pellFrequency d n) ^ 2 := by
  have h := reciprocal_symbol_bound d (pellFrequency_ne_zero d n hn)
  have hh : |symbol d (pellFrequency d n)|⁻¹ ≤
      6 * weight (pellFrequency d n) := by
    simpa only [one_div, abs_inv] using h
  unfold resonanceM
  rw [div_eq_mul_inv]
  calc
    _ ≤ weight (pellFrequency d n) * (6 * weight (pellFrequency d n)) :=
      mul_le_mul_of_nonneg_left hh (weight_pos _).le
    _ = _ := by ring

theorem resonanceM_pow_lower (d : Direction) (n p : ℕ) (hn : 0 < n) :
    weight (pellFrequency d n) ^ (2 * p) ≤
      2 ^ p * resonanceM d n ^ p := by
  have h := resonanceM_lower d n hn
  have hh : weight (pellFrequency d n) ^ 2 ≤ 2 * resonanceM d n := by
    linarith
  have hp := pow_le_pow_left₀ (sq_nonneg _) hh p
  simpa only [← pow_mul, mul_pow] using hp

/-- If the normalized moving-mode input and output jets have respectively
growth W^(m+2p-1) and W^m, no uniform inverse-frequency gain M^-p is possible.
Here the two jet comparisons are premises, not claimed analytic results. -/
theorem no_uniform_smaller_budget_of_growth (d : Direction) (m p : ℕ)
    (hp : 0 < p) {A B K : ℝ} (_hA : 0 ≤ A) (hB : 0 < B) (_hK : 0 ≤ K)
    (h : ∀ n : ℕ, 0 < n →
      B * weight (pellFrequency d n) ^ m ≤
        K * A * weight (pellFrequency d n) ^ (m + 2 * p - 1) *
          (resonanceM d n)⁻¹ ^ p) : False := by
  have hbound (n : ℕ) (hn : 0 < n) :
      B * weight (pellFrequency d n) ≤ K * A * 2 ^ p := by
    let W := weight (pellFrequency d n)
    let M := resonanceM d n
    let r := m + 2 * p - 1
    have hW : 0 < W := weight_pos _
    have hM : 0 < M := resonanceM_pos d n hn
    have h0 : B * W ^ m ≤ K * A * W ^ r * M⁻¹ ^ p := h n hn
    have h1 := mul_le_mul_of_nonneg_right h0 (pow_nonneg hM.le p)
    have he : (K * A * W ^ r * M⁻¹ ^ p) * M ^ p = K * A * W ^ r := by
      rw [mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero p (ne_of_gt hM)), mul_one]
    rw [he] at h1
    have hpow : W ^ (2 * p) ≤ (2 : ℝ) ^ p * M ^ p :=
      resonanceM_pow_lower d n p hn
    have h2 : B * W ^ (m + 2 * p) ≤ K * A * (2 : ℝ) ^ p * W ^ r := by
      calc
        _ = (B * W ^ m) * W ^ (2 * p) := by rw [pow_add]; ring
        _ ≤ (B * W ^ m) * ((2 : ℝ) ^ p * M ^ p) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (2 : ℝ) ^ p * ((B * W ^ m) * M ^ p) := by ring
        _ ≤ (2 : ℝ) ^ p * (K * A * W ^ r) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
    have hnexp : m + 2 * p = r + 1 := by dsimp [r]; omega
    rw [hnexp, pow_succ] at h2
    have h3 : (B * W) * W ^ r ≤ (K * A * (2 : ℝ) ^ p) * W ^ r := by
      calc
        _ = B * (W ^ r * W) := by ring
        _ ≤ _ := h2
    by_contra! hlt
    exact (not_lt_of_ge h3) (mul_lt_mul_of_pos_right hlt (pow_pos hW r))
  obtain ⟨n, hn⟩ := exists_nat_gt (K * A * (2 : ℝ) ^ p / B)
  have hpos : 0 < n + 1 := Nat.succ_pos _
  have hw := pellFrequency_weight_growth d (n + 1)
  have hlarge : K * A * (2 : ℝ) ^ p / B < weight (pellFrequency d (n + 1)) := by
    push_cast at hw
    linarith
  have hstrict : K * A * (2 : ℝ) ^ p < B * weight (pellFrequency d (n + 1)) := by
    simpa only [mul_comm] using (div_lt_iff₀ hB).mp hlarge
  exact (not_lt_of_ge (hbound (n + 1) hpos)) hstrict

end ProofAudit.EndpointPellScale

#print axioms ProofAudit.EndpointPellScale.resonanceM_pos
#print axioms ProofAudit.EndpointPellScale.resonanceM_mul_symbol_abs
#print axioms ProofAudit.EndpointPellScale.resonanceM_lower
#print axioms ProofAudit.EndpointPellScale.resonanceM_upper
#print axioms ProofAudit.EndpointPellScale.resonanceM_pow_lower
#print axioms ProofAudit.EndpointPellScale.no_uniform_smaller_budget_of_growth
