import NavierStokes.TorusInverse

/- First arithmetic step for Proposition 4. No claim about the full integral. -/
noncomputable section
namespace ProofAudit.Prop4
open NavierStokes.TorusInverse

def phase (v : Plane) (k : Frequency) : ℝ :=
  v.1 * (k.1 : ℝ) + v.2 * (k.2 : ℝ)

def LowerBound (v : Plane) (c : ℝ) : Prop :=
  ∀ k : Frequency, k ≠ 0 → c ≤ weight k * |phase v k|

theorem phase_sub (v : Plane) (k l : Frequency) :
    phase v (k - l) = phase v k - phase v l := by
  simp only [phase, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
  ring

theorem weight_gap (k l : Frequency) :
    weight (k - l) ≤ weight k + weight l - 1 := by
  simp only [weight, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
  have hx : |(k.1 : ℝ) - (l.1 : ℝ)| ≤ |(k.1 : ℝ)| + |(l.1 : ℝ)| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (k.1 : ℝ) (-(l.1 : ℝ))
  have hy : |(k.2 : ℝ) - (l.2 : ℝ)| ≤ |(k.2 : ℝ)| + |(l.2 : ℝ)| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (k.2 : ℝ) (-(l.2 : ℝ))
  linarith

theorem ball_separation {v : Plane} {c R : ℝ} (h : LowerBound v c)
    (hr : 0 < R) {k l : Frequency} (hk : weight k ≤ 2 * R)
    (hl : weight l ≤ 2 * R) (hne : k ≠ l) :
    c / (4 * R) ≤ |phase v k - phase v l| := by
  rw [← phase_sub]
  apply (div_le_iff₀ (by positivity : 0 < 4 * R)).mpr
  rw [mul_comm |phase v (k - l)|]
  exact (h (k - l) (sub_ne_zero.mpr hne)).trans
    (mul_le_mul_of_nonneg_right (by linarith [weight_gap k l]) (abs_nonneg _))

theorem gap_from_zero {v : Plane} {c R : ℝ} (h : LowerBound v c)
    (hr : 0 < R) {k : Frequency} (hk : weight k ≤ 2 * R) (hne : k ≠ 0) :
    c / (2 * R) ≤ |phase v k| := by
  apply (div_le_iff₀ (by positivity : 0 < 2 * R)).mpr
  rw [mul_comm |phase v k|]
  exact (h k hne).trans (mul_le_mul_of_nonneg_right hk (abs_nonneg _))

theorem resonance_obstructs {v : Plane} {c : ℝ} (hc : 0 < c)
    {k : Frequency} (hk : k ≠ 0) (hz : phase v k = 0) :
    ¬ LowerBound v c := by
  intro h
  have hle := h k hk
  rw [hz, abs_zero, mul_zero] at hle
  exact (not_le_of_gt hc) hle

#print axioms ball_separation
#print axioms gap_from_zero
#print axioms resonance_obstructs
end ProofAudit.Prop4

namespace ProofAudit.Prop4

/-- The arithmetic cost for a single mode. W is its angular size, x the
absolute phase. This part is independent of the dimension of the lattice. -/
theorem mode_bound {W x L c : ℝ} {p s : ℕ}
    (hW : 0 ≤ W) (hx : 0 ≤ x) (hL : 0 ≤ L)
    (h : c ≤ W ^ s * x ^ p) :
    c * L ^ p ≤ max W (L * x) ^ (s + p) := by
  calc
    _ ≤ (W ^ s * x ^ p) * L ^ p := mul_le_mul_of_nonneg_right h (by positivity)
    _ = W ^ s * (L * x) ^ p := by rw [mul_pow]; ring
    _ ≤ max W (L * x) ^ s * max W (L * x) ^ p :=
      mul_le_mul (pow_le_pow_left₀ hW (le_max_left _ _) _)
        (pow_le_pow_left₀ (mul_nonneg hL hx) (le_max_right _ _) _)
        (by positivity) (pow_nonneg (hW.trans (le_max_left _ _)) _)
    _ = _ := (pow_add _ _ _).symm

theorem mode_iff {W x c : ℝ} (p s : ℕ) (hW : 0 < W) (hx : 0 < x) :
    (∀ L : ℝ, 0 < L → c * L ^ p ≤ max W (L * x) ^ (s + p)) ↔
      c ≤ W ^ s * x ^ p := by
  constructor
  · intro h
    have ht := h (W / x) (by positivity)
    rw [div_mul_cancel₀ _ hx.ne', max_self, div_pow, ← mul_div_assoc,
        div_le_iff₀ (by positivity : 0 < x ^ p), pow_add] at ht
    apply le_of_mul_le_mul_right _ (by positivity : 0 < W ^ p)
    calc
      _ ≤ _ := ht
      _ = _ := by ring
  · intro h L hL
    exact mode_bound hW.le hx.le hL.le h

/-- Planar exponent, for a nonzero mode of nonzero phase. -/
theorem planar_mode_iff {W x c : ℝ} (p : ℕ) (hW : 0 < W) (hx : 0 < x) :
    (∀ L : ℝ, 0 < L → c * L ^ p ≤ max W (L * x) ^ (p + p)) ↔
      c ≤ (W * x) ^ p := by
  rw [mul_pow, mode_iff p p hW hx]

#print axioms mode_bound
#print axioms mode_iff
#print axioms planar_mode_iff
end ProofAudit.Prop4
