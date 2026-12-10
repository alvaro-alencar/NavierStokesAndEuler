import NavierStokes.TorusInverse

/-!
# Independent Pell arithmetic for endpoint sharpness

This file does not import the endpoint integral candidate. Its purpose is
to construct actual integer frequencies in both manuscript directions.
It is not yet part of the endpoint CI. No analytic sharpness theorem is
claimed by these arithmetic declarations.
-/
noncomputable section
namespace ProofAudit.EndpointPell

open NavierStokes.TorusInverse

/-- (A_n,B_n) are coefficients of (1+sqrt 2)^n in Z[sqrt 2]. -/
def pell : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | n+1 => ( (pell n).1 + 2 * (pell n).2, (pell n).1 + (pell n).2 )

theorem pell_a_pos (n : ℕ) : 0 < (pell n).1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change 0 < (pell n).1 + 2 * (pell n).2
    omega

theorem pell_b_le_a (n : ℕ) : (pell n).2 ≤ (pell n).1 := by
  cases n with
  | zero => decide
  | succ n =>
    change (pell n).1 + (pell n).2 ≤ (pell n).1 + 2 * (pell n).2
    omega

theorem pell_b_ge_index (n : ℕ) : n ≤ (pell n).2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have ha := pell_a_pos n
    change n + 1 ≤ (pell n).1 + (pell n).2
    omega

theorem pell_conjugate (n : ℕ) :
    ((pell n).1 : ℝ) - ((pell n).2 : ℝ) * Real.sqrt 2 =
      (1 - Real.sqrt 2) ^ n := by
  have hs : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  induction n with
  | zero => norm_num [pell]
  | succ n ih =>
    simp only [pell, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
    rw [← ih]
    nlinarith

theorem pell_positive_embedding (n : ℕ) :
    ((pell n).1 : ℝ) + ((pell n).2 : ℝ) * Real.sqrt 2 =
      (1 + Real.sqrt 2) ^ n := by
  have hs : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  induction n with
  | zero => norm_num [pell]
  | succ n ih =>
    simp only [pell, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
    rw [← ih]
    nlinarith

def pellFrequency (d : Direction) (n : ℕ) : Frequency :=
  let A : ℤ := (pell n).1
  let B : ℤ := (pell n).2
  match d with
  | .radial => (A-B, B)
  | .temporal => (B, B-A)

theorem pellFrequency_ne_zero (d : Direction) (n : ℕ) (hn : 0 < n) :
    pellFrequency d n ≠ 0 := by
  have hb : 0 < (pell n).2 := hn.trans_le (pell_b_ge_index n)
  have hb' : (0 : ℤ) < (pell n).2 := by exact_mod_cast hb
  cases d
  · intro h
    have he := congrArg Prod.snd h
    change ((pell n).2 : ℤ) = 0 at he
    exact (ne_of_gt hb') he
  · intro h
    have he := congrArg Prod.fst h
    change ((pell n).2 : ℤ) = 0 at he
    exact (ne_of_gt hb') he

theorem pellFrequency_radial_symbol (n : ℕ) :
    symbol .radial (pellFrequency .radial n) = (1-Real.sqrt 2)^n := by
  rw [symbol_formula, ← pell_conjugate n]
  simp [pellFrequency, vector]
  ring

theorem pellFrequency_temporal_symbol (n : ℕ) :
    symbol .temporal (pellFrequency .temporal n) = -(1-Real.sqrt 2)^n := by
  rw [symbol_formula, ← pell_conjugate n]
  simp [pellFrequency, vector]
  ring

theorem pellFrequency_weight (d : Direction) (n : ℕ) :
    weight (pellFrequency d n) = 1 + ((pell n).1 : ℝ) := by
  have hab : ((pell n).2 : ℝ) ≤ ((pell n).1 : ℝ) := by
    exact_mod_cast pell_b_le_a n
  have hb : 0 ≤ ((pell n).2 : ℝ) := Nat.cast_nonneg _
  cases d
  · simp only [weight, pellFrequency, Int.cast_sub, Int.cast_natCast,
      abs_of_nonneg (sub_nonneg.mpr hab), abs_of_nonneg hb]
    ring
  · simp only [weight, pellFrequency, Int.cast_sub, Int.cast_natCast,
      abs_of_nonpos (sub_nonpos.mpr hab), abs_of_nonneg hb]
    ring

theorem pellFrequency_weight_growth (d : Direction) (n : ℕ) :
    1 + (n : ℝ) ≤ weight (pellFrequency d n) := by
  rw [pellFrequency_weight]
  have h : (n : ℝ) ≤ ((pell n).1 : ℝ) := by
    exact_mod_cast (pell_b_ge_index n).trans (pell_b_le_a n)
  linarith

/-- The product of the two real embeddings has absolute value one. -/
theorem pell_abs_product (n : ℕ) :
    |(1-Real.sqrt 2)^n| * (1+Real.sqrt 2)^n = 1 := by
  have hs : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hs1 : 1 ≤ Real.sqrt 2 := by
    have h0 := Real.sqrt_nonneg 2
    nlinarith
  have he : |1-Real.sqrt 2| * (1+Real.sqrt 2) = 1 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hs1)]
    nlinarith
  rw [abs_pow, ← mul_pow, he, one_pow]

/-- Uniform two-sided scale comparison: for every n, the product of
the actual symbol magnitude and actual weight lies in [1/6,2].
The lower bound uses the project's existing Diophantine theorem
in a later integration step; here the upper bound is explicit. -/
theorem pellFrequency_symbol_weight_upper (d : Direction) (n : ℕ) :
    |symbol d (pellFrequency d n)| * weight (pellFrequency d n) ≤ 2 := by
  have he : |symbol d (pellFrequency d n)| = |(1-Real.sqrt 2)^n| := by
    cases d
    · rw [pellFrequency_radial_symbol]
    · rw [pellFrequency_temporal_symbol, abs_neg]
  rw [he, pellFrequency_weight]
  have ha : (1 : ℝ) ≤ ((pell n).1 : ℝ) := by
    exact_mod_cast pell_a_pos n
  have hb : 0 ≤ ((pell n).2 : ℝ) * Real.sqrt 2 := by positivity
  have hle : 1 + ((pell n).1 : ℝ) ≤ 2 * (1+Real.sqrt 2)^n := by
    rw [← pell_positive_embedding]
    linarith
  calc
    _ ≤ |(1-Real.sqrt 2)^n| * (2 * (1+Real.sqrt 2)^n) :=
      mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    _ = 2 := by
      rw [show |(1-Real.sqrt 2)^n| * (2 * (1+Real.sqrt 2)^n) =
        2 * (|(1-Real.sqrt 2)^n| * (1+Real.sqrt 2)^n) by ring,
        pell_abs_product, mul_one]

end ProofAudit.EndpointPell

#print axioms ProofAudit.EndpointPell.pell_a_pos
#print axioms ProofAudit.EndpointPell.pell_b_le_a
#print axioms ProofAudit.EndpointPell.pell_b_ge_index
#print axioms ProofAudit.EndpointPell.pell_conjugate
#print axioms ProofAudit.EndpointPell.pell_positive_embedding
#print axioms ProofAudit.EndpointPell.pellFrequency_ne_zero
#print axioms ProofAudit.EndpointPell.pellFrequency_radial_symbol
#print axioms ProofAudit.EndpointPell.pellFrequency_temporal_symbol
#print axioms ProofAudit.EndpointPell.pellFrequency_weight
#print axioms ProofAudit.EndpointPell.pellFrequency_weight_growth
#print axioms ProofAudit.EndpointPell.pell_abs_product
#print axioms ProofAudit.EndpointPell.pellFrequency_symbol_weight_upper
