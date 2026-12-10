import NavierStokes.TwoDerivative.TwoDerivativeBall

/-! A finite dyadic partition, independent of the oscillatory integral proof. -/
noncomputable section
namespace ProofAudit.EndpointDyadic
open NavierStokes.TorusInverse
open scoped BigOperators

theorem nat_le_two_pow (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ]
    have h : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    linarith

theorem finite_frequency_radius (H : ℝ) (hH : 0 < H) (s : Finset Frequency) :
    ∃ n : ℕ, ∀ k ∈ s, weight k ≤ H * (2 : ℝ) ^ n := by
  obtain ⟨n, hn⟩ := exists_nat_ge (∑ k ∈ s, weight k / H)
  refine ⟨n, ?_⟩
  intro k hk
  have hsingle : weight k / H ≤ ∑ l ∈ s, weight l / H :=
    Finset.single_le_sum (fun l _ => div_nonneg (weight_pos l).le hH.le) hk
  have hh := (div_le_iff₀ hH).mp (hsingle.trans (hn.trans (nat_le_two_pow n)))
  simpa only [mul_comm] using hh

theorem geometric_half_sum (n : ℕ) :
    ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- Partition into disjoint dyadic filters by induction, with no assumed partition. -/
theorem high_shell_sum_truncated
    (A : Frequency → ℝ) (H C : ℝ) (n : ℕ)
    (hshell : ∀ (j : ℕ) (t : Finset Frequency),
      (∀ k ∈ t, k ≠ 0) →
      (∀ k ∈ t, H * (2 : ℝ) ^ j < weight k) →
      (∀ k ∈ t, weight k ≤ 2 * (H * (2 : ℝ) ^ j)) →
      ∑ k ∈ t, A k ≤ C * (1 / 2 : ℝ) ^ j)
    (s : Finset Frequency) (hz : ∀ k ∈ s, k ≠ 0)
    (hlo : ∀ k ∈ s, H < weight k)
    (hhi : ∀ k ∈ s, weight k ≤ H * (2 : ℝ) ^ n) :
    ∑ k ∈ s, A k ≤ C * ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j := by
  classical
  induction n generalizing s with
  | zero =>
    have he : s = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro k hk
      exact (not_le_of_gt (hlo k hk)) (by simpa using hhi k hk)
    simp [he]
  | succ n ih =>
    let R : ℝ := H * (2 : ℝ) ^ n
    let low := s.filter (fun k => weight k ≤ R)
    let high := s.filter (fun k => ¬ weight k ≤ R)
    have hlow := ih low
      (fun k hk => hz k (Finset.mem_filter.mp hk).1)
      (fun k hk => hlo k (Finset.mem_filter.mp hk).1)
      (fun k hk => (Finset.mem_filter.mp hk).2)
    have hhigh := hshell n high
      (fun k hk => hz k (Finset.mem_filter.mp hk).1)
      (fun k hk => lt_of_not_ge (Finset.mem_filter.mp hk).2)
      (fun k hk => by
        calc
          weight k ≤ H * (2 : ℝ) ^ (n + 1) := hhi k (Finset.mem_filter.mp hk).1
          _ = 2 * (H * (2 : ℝ) ^ n) := by rw [pow_succ]; ring)
    have hsplit : (∑ k ∈ low, A k) + (∑ k ∈ high, A k) = ∑ k ∈ s, A k :=
      Finset.sum_filter_add_sum_filter_not s (fun k => weight k ≤ R) A
    rw [← hsplit, Finset.sum_range_succ, mul_add]
    exact add_le_add hlow hhigh

theorem high_shell_sum_uniform
    (A : Frequency → ℝ) (H C : ℝ) (hH : 0 < H) (hC : 0 ≤ C)
    (hshell : ∀ (j : ℕ) (t : Finset Frequency),
      (∀ k ∈ t, k ≠ 0) →
      (∀ k ∈ t, H * (2 : ℝ) ^ j < weight k) →
      (∀ k ∈ t, weight k ≤ 2 * (H * (2 : ℝ) ^ j)) →
      ∑ k ∈ t, A k ≤ C * (1 / 2 : ℝ) ^ j)
    (s : Finset Frequency) (hz : ∀ k ∈ s, k ≠ 0)
    (hlo : ∀ k ∈ s, H < weight k) :
    ∑ k ∈ s, A k ≤ 2 * C := by
  obtain ⟨n, hn⟩ := finite_frequency_radius H hH s
  have h := high_shell_sum_truncated A H C n hshell s hz hlo hn
  have hh : ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j ≤ 2 := by
    rw [geometric_half_sum]
    have hpos : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
    linarith
  exact h.trans ((mul_le_mul_of_nonneg_left hh hC).trans_eq (mul_comm _ _))

theorem all_frequency_sum_uniform
    (A : Frequency → ℝ) (H C D : ℝ) (hH : 0 < H) (hC : 0 ≤ C)
    (hball : ∀ t : Finset Frequency,
      (∀ k ∈ t, k ≠ 0) → (∀ k ∈ t, weight k ≤ H) → ∑ k ∈ t, A k ≤ D)
    (hshell : ∀ (j : ℕ) (t : Finset Frequency),
      (∀ k ∈ t, k ≠ 0) →
      (∀ k ∈ t, H * (2 : ℝ) ^ j < weight k) →
      (∀ k ∈ t, weight k ≤ 2 * (H * (2 : ℝ) ^ j)) →
      ∑ k ∈ t, A k ≤ C * (1 / 2 : ℝ) ^ j)
    (s : Finset Frequency) (hz : ∀ k ∈ s, k ≠ 0) :
    ∑ k ∈ s, A k ≤ D + 2 * C := by
  classical
  let low := s.filter (fun k => weight k ≤ H)
  let high := s.filter (fun k => ¬ weight k ≤ H)
  have hl := hball low
    (fun k hk => hz k (Finset.mem_filter.mp hk).1)
    (fun k hk => (Finset.mem_filter.mp hk).2)
  have hh := high_shell_sum_uniform A H C hH hC hshell high
    (fun k hk => hz k (Finset.mem_filter.mp hk).1)
    (fun k hk => lt_of_not_ge (Finset.mem_filter.mp hk).2)
  rw [← Finset.sum_filter_add_sum_filter_not s (fun k => weight k ≤ H) A]
  exact add_le_add hl hh

end ProofAudit.EndpointDyadic

#print axioms ProofAudit.EndpointDyadic.nat_le_two_pow
#print axioms ProofAudit.EndpointDyadic.finite_frequency_radius
#print axioms ProofAudit.EndpointDyadic.geometric_half_sum
#print axioms ProofAudit.EndpointDyadic.high_shell_sum_truncated
#print axioms ProofAudit.EndpointDyadic.high_shell_sum_uniform
#print axioms ProofAudit.EndpointDyadic.all_frequency_sum_uniform
