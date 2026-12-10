import NavierStokes.TwoDerivative.TwoDerivativeBall

/-!
# Packing and reciprocal tails for the endpoint oscillatory estimate

Isolated arithmetic candidate. These are finite-set estimates, not yet
a formal proof of the full oscillatory integral endpoint.
-/
noncomputable section
open scoped BigOperators
namespace ProofAudit.EndpointOscillatory

def bin {ι : Type*} (f : ι → ℝ) (T δ : ℝ) (i : ι) : ℕ :=
  Nat.floor ((f i - T) / δ)

theorem bin_lower {ι : Type*} (f : ι → ℝ) {T δ : ℝ} (hδ : 0 < δ)
    (i : ι) (hi : T ≤ f i) :
    T + δ * (bin f T δ i : ℝ) ≤ f i := by
  have h := Nat.floor_le (div_nonneg (sub_nonneg.mpr hi) hδ.le)
  have h' := (le_div_iff₀ hδ).mp h
  unfold bin
  linarith [h']

theorem bin_upper {ι : Type*} (f : ι → ℝ) {T δ : ℝ} (hδ : 0 < δ)
    (i : ι) :
    f i < T + δ * ((bin f T δ i : ℝ) + 1) := by
  have h := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one ((f i - T) / δ))
  unfold bin
  linarith

theorem bin_injOn {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    {T δ : ℝ} (hδ : 0 < δ) (hlo : ∀ i ∈ s, T ≤ f i)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ |f i - f j|) :
    Set.InjOn (bin f T δ) (↑s : Set ι) := by
  intro i hi j hj hij
  by_contra hne
  have heq : (bin f T δ i : ℝ) = (bin f T δ j : ℝ) := by rw [hij]
  have hlt : |f i - f j| < δ := by
    apply abs_lt.mpr
    constructor
    · have hl := bin_lower f hδ i (hlo i hi)
      have hu := bin_upper f (T := T) hδ j
      rw [heq] at hl
      linarith
    · have hl := bin_lower f hδ j (hlo j hj)
      have hu := bin_upper f (T := T) hδ i
      rw [heq] at hu
      linarith
  exact (not_lt_of_ge (hsep i hi j hj hne)) hlt

/-- Packing bound on one sign of the symbol. -/
theorem positive_separated_count_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    {T δ : ℝ} (hδ : 0 < δ) (hT : 0 ≤ T)
    (hlo : ∀ i ∈ s, 0 ≤ f i) (hhi : ∀ i ∈ s, f i ≤ T)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ |f i - f j|) :
    (s.card : ℝ) ≤ 1 + T / δ := by
  classical
  let b := bin f 0 δ
  have hinj : Set.InjOn b (↑s : Set ι) := bin_injOn s f hδ hlo hsep
  have hsub : s.image b ⊆ Finset.range (Nat.floor (T / δ) + 1) := by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    unfold b bin
    simp only [sub_zero]
    exact Nat.floor_le_floor (div_le_div_of_nonneg_right (hhi i hi) hδ.le)
  have hcard : s.card ≤ Nat.floor (T / δ) + 1 := by
    rw [← Finset.card_image_of_injOn hinj]
    simpa only [Finset.card_range] using Finset.card_le_card hsub
  have hc : (s.card : ℝ) ≤ (Nat.floor (T / δ) : ℝ) + 1 := by exact_mod_cast hcard
  linarith [Nat.floor_le (div_nonneg hT hδ.le)]

theorem inverse_square_step {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    ((x + δ) ^ 2)⁻¹ ≤ δ⁻¹ * (x⁻¹ - (x + δ)⁻¹) := by
  have hpos : 0 < x + δ := by linarith
  calc
    _ ≤ (x * (x + δ))⁻¹ := by
      apply inv_anti₀ (mul_pos hx hpos)
      nlinarith [mul_nonneg hδ.le hpos.le]
    _ = _ := by
      field_simp [ne_of_gt hx, ne_of_gt hδ, ne_of_gt hpos]
      ring

/-- Telescoping reciprocal-square tail, with no dependence on the number of terms. -/
theorem shifted_inverse_square_range_le (T δ : ℝ) (hT : 0 < T) (hδ : 0 < δ)
    (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), ((T + δ * (n : ℝ)) ^ 2)⁻¹ ≤
      (T ^ 2)⁻¹ + δ⁻¹ * (T⁻¹ - (T + δ * (N : ℝ))⁻¹) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hx : 0 < T + δ * (N : ℝ) :=
      add_pos_of_pos_of_nonneg hT (mul_nonneg hδ.le (Nat.cast_nonneg _))
    have hs := inverse_square_step hx hδ
    have he : T + δ * ((N + 1 : ℕ) : ℝ) = T + δ * (N : ℝ) + δ := by
      rw [Nat.cast_succ]
      ring
    rw [he]
    calc
      _ ≤ ((T ^ 2)⁻¹ + δ⁻¹ * (T⁻¹ - (T + δ * (N : ℝ))⁻¹)) +
          δ⁻¹ * ((T + δ * (N : ℝ))⁻¹ - (T + δ * (N : ℝ) + δ)⁻¹) :=
        add_le_add ih hs
      _ = _ := by ring

theorem shifted_inverse_square_finset_le (T δ : ℝ) (hT : 0 < T) (hδ : 0 < δ)
    (s : Finset ℕ) :
    ∑ n ∈ s, ((T + δ * (n : ℝ)) ^ 2)⁻¹ ≤ (T ^ 2)⁻¹ + δ⁻¹ * T⁻¹ := by
  let N := ∑ n ∈ s, n
  have hsub : s ⊆ Finset.range (N + 1) := by
    intro n hn
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Finset.single_le_sum (fun i (_ : i ∈ s) => Nat.zero_le i) hn))
  calc
    _ ≤ ∑ n ∈ Finset.range (N + 1), ((T + δ * (n : ℝ)) ^ 2)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ (T ^ 2)⁻¹ + δ⁻¹ * (T⁻¹ - (T + δ * (N : ℝ))⁻¹) :=
      shifted_inverse_square_range_le T δ hT hδ N
    _ ≤ _ := by
      have hn : 0 ≤ δ⁻¹ * (T + δ * (N : ℝ))⁻¹ := by positivity
      rw [mul_sub]
      linarith

/-- A separated positive family bounded away from T has a reciprocal-square
tail of order (δ*T)^{-1}, rather than the global δ^{-2} estimate. -/
theorem positive_separated_tail_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    {T δ : ℝ} (hδ : 0 < δ) (hT : 0 < T)
    (hlo : ∀ i ∈ s, T ≤ f i)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ |f i - f j|) :
    ∑ i ∈ s, (f i ^ 2)⁻¹ ≤ (T ^ 2)⁻¹ + δ⁻¹ * T⁻¹ := by
  classical
  let b := bin f T δ
  have hinj : Set.InjOn b (↑s : Set ι) := bin_injOn s f hδ hlo hsep
  calc
    _ ≤ ∑ i ∈ s, ((T + δ * (b i : ℝ)) ^ 2)⁻¹ := by
      apply Finset.sum_le_sum
      intro i hi
      apply inv_anti₀ (by positivity)
      exact pow_le_pow_left₀ (by positivity) (bin_lower f hδ i (hlo i hi)) 2
    _ = ∑ n ∈ s.image b, ((T + δ * (n : ℝ)) ^ 2)⁻¹ :=
      (Finset.sum_image (f := fun n : ℕ => ((T + δ * (n : ℝ)) ^ 2)⁻¹) hinj).symm
    _ ≤ _ := shifted_inverse_square_finset_le T δ hT hδ (s.image b)


/-! ## Both signs and the actual manuscript symbols -/

theorem signed_separated_count_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    {T δ : ℝ} (hδ : 0 < δ) (hT : 0 ≤ T)
    (hhi : ∀ i ∈ s, |f i| ≤ T)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ |f i - f j|) :
    (s.card : ℝ) ≤ 2 * (1 + T / δ) := by
  classical
  let pos := s.filter (fun i => 0 ≤ f i)
  let neg := s.filter (fun i => ¬ 0 ≤ f i)
  have hp := positive_separated_count_le pos f hδ hT
    (fun i hi => (Finset.mem_filter.mp hi).2)
    (fun i hi => (le_abs_self (f i)).trans (hhi i (Finset.mem_filter.mp hi).1))
    (fun i hi j hj hij => hsep i (Finset.mem_filter.mp hi).1 j
      (Finset.mem_filter.mp hj).1 hij)
  have hn := positive_separated_count_le neg (fun i => - f i) hδ hT
    (fun i hi => neg_nonneg.mpr (le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hi).2)))
    (fun i hi => (neg_le_abs (f i)).trans (hhi i (Finset.mem_filter.mp hi).1))
    (fun i hi j hj hij => by
      have hh := hsep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij
      change δ ≤ |-f i - -f j|
      rw [show -f i - -f j = -(f i - f j) by ring, abs_neg]
      exact hh)
  have hc : (pos.card : ℝ) + (neg.card : ℝ) = (s.card : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := s) (fun i => 0 ≤ f i))
  linarith

theorem signed_separated_tail_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    {T δ : ℝ} (hδ : 0 < δ) (hT : 0 < T)
    (hlo : ∀ i ∈ s, T ≤ |f i|)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ |f i - f j|) :
    ∑ i ∈ s, (f i ^ 2)⁻¹ ≤ 2 * ((T ^ 2)⁻¹ + δ⁻¹ * T⁻¹) := by
  classical
  have hp : ∑ i ∈ s.filter (fun i => 0 ≤ f i), (f i ^ 2)⁻¹ ≤
      (T ^ 2)⁻¹ + δ⁻¹ * T⁻¹ := by
    apply positive_separated_tail_le _ f hδ hT
    · intro i hi
      obtain ⟨his, hfi⟩ := Finset.mem_filter.mp hi
      simpa only [abs_of_nonneg hfi] using hlo i his
    · intro i hi j hj hij
      exact hsep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij
  have hn : ∑ i ∈ s.filter (fun i => ¬ 0 ≤ f i), ((-f i) ^ 2)⁻¹ ≤
      (T ^ 2)⁻¹ + δ⁻¹ * T⁻¹ := by
    apply positive_separated_tail_le _ (fun i => -f i) hδ hT
    · intro i hi
      obtain ⟨his, hfi⟩ := Finset.mem_filter.mp hi
      simpa only [abs_of_neg (lt_of_not_ge hfi)] using hlo i his
    · intro i hi j hj hij
      have hh := hsep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij
      change δ ≤ |-f i - -f j|
      rw [show -f i - -f j = -(f i - f j) by ring, abs_neg]
      exact hh
  have hn' : ∑ i ∈ s.filter (fun i => ¬ 0 ≤ f i), (f i ^ 2)⁻¹ ≤
      (T ^ 2)⁻¹ + δ⁻¹ * T⁻¹ := by simpa only [neg_sq] using hn
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i => 0 ≤ f i)]
  linarith [add_le_add hp hn']

open NavierStokes.TorusInverse
open NavierStokes.TwoDerivative.TwoDerivativeInverse

theorem abs_ge_inv_of_reciprocal_le {x R : ℝ} (hx : x ≠ 0)
    (hR : 0 < R) (h : |1 / x| ≤ R) : R⁻¹ ≤ |x| := by
  rw [abs_div, abs_one] at h
  have h' := (div_le_iff₀ (abs_pos.mpr hx)).mp h
  rw [← one_div]
  exact (div_le_iff₀ hR).2 (by simpa only [mul_comm] using h')

theorem symbol_ball_separation (d : Direction) (s : Finset Frequency)
    {R : ℝ} (hR : 0 < R) (hw : ∀ k ∈ s, weight k ≤ R) :
    ∀ k ∈ s, ∀ l ∈ s, k ≠ l → (12 * R)⁻¹ ≤ |symbol d k - symbol d l| := by
  intro k hk l hl hkl
  have hn : symbol d k - symbol d l ≠ 0 := by
    rw [← symbol_sub]
    exact symbol_ne_zero d (sub_ne_zero.mpr hkl)
  apply abs_ge_inv_of_reciprocal_le hn (by positivity)
  exact (reciprocal_symbol_difference_le d hkl).trans (by linarith [hw k hk, hw l hl])

/-- On a frequency ball, the number of near-resonant symbols grows
only linearly in the radius and the threshold. -/
theorem symbol_ball_near_count (d : Direction) (s : Finset Frequency)
    {R T : ℝ} (hR : 0 < R) (hT : 0 ≤ T)
    (hw : ∀ k ∈ s, weight k ≤ R)
    (hnear : ∀ k ∈ s, |symbol d k| ≤ T) :
    (s.card : ℝ) ≤ 2 * (1 + 12 * R * T) := by
  have h := signed_separated_count_le s (symbol d) (δ := (12 * R)⁻¹)
    (by positivity) hT hnear (symbol_ball_separation d s hR hw)
  simpa only [div_inv_eq_mul, mul_comm T (12 * R)] using h

/-- Away from the small-divisor threshold, the reciprocal square sum
has a radius-linear tail, not a radius-square global bound. -/
theorem symbol_ball_far_tail (d : Direction) (s : Finset Frequency)
    {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (hw : ∀ k ∈ s, weight k ≤ R)
    (hfar : ∀ k ∈ s, T ≤ |symbol d k|) :
    ∑ k ∈ s, (symbol d k ^ 2)⁻¹ ≤ 2 * ((T ^ 2)⁻¹ + 12 * R * T⁻¹) := by
  have h := signed_separated_tail_le s (symbol d) (δ := (12 * R)⁻¹)
    (by positivity) hT hfar (symbol_ball_separation d s hR hw)
  simpa only [inv_inv] using h

end ProofAudit.EndpointOscillatory

#print axioms ProofAudit.EndpointOscillatory.bin_lower
#print axioms ProofAudit.EndpointOscillatory.bin_upper
#print axioms ProofAudit.EndpointOscillatory.bin_injOn
#print axioms ProofAudit.EndpointOscillatory.positive_separated_count_le
#print axioms ProofAudit.EndpointOscillatory.inverse_square_step
#print axioms ProofAudit.EndpointOscillatory.shifted_inverse_square_range_le
#print axioms ProofAudit.EndpointOscillatory.shifted_inverse_square_finset_le
#print axioms ProofAudit.EndpointOscillatory.positive_separated_tail_le

#print axioms ProofAudit.EndpointOscillatory.signed_separated_count_le
#print axioms ProofAudit.EndpointOscillatory.signed_separated_tail_le
#print axioms ProofAudit.EndpointOscillatory.abs_ge_inv_of_reciprocal_le
#print axioms ProofAudit.EndpointOscillatory.symbol_ball_separation
#print axioms ProofAudit.EndpointOscillatory.symbol_ball_near_count
#print axioms ProofAudit.EndpointOscillatory.symbol_ball_far_tail
