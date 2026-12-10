import NavierStokes.TwoDerivative.SeparatedReciprocalSum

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
    · linarith [bin_lower f hδ i (hlo i hi), bin_upper f (T := T) hδ j]
    · linarith [bin_lower f hδ j (hlo j hj), bin_upper f (T := T) hδ i]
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

end ProofAudit.EndpointOscillatory

#print axioms ProofAudit.EndpointOscillatory.bin_lower
#print axioms ProofAudit.EndpointOscillatory.bin_upper
#print axioms ProofAudit.EndpointOscillatory.bin_injOn
#print axioms ProofAudit.EndpointOscillatory.positive_separated_count_le
#print axioms ProofAudit.EndpointOscillatory.inverse_square_step
#print axioms ProofAudit.EndpointOscillatory.shifted_inverse_square_range_le
#print axioms ProofAudit.EndpointOscillatory.shifted_inverse_square_finset_le
#print axioms ProofAudit.EndpointOscillatory.positive_separated_tail_le
