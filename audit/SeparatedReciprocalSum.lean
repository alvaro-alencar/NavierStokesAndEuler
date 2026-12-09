import NavierStokes.QuadraticFourierData
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.Order.Floor.Semiring

/-! Generic arithmetic lemma for the two-derivative audit.
The floor map sends separated positive reals injectively into natural
numbers. Splitting by sign and rescaling gives the finite reciprocal
square bound. This is a candidate, pending strict Lean/axiom verification. -/

noncomputable section

namespace ProofAudit.SeparatedReciprocalSum

open scoped BigOperators

def pSeriesConstant : ℝ := ∑' n : ℕ, (((n : ℝ) + 1) ^ 2)⁻¹

theorem summable_shifted_inv_sq :
    Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹) := by
  have h : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num)
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) 1).2 h

/-- A finite set of positive unit-separated reals has uniformly bounded
    reciprocal-square sum, independent of its cardinality. -/
theorem positive_separated_sum_bound {ι : Type*} (s : Finset ι)
    (f : ι → ℝ) (hpos : ∀ i ∈ s, 1 ≤ f i)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ |f i - f j|) :
    ∑ i ∈ s, (f i ^ 2)⁻¹ ≤ pSeriesConstant := by
  let b : ι → ℕ := fun i => Nat.floor (f i - 1)
  let g : ℕ → ℝ := fun n => (((n : ℝ) + 1) ^ 2)⁻¹
  have hlo (i : ι) (hi : i ∈ s) : (b i : ℝ) + 1 ≤ f i := by
    dsimp [b]
    linarith [Nat.floor_le (sub_nonneg.mpr (hpos i hi))]
  have hhi (i : ι) : f i < (b i : ℝ) + 2 := by
    dsimp [b]
    linarith [Nat.lt_floor_add_one (f i - 1)]
  have hinj : Set.InjOn b (↑s : Set ι) := by
    intro i hi j hj hij
    by_contra hne
    have heq : (b i : ℝ) = (b j : ℝ) := by rw [hij]
    have hlt : |f i - f j| < 1 := by
      apply abs_lt.mpr
      constructor
      · linarith [hlo i hi, hhi j]
      · linarith [hlo j hj, hhi i]
    exact (not_lt_of_ge (hsep i hi j hj hne)) hlt
  calc
    ∑ i ∈ s, (f i ^ 2)⁻¹ ≤ ∑ i ∈ s, g (b i) := by
      apply Finset.sum_le_sum
      intro i hi
      have hh : 0 ≤ (b i : ℝ) + 1 := by positivity
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hh (hlo i hi) 2)
    _ = ∑ n ∈ s.image b, g n := (Finset.sum_image hinj).symm
    _ ≤ pSeriesConstant := by
      exact summable_shifted_inv_sq.sum_le_tsum (s.image b) (fun _ _ => by positivity)

/-- Negative values are handled by applying the positive estimate to
    their opposites, not by assuming that absolute values are injective
    on the entire set. -/
theorem signed_separated_sum_bound {ι : Type*} (s : Finset ι)
    (f : ι → ℝ) (hpos : ∀ i ∈ s, 1 ≤ |f i|)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ |f i - f j|) :
    ∑ i ∈ s, (f i ^ 2)⁻¹ ≤ 2 * pSeriesConstant := by
  classical
  have hp : ∑ i ∈ s.filter (fun i => 0 ≤ f i), (f i ^ 2)⁻¹ ≤
      pSeriesConstant := by
    apply positive_separated_sum_bound
    · intro i hi
      obtain ⟨his, hfi⟩ := Finset.mem_filter.mp hi
      simpa only [abs_of_nonneg hfi] using hpos i his
    · intro i hi j hj hij
      exact hsep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij
  have hn : ∑ i ∈ s.filter (fun i => ¬ 0 ≤ f i), ((-f i) ^ 2)⁻¹ ≤
      pSeriesConstant := by
    apply positive_separated_sum_bound (f := fun i => - f i)
    · intro i hi
      obtain ⟨his, hfi⟩ := Finset.mem_filter.mp hi
      simpa only [abs_of_neg (lt_of_not_ge hfi)] using hpos i his
    · intro i hi j hj hij
      have h := hsep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij
      change 1 ≤ |-f i - -f j|
      rw [show -f i - -f j = -(f i - f j) by ring, abs_neg]
      exact h
  have hn' : ∑ i ∈ s.filter (fun i => ¬ 0 ≤ f i), (f i ^ 2)⁻¹ ≤
      pSeriesConstant := by simpa only [neg_sq] using hn
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i => 0 ≤ f i)]
  linarith [add_le_add hp hn']

/-- Rescale a delta-separated family, with every value at least delta
    away from zero. The bound is proportional to delta^{-2}. -/
theorem scaled_separated_sum_bound {ι : Type*} (s : Finset ι)
    (f : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hpos : ∀ i ∈ s, δ ≤ |f i|)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ |f i - f j|) :
    ∑ i ∈ s, (f i ^ 2)⁻¹ ≤ (δ ^ 2)⁻¹ * (2 * pSeriesConstant) := by
  have h := signed_separated_sum_bound s (fun i => f i / δ)
    (by
      intro i hi
      change 1 ≤ |f i / δ|
      rw [abs_div, abs_of_pos hδ]
      exact (le_div_iff₀ hδ).2 (by simpa only [one_mul] using hpos i hi))
    (by
      intro i hi j hj hij
      change 1 ≤ |f i / δ - f j / δ|
      rw [← sub_div, abs_div, abs_of_pos hδ]
      exact (le_div_iff₀ hδ).2 (by simpa only [one_mul] using hsep i hi j hj hij))
  calc
    ∑ i ∈ s, (f i ^ 2)⁻¹ =
        ∑ i ∈ s, (δ ^ 2)⁻¹ * ((f i / δ) ^ 2)⁻¹ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [div_pow, inv_div, div_eq_mul_inv, ← mul_assoc]
      rw [inv_mul_cancel₀ (pow_ne_zero 2 (ne_of_gt hδ)), one_mul]
    _ = (δ ^ 2)⁻¹ * ∑ i ∈ s, ((f i / δ) ^ 2)⁻¹ := by
      rw [Finset.mul_sum]
    _ ≤ (δ ^ 2)⁻¹ * (2 * pSeriesConstant) :=
      mul_le_mul_of_nonneg_left h (by positivity)

#print axioms summable_shifted_inv_sq
#print axioms positive_separated_sum_bound
#print axioms signed_separated_sum_bound
#print axioms scaled_separated_sum_bound

end ProofAudit.SeparatedReciprocalSum
