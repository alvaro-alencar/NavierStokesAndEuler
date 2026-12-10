import NavierStokes.TwoDerivative.TwoDerivativeBall
import NavierStokes.RadialAlias
import NavierStokes.ParametricTorusInverse
import Mathlib.Analysis.Complex.RealDeriv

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


/-! ## From quadratic Fourier moments to finite shell bounds -/

/-- An order-r weighted quadratic moment controls the unweighted norm
on every finite shell with lower radius R. -/
theorem shell_coeff_square_bound (s : Finset Frequency) (a : Frequency → ℂ)
    (r : ℕ) {R B : ℝ} (hR : 0 < R)
    (hlo : ∀ k ∈ s, R ≤ weight k)
    (ha : ∑ k ∈ s, (weight k ^ r * ‖a k‖) ^ 2 ≤ B ^ 2) :
    ∑ k ∈ s, ‖a k‖ ^ 2 ≤ (B * (R ^ r)⁻¹) ^ 2 := by
  have hRi : 0 ≤ (R ^ r)⁻¹ := inv_nonneg.mpr (pow_nonneg hR.le _)
  calc
    _ ≤ ∑ k ∈ s, ((weight k ^ r * ‖a k‖) * (R ^ r)⁻¹) ^ 2 := by
      apply Finset.sum_le_sum
      intro k hk
      apply pow_le_pow_left₀ (norm_nonneg _)
      have hp := pow_le_pow_left₀ hR.le (hlo k hk) r
      calc
        ‖a k‖ = (R ^ r * ‖a k‖) * (R ^ r)⁻¹ := by
          field_simp [ne_of_gt (pow_pos hR r)]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hp (norm_nonneg _)) hRi
    _ = (∑ k ∈ s, (weight k ^ r * ‖a k‖) ^ 2) * ((R ^ r)⁻¹) ^ 2 := by
      simp_rw [mul_pow]
      rw [Finset.sum_mul]
    _ ≤ B ^ 2 * ((R ^ r)⁻¹) ^ 2 :=
      mul_le_mul_of_nonneg_right ha (sq_nonneg _)
    _ = _ := (mul_pow _ _ _).symm

/-- The finite-shell Cauchy--Schwarz bridge; r can be zero. -/
theorem shell_cauchy (s : Finset Frequency) (a : Frequency → ℂ)
    (b : Frequency → ℝ) (r : ℕ) {R B : ℝ} (hR : 0 < R) (hB : 0 ≤ B)
    (hlo : ∀ k ∈ s, R ≤ weight k)
    (ha : ∑ k ∈ s, (weight k ^ r * ‖a k‖) ^ 2 ≤ B ^ 2) :
    ∑ k ∈ s, b k * ‖a k‖ ≤
      (B * (R ^ r)⁻¹) * Real.sqrt (∑ k ∈ s, (b k) ^ 2) := by
  have hA : 0 ≤ B * (R ^ r)⁻¹ := by positivity
  have hs := shell_coeff_square_bound s a r hR hlo ha
  calc
    _ ≤ Real.sqrt (∑ k ∈ s, (b k) ^ 2) * Real.sqrt (∑ k ∈ s, ‖a k‖ ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt s b (fun k => ‖a k‖)
    _ ≤ Real.sqrt (∑ k ∈ s, (b k) ^ 2) * Real.sqrt ((B * (R ^ r)⁻¹) ^ 2) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_sq hA, mul_comm]

/-- Near-resonant coefficients are controlled by the packing count,
rather than by the total number of modes on a two-dimensional shell. -/
theorem near_shell_coeff_bound (d : Direction) (s : Finset Frequency)
    (a : Frequency → ℂ) (r : ℕ) {R T B : ℝ}
    (hR : 0 < R) (hT : 0 ≤ T) (hB : 0 ≤ B)
    (hlo : ∀ k ∈ s, R ≤ weight k) (hhi : ∀ k ∈ s, weight k ≤ 2 * R)
    (hnear : ∀ k ∈ s, |symbol d k| ≤ T)
    (ha : ∑ k ∈ s, (weight k ^ r * ‖a k‖) ^ 2 ≤ B ^ 2) :
    ∑ k ∈ s, ‖a k‖ ≤
      (B * (R ^ r)⁻¹) * Real.sqrt (2 * (1 + 12 * (2 * R) * T)) := by
  have hc := symbol_ball_near_count d s (R := 2 * R) (by positivity) hT hhi hnear
  have hs := shell_cauchy s a (fun _ => 1) r hR hB hlo ha
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hc) (by positivity))

/-- Far from resonance, use one integration by parts and the improved
reciprocal-square tail instead of a uniform pointwise inverse bound. -/
theorem far_shell_coeff_bound (d : Direction) (s : Finset Frequency)
    (a : Frequency → ℂ) (r : ℕ) {R T B : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hB : 0 ≤ B)
    (hlo : ∀ k ∈ s, R ≤ weight k) (hhi : ∀ k ∈ s, weight k ≤ 2 * R)
    (hfar : ∀ k ∈ s, T ≤ |symbol d k|)
    (ha : ∑ k ∈ s, (weight k ^ r * ‖a k‖) ^ 2 ≤ B ^ 2) :
    ∑ k ∈ s, |symbol d k|⁻¹ * ‖a k‖ ≤
      (B * (R ^ r)⁻¹) * Real.sqrt (2 * ((T ^ 2)⁻¹ + 12 * (2 * R) * T⁻¹)) := by
  have hc := symbol_ball_far_tail d s (R := 2 * R) (by positivity) hT hhi hfar
  have hs := shell_cauchy s a (fun k => |symbol d k|⁻¹) r hR hB hlo ha
  simp_rw [inv_pow, sq_abs] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hc) (by positivity))

/-- Every positive power of the reciprocal has a finite ball-square
bound obtained from the original reciprocal-square bound. -/
theorem ball_reciprocal_power_square_bound (d : Direction) (s : Finset Frequency)
    (q : ℕ) {R : ℝ} (hR : 0 < R)
    (hz : ∀ k ∈ s, k ≠ 0) (hw : ∀ k ∈ s, weight k ≤ R) :
    ∑ k ∈ s, (|symbol d k|⁻¹ ^ (q + 1)) ^ 2 ≤
      ((6 * R) ^ q) ^ 2 * ((12 * R) ^ 2 *
        (2 * NavierStokes.TwoDerivative.SeparatedReciprocalSum.pSeriesConstant)) := by
  calc
    _ = ∑ k ∈ s, (|symbol d k|⁻¹ ^ q) ^ 2 * (symbol d k ^ 2)⁻¹ := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [show |symbol d k|⁻¹ ^ (q + 1) = |symbol d k|⁻¹ ^ q * |symbol d k|⁻¹ from pow_succ _ _]
      have he : (|symbol d k|⁻¹ : ℝ) ^ 2 = (symbol d k ^ 2)⁻¹ := by
        calc
          _ = |(symbol d k)⁻¹| ^ 2 := by rw [abs_inv]
          _ = ((symbol d k)⁻¹) ^ 2 := sq_abs _
          _ = _ := inv_pow _ _
      rw [mul_pow, he]
    _ ≤ ∑ k ∈ s, ((6 * R) ^ q) ^ 2 * (symbol d k ^ 2)⁻¹ := by
      apply Finset.sum_le_sum
      intro k hk
      have hrec : |symbol d k|⁻¹ ≤ 6 * R := by
        have h := (reciprocal_symbol_bound d (hz k hk)).trans
          (mul_le_mul_of_nonneg_left (hw k hk) (by norm_num : 0 ≤ (6 : ℝ)))
        simpa only [one_div, abs_inv] using h
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left₀ (by positivity)
        (pow_le_pow_left₀ (by positivity) hrec q) 2
    _ = ((6 * R) ^ q) ^ 2 * (∑ k ∈ s, (symbol d k ^ 2)⁻¹) := by
      rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (NavierStokes.TwoDerivative.TwoDerivativeBall.ball_reciprocal_sq_bound d s hR hz hw)
      (sq_nonneg _)

/-- Low shells spend radial derivatives, using the whole reciprocal power.
The order-zero Fourier moment is enough for the differentiated source. -/
theorem low_shell_coeff_bound (d : Direction) (s : Finset Frequency)
    (a : Frequency → ℂ) (q : ℕ) {R B : ℝ} (hR : 0 < R) (hB : 0 ≤ B)
    (hz : ∀ k ∈ s, k ≠ 0) (hw : ∀ k ∈ s, weight k ≤ R)
    (ha : ∑ k ∈ s, ‖a k‖ ^ 2 ≤ B ^ 2) :
    ∑ k ∈ s, |symbol d k|⁻¹ ^ (q + 1) * ‖a k‖ ≤
      B * Real.sqrt (((6 * R) ^ q) ^ 2 * ((12 * R) ^ 2 *
        (2 * NavierStokes.TwoDerivative.SeparatedReciprocalSum.pSeriesConstant))) := by
  have hc := ball_reciprocal_power_square_bound d s q hR hz hw
  calc
    _ ≤ Real.sqrt (∑ k ∈ s, (|symbol d k|⁻¹ ^ (q + 1)) ^ 2) *
        Real.sqrt (∑ k ∈ s, ‖a k‖ ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt s (fun k => |symbol d k|⁻¹ ^ (q + 1))
        (fun k => ‖a k‖)
    _ ≤ Real.sqrt (((6 * R) ^ q) ^ 2 * ((12 * R) ^ 2 *
          (2 * NavierStokes.TwoDerivative.SeparatedReciprocalSum.pSeriesConstant))) *
        Real.sqrt (B ^ 2) :=
      mul_le_mul (Real.sqrt_le_sqrt hc) (Real.sqrt_le_sqrt ha)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_sq hB, mul_comm]


/-! ## Critical scale and high-shell budgets

Use H = sqrt |M|, L = H². A high shell has R >= H and
symbol threshold T = R/H². Keeping H explicit avoids fractional
powers throughout the geometric summation.
-/

theorem near_threshold_sqrt_le (H R : ℝ) (hH : 0 < H) (hR : H ≤ R) :
    Real.sqrt (2 * (1 + 12 * (2 * R) * (R / H ^ 2))) ≤ 8 * (R / H) := by
  have hratio : 1 ≤ R / H := (le_div_iff₀ hH).mpr (by simpa using hR)
  have hs : 1 ≤ (R / H) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hratio) (show 0 ≤ R / H + 1 by linarith)]
  have he : R * (R / H ^ 2) = (R / H) ^ 2 := by
    field_simp [ne_of_gt hH]
  have hle : 2 * (1 + 12 * (2 * R) * (R / H ^ 2)) ≤ (8 * (R / H)) ^ 2 := by
    calc
      _ = 2 + 48 * (R / H) ^ 2 := by
        rw [show 12 * (2 * R) * (R / H ^ 2) = 24 * (R * (R / H ^ 2)) by ring, he]
        ring
      _ ≤ _ := by nlinarith
  exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))

theorem far_threshold_sqrt_le (H R : ℝ) (hH : 0 < H) (hR : H ≤ R) :
    Real.sqrt (2 * (((R / H ^ 2) ^ 2)⁻¹ + 12 * (2 * R) * (R / H ^ 2)⁻¹)) ≤ 8 * H := by
  have hRp : 0 < R := hH.trans_le hR
  have hT : 0 < R / H ^ 2 := by positivity
  have hinv : (R / H ^ 2)⁻¹ ≤ H := by
    rw [inv_div]
    apply (div_le_iff₀ hRp).mpr
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left hR hH.le
  have hs : ((R / H ^ 2) ^ 2)⁻¹ ≤ H ^ 2 := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr hT.le) hinv 2
  have he : R * (R / H ^ 2)⁻¹ = H ^ 2 := by
    rw [inv_div]
    field_simp [ne_of_gt hRp]
  have hle : 2 * (((R / H ^ 2) ^ 2)⁻¹ + 12 * (2 * R) * (R / H ^ 2)⁻¹) ≤ (8 * H) ^ 2 := by
    rw [show 12 * (2 * R) * (R / H ^ 2)⁻¹ = 24 * (R * (R / H ^ 2)⁻¹) by ring, he]
    nlinarith [sq_nonneg H]
  exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))

/-- The near-resonant high-shell estimate with the critical threshold. -/
theorem high_near_scaled (d : Direction) (s : Finset Frequency)
    (a : Frequency → ℂ) (r : ℕ) {H R B : ℝ}
    (hH : 0 < H) (hR : H ≤ R) (hB : 0 ≤ B)
    (hlo : ∀ k ∈ s, R ≤ weight k) (hhi : ∀ k ∈ s, weight k ≤ 2 * R)
    (hnear : ∀ k ∈ s, |symbol d k| ≤ R / H ^ 2)
    (ha : ∑ k ∈ s, (weight k ^ (r + 1) * ‖a k‖) ^ 2 ≤ B ^ 2) :
    ∑ k ∈ s, ‖a k‖ ≤ 8 * B * H⁻¹ * (R ^ r)⁻¹ := by
  have hRp := hH.trans_le hR
  have hh := near_shell_coeff_bound d s a (r + 1) hRp
    (show 0 ≤ R / H ^ 2 by positivity) hB hlo hhi hnear ha
  calc
    _ ≤ (B * (R ^ (r + 1))⁻¹) * (8 * (R / H)) :=
      hh.trans (mul_le_mul_of_nonneg_left (near_threshold_sqrt_le H R hH hR) (by positivity))
    _ = _ := by
      rw [pow_succ, mul_inv_rev]
      field_simp [ne_of_gt hH, ne_of_gt hRp]

/-- The far-resonant high-shell estimate after one radial integration. -/
theorem high_far_scaled (d : Direction) (s : Finset Frequency)
    (a : Frequency → ℂ) (r : ℕ) {H R B : ℝ}
    (hH : 0 < H) (hR : H ≤ R) (hB : 0 ≤ B)
    (hlo : ∀ k ∈ s, R ≤ weight k) (hhi : ∀ k ∈ s, weight k ≤ 2 * R)
    (hfar : ∀ k ∈ s, R / H ^ 2 ≤ |symbol d k|)
    (ha : ∑ k ∈ s, (weight k ^ r * ‖a k‖) ^ 2 ≤ B ^ 2) :
    (H ^ 2)⁻¹ * ∑ k ∈ s, |symbol d k|⁻¹ * ‖a k‖ ≤
      8 * B * H⁻¹ * (R ^ r)⁻¹ := by
  have hRp := hH.trans_le hR
  have hh := far_shell_coeff_bound d s a r hRp
    (show 0 < R / H ^ 2 by positivity) hB hlo hhi hfar ha
  calc
    _ ≤ (H ^ 2)⁻¹ * ((B * (R ^ r)⁻¹) * (8 * H)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hh.trans (mul_le_mul_of_nonneg_left (far_threshold_sqrt_le H R hH hR) (by positivity))
    _ = _ := by
      field_simp [ne_of_gt hH]

theorem high_radius_pow_inv_le (H : ℝ) (hH : 0 < H) (j r : ℕ)
    (hr : 1 ≤ r) :
    ((H * (2 : ℝ) ^ j) ^ r)⁻¹ ≤ (H ^ r)⁻¹ * (1 / 2 : ℝ) ^ j := by
  have hh : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j := by positivity
  have hu : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hp : ((1 / 2 : ℝ) ^ j) ^ r ≤ (1 / 2 : ℝ) ^ j := by
    calc
      _ ≤ ((1 / 2 : ℝ) ^ j) ^ 1 := pow_le_pow_of_le_one hh hu hr
      _ = _ := pow_one _
  have he : ((2 : ℝ) ^ j)⁻¹ = (1 / 2 : ℝ) ^ j := by
    rw [← inv_pow, one_div]
  calc
    _ = (H ^ r)⁻¹ * (((2 : ℝ) ^ j)⁻¹) ^ r := by
      rw [mul_pow, mul_inv_rev, inv_pow]
      ring
    _ ≤ _ := by
      rw [he]
      exact mul_le_mul_of_nonneg_left hp (by positivity)

/-- With the high-shell index r=2p-1, one geometric half per shell suffices. -/
theorem high_shell_geometric (H B : ℝ) (hH : 0 < H) (hB : 0 ≤ B)
    (j r : ℕ) (hr : 1 ≤ r) :
    8 * B * H⁻¹ * ((H * (2 : ℝ) ^ j) ^ r)⁻¹ ≤
      (8 * B * (H ^ (r + 1))⁻¹) * (1 / 2 : ℝ) ^ j := by
  calc
    _ ≤ 8 * B * H⁻¹ * ((H ^ r)⁻¹ * (1 / 2 : ℝ) ^ j) :=
      mul_le_mul_of_nonneg_left (high_radius_pow_inv_le H hH j r hr) (by positivity)
    _ = _ := by rw [pow_succ, mul_inv_rev]; ring

theorem geometric_half_range_le_two (n : ℕ) :
    ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j ≤ 2 := by
  have h : ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j =
      2 - 2 * (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h]
  have hn : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
  linarith

/-- Finite sums of high-shell majorants are bounded independently
of the number of shells. The r=2p-1 case yields H^(-2p). -/
theorem high_shell_sum_le (H B : ℝ) (hH : 0 < H) (hB : 0 ≤ B)
    (r n : ℕ) (hr : 1 ≤ r) :
    ∑ j ∈ Finset.range n, 8 * B * H⁻¹ * ((H * (2 : ℝ) ^ j) ^ r)⁻¹ ≤
      16 * B * (H ^ (r + 1))⁻¹ := by
  calc
    _ ≤ ∑ j ∈ Finset.range n, (8 * B * (H ^ (r + 1))⁻¹) * (1 / 2 : ℝ) ^ j :=
      Finset.sum_le_sum (fun j _ => high_shell_geometric H B hH hB j r hr)
    _ = (8 * B * (H ^ (r + 1))⁻¹) * ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (8 * B * (H ^ (r + 1))⁻¹) * 2 :=
      mul_le_mul_of_nonneg_left (geometric_half_range_le_two n) (by positivity)
    _ = _ := by ring


/-! ## Actual one-dimensional oscillatory integrals

The parameter c is the complex phase slope, in applications
c = omega * (M : ℂ) * (symbol d k : ℂ).
The integrations are genuine Bochner interval integrals.
-/

section Oscillatory

open Set MeasureTheory
open scoped Interval ContDiff

noncomputable def oscKernel (c : ℂ) (t : ℝ) : ℂ :=
  Complex.exp ((t : ℂ) * c)

noncomputable def oscIntegral (a b : ℝ) (c : ℂ) (g : ℝ → ℂ) : ℂ :=
  ∫ t in a..b, g t * oscKernel c t

theorem oscKernel_continuous (c : ℂ) : Continuous (oscKernel c) :=
  Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)

theorem oscKernel_hasDerivAt (c : ℂ) (t : ℝ) :
    HasDerivAt (oscKernel c) (oscKernel c t * c) t := by
  let L : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight c
  have h := ((Complex.hasStrictFDerivAt_exp_real (L t)).hasFDerivAt.comp t L.hasFDerivAt).hasDerivAt
  have he : (Complex.exp ∘ (L : ℝ → ℂ)) = oscKernel c := by
    funext x
    simp [L, oscKernel, Complex.real_smul, mul_comm]
  rw [he] at h
  simpa [oscKernel, L, Complex.real_smul, mul_comm] using h

theorem oscKernel_norm (c : ℂ) (hc : c.re = 0) (t : ℝ) :
    ‖oscKernel c t‖ = 1 := by
  rw [oscKernel, Complex.norm_exp]
  simp [Complex.mul_re, hc]

theorem oscIntegral_ibp_once {a b : ℝ} {c : ℂ} {g g' : ℝ → ℂ}
    (hc : c ≠ 0) (hg : ∀ t, HasDerivAt g (g' t) t)
    (hg' : Continuous g') (ha : g a = 0) (hb : g b = 0) :
    oscIntegral a b c g = -c⁻¹ * oscIntegral a b c g' := by
  have hg0 : Continuous g :=
    continuous_iff_continuousAt.mpr (fun t => (hg t).continuousAt)
  have hk := oscKernel_continuous c
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => (hg t).mul (oscKernel_hasDerivAt c t))
    (((hg'.mul hk).add (hg0.mul (hk.mul continuous_const))).intervalIntegrable a b)
  simp only [Pi.mul_apply, ha, hb, zero_mul, sub_zero] at hFTC
  have hi1 : IntervalIntegrable (fun t => g' t * oscKernel c t) volume a b :=
    (hg'.mul hk).intervalIntegrable a b
  have hi2 : IntervalIntegrable (fun t => g t * (oscKernel c t * c)) volume a b :=
    (hg0.mul (hk.mul continuous_const)).intervalIntegrable a b
  rw [intervalIntegral.integral_add hi1 hi2] at hFTC
  have he : (fun t => g t * (oscKernel c t * c)) =
      fun t => c * (g t * oscKernel c t) := by
    funext t
    ring
  rw [he, intervalIntegral.integral_const_mul] at hFTC
  change oscIntegral a b c g' + c * oscIntegral a b c g = 0 at hFTC
  have hsum : c * oscIntegral a b c g = -oscIntegral a b c g' :=
    calc
      _ = (oscIntegral a b c g' + c * oscIntegral a b c g) - oscIntegral a b c g' := by ring
      _ = _ := by rw [hFTC, zero_sub]
  calc
    oscIntegral a b c g = c⁻¹ * (c * oscIntegral a b c g) := by
      rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    _ = _ := by rw [hsum, mul_neg, neg_mul]

noncomputable def lineJet (g : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => g
  | n + 1 => deriv (lineJet g n)

theorem lineJet_smooth {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (n : ℕ) :
    ContDiff ℝ ∞ (lineJet g n) := by
  induction n with
  | zero => exact hg
  | succ n ih =>
    exact (contDiff_infty_iff_deriv.mp ih).2

/-- The exact repeated identity. The boundary premise is explicit, and
will be discharged for the actual Fourier coefficient curves. -/
theorem oscIntegral_ibp {a b : ℝ} {c : ℂ} {g : ℝ → ℂ}
    (hc : c ≠ 0) (hg : ContDiff ℝ ∞ g) (q : ℕ)
    (hboundary : ∀ j < q, lineJet g j a = 0 ∧ lineJet g j b = 0) :
    oscIntegral a b c g = (-c⁻¹) ^ q * oscIntegral a b c (lineJet g q) := by
  induction q with
  | zero => simp [lineJet]
  | succ q ih =>
    have hprev := ih (fun j hj => hboundary j (Nat.lt_trans hj (Nat.lt_succ_self q)))
    have hsm := lineJet_smooth hg q
    have hb := hboundary q (Nat.lt_succ_self q)
    have hs := oscIntegral_ibp_once hc
      (fun t => (hsm.differentiable (by simp) t).hasDerivAt)
      ((contDiff_infty_iff_deriv.mp hsm).2.continuous) hb.1 hb.2
    change oscIntegral a b c (lineJet g q) =
      -c⁻¹ * oscIntegral a b c (lineJet g (q + 1)) at hs
    rw [hprev, hs, pow_succ, mul_assoc]

theorem oscIntegral_norm_le_integral_norm {a b : ℝ} (hab : a ≤ b)
    (c : ℂ) (hc : c.re = 0) (g : ℝ → ℂ) :
    ‖oscIntegral a b c g‖ ≤ ∫ t in a..b, ‖g t‖ := by
  unfold oscIntegral
  have h := intervalIntegral.norm_integral_le_integral_norm
    (μ := volume) (f := fun t => g t * oscKernel c t) hab
  simpa only [norm_mul, oscKernel_norm c hc, mul_one] using h

/-- Frequency modes along a translated torus line split into a fixed
unit-modulus phase and a one-dimensional oscillatory kernel. -/
theorem mode_translate_direction (d : Direction) (k : Frequency)
    (Y : Plane) (t : ℝ) :
    mode k (Y + t • vector d) =
      mode k Y * oscKernel (omega * (symbol d k : ℂ)) t := by
  have hs : phase k (vector d) = omega * (symbol d k : ℂ) := by
    rw [phase_formula, symbol_formula]
    push_cast
    rfl
  unfold mode oscKernel
  rw [map_add, map_smul, Complex.exp_add, hs, Complex.real_smul]

theorem oscillatory_slope_re_zero (d : Direction) (k : Frequency) (M : ℝ) :
    (omega * (M : ℂ) * (symbol d k : ℂ)).re = 0 := by
  simp [omega, Complex.mul_re, Complex.mul_im]

theorem oscillatory_slope_ne_zero (d : Direction) (k : Frequency) (M : ℝ)
    (hk : k ≠ 0) (hM : M ≠ 0) :
    omega * (M : ℂ) * (symbol d k : ℂ) ≠ 0 :=
  mul_ne_zero (mul_ne_zero omega_ne_zero (Complex.ofReal_ne_zero.mpr hM))
    (Complex.ofReal_ne_zero.mpr (symbol_ne_zero d hk))

end Oscillatory


/-! ## Actual coefficient curves, boundary terms and finite sums -/

section CoefficientCurves

open Set MeasureTheory
open scoped ContDiff Interval
open NavierStokes

theorem parameterJet_supported {a b : ℝ} {f : ParametricTorusInverse.Source}
    (hs : RadialAlias.RadiallySupported a b f) (q : ℕ) :
    RadialAlias.RadiallySupported a b (ParametricTorusInverse.parameterJet q f) := by
  induction q with
  | zero => exact hs
  | succ q ih =>
    rw [ParametricTorusInverse.parameterJet, Function.iterate_succ_apply']
    exact RadialAlias.radialSupport_slowDeriv ih

theorem coefficient_curve_supported {a b : ℝ} {f : ParametricTorusInverse.Source}
    (hs : RadialAlias.RadiallySupported a b f) (k : Frequency) :
    Function.support (fun t => ParametricTorusInverse.coefficient f t k) ⊆ Icc a b := by
  intro t ht
  by_contra hout
  have hz (Y : Plane) : f (t, Y) = 0 := by
    by_contra hn
    exact hout (hs hn)
  have he : ParametricTorusInverse.coefficient f t k = 0 := by
    simp [ParametricTorusInverse.coefficient, ParametricTorusInverse.slice,
      SmoothFourierData.coefficient_eq_doubleIntegral, hz]
  exact ht he

theorem lineJet_coefficient {f : ParametricTorusInverse.Source}
    (hf : ContDiff ℝ ∞ f) (k : Frequency) (q : ℕ) :
    lineJet (fun t => ParametricTorusInverse.coefficient f t k) q =
      fun t => ParametricTorusInverse.coefficient (ParametricTorusInverse.parameterJet q f) t k := by
  induction q with
  | zero => rfl
  | succ q ih =>
    change deriv (lineJet (fun t => ParametricTorusInverse.coefficient f t k) q) =
      fun t => ParametricTorusInverse.coefficient (ParametricTorusInverse.parameterJet (q + 1) f) t k
    have hstep : ParametricTorusInverse.parameterJet (q + 1) f =
        ParametricTorusInverse.parameterPartial (ParametricTorusInverse.parameterJet q f) :=
      Function.iterate_succ_apply' ParametricTorusInverse.parameterPartial q f
    rw [ih, hstep]
    funext t
    exact (ParametricTorusInverse.coefficient_hasDerivAt
      (ParametricTorusInverse.parameterJet_smooth hf q) k t).deriv

theorem coefficient_curve_boundary {a b : ℝ} {f : ParametricTorusInverse.Source}
    (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f)
    (k : Frequency) (q : ℕ) :
    lineJet (fun t => ParametricTorusInverse.coefficient f t k) q a = 0 ∧
    lineJet (fun t => ParametricTorusInverse.coefficient f t k) q b = 0 := by
  rw [lineJet_coefficient hf k q]
  exact RadialAlias.endpoint_zero_of_support
    (ParametricTorusInverse.coefficient_smooth
      (ParametricTorusInverse.parameterJet_smooth hf q) k).continuous
    (coefficient_curve_supported (parameterJet_supported hs q) k)

theorem coefficient_oscIntegral_ibp (d : Direction) (k : Frequency) (M : ℝ)
    {a b : ℝ} {f : ParametricTorusInverse.Source}
    (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f)
    (hk : k ≠ 0) (hM : M ≠ 0) (q : ℕ) :
    oscIntegral a b (omega * (M : ℂ) * (symbol d k : ℂ))
        (fun t => ParametricTorusInverse.coefficient f t k) =
      (-(omega * (M : ℂ) * (symbol d k : ℂ))⁻¹) ^ q *
        oscIntegral a b (omega * (M : ℂ) * (symbol d k : ℂ))
          (fun t => ParametricTorusInverse.coefficient (ParametricTorusInverse.parameterJet q f) t k) := by
  have h := oscIntegral_ibp (oscillatory_slope_ne_zero d k M hk hM)
    (ParametricTorusInverse.coefficient_smooth hf k) q
    (fun j _ => coefficient_curve_boundary hf hs k j)
  rw [lineJet_coefficient hf k q] at h
  exact h

theorem oscillatory_slope_inv_norm (d : Direction) (k : Frequency) (M : ℝ) :
    ‖(omega * (M : ℂ) * (symbol d k : ℂ))⁻¹‖ =
      ‖omega⁻¹‖ * |M|⁻¹ * |symbol d k|⁻¹ := by
  simp only [mul_inv_rev, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
  ring

/-- Exact coefficient-level estimate, using the actual differentiated
source and retaining the normalization of the Fourier character. -/
theorem coefficient_oscIntegral_norm_le (d : Direction) (k : Frequency) (M : ℝ)
    {a b : ℝ} (hab : a ≤ b) {f : ParametricTorusInverse.Source}
    (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f)
    (hk : k ≠ 0) (hM : M ≠ 0) (q : ℕ) :
    ‖oscIntegral a b (omega * (M : ℂ) * (symbol d k : ℂ))
        (fun t => ParametricTorusInverse.coefficient f t k)‖ ≤
      (‖omega⁻¹‖ * |M|⁻¹ * |symbol d k|⁻¹) ^ q *
        ∫ t in a..b, ‖ParametricTorusInverse.coefficient
          (ParametricTorusInverse.parameterJet q f) t k‖ := by
  rw [coefficient_oscIntegral_ibp d k M hf hs hk hM q,
    norm_mul, norm_pow, norm_neg, oscillatory_slope_inv_norm]
  apply mul_le_mul_of_nonneg_left
    (oscIntegral_norm_le_integral_norm hab _ (oscillatory_slope_re_zero d k M) _) (by positivity)

/-- Transfer a pointwise finite weighted sum bound to the sum of the
corresponding actual radial integrals, preserving the radial length. -/
theorem finite_weighted_integral_norm_le {a b C : ℝ} (hab : a ≤ b)
    (s : Finset Frequency) (v : Frequency → ℝ) (g : Frequency → ℝ → ℂ)
    (hg : ∀ k ∈ s, Continuous (g k))
    (hbound : ∀ t ∈ Icc a b, ∑ k ∈ s, v k * ‖g k t‖ ≤ C) :
    ∑ k ∈ s, v k * (∫ t in a..b, ‖g k t‖) ≤ C * (b - a) := by
  have hi (k : Frequency) (hk : k ∈ s) :
      IntervalIntegrable (fun t => v k * ‖g k t‖) volume a b :=
    (continuous_const.mul (hg k hk).norm).intervalIntegrable a b
  have hsum := intervalIntegral.integral_finsetSum (s := s) hi
  have hcont : Continuous (fun t => ∑ k ∈ s, v k * ‖g k t‖) :=
    continuous_finsetSum s (fun k hk => continuous_const.mul (hg k hk).norm)
  calc
    _ = ∑ k ∈ s, ∫ t in a..b, v k * ‖g k t‖ := by
      apply Finset.sum_congr rfl
      intro k hk
      exact (intervalIntegral.integral_const_mul (v k) (fun t => ‖g k t‖)).symm
    _ = ∫ t in a..b, ∑ k ∈ s, v k * ‖g k t‖ := hsum.symm
    _ ≤ ∫ _ in a..b, C := intervalIntegral.integral_mono_on hab
      (hcont.intervalIntegrable a b) (continuous_const.intervalIntegrable a b) hbound
    _ = _ := by simp [smul_eq_mul, mul_comm]

/-- The finite sum of actual oscillatory coefficient integrals obeys any
pointwise bound on the weighted differentiated Fourier coefficients. -/
theorem finite_coefficient_oscIntegral_norm_le (d : Direction) (M : ℝ)
    {a b C : ℝ} (hab : a ≤ b) {f : ParametricTorusInverse.Source}
    (hf : ContDiff ℝ ∞ f) (hs : RadialAlias.RadiallySupported a b f)
    (hM : M ≠ 0) (s : Finset Frequency) (hz : ∀ k ∈ s, k ≠ 0) (q : ℕ)
    (hbound : ∀ t ∈ Icc a b,
      ∑ k ∈ s, (|symbol d k|⁻¹) ^ q *
        ‖ParametricTorusInverse.coefficient (ParametricTorusInverse.parameterJet q f) t k‖ ≤ C) :
    ∑ k ∈ s, ‖oscIntegral a b (omega * (M : ℂ) * (symbol d k : ℂ))
      (fun t => ParametricTorusInverse.coefficient f t k)‖ ≤
      (‖omega⁻¹‖ * |M|⁻¹) ^ q * (C * (b - a)) := by
  let g : Frequency → ℝ → ℂ := fun k t =>
    ParametricTorusInverse.coefficient (ParametricTorusInverse.parameterJet q f) t k
  have hg (k : Frequency) (_ : k ∈ s) : Continuous (g k) :=
    (ParametricTorusInverse.coefficient_smooth
      (ParametricTorusInverse.parameterJet_smooth hf q) k).continuous
  have h := finite_weighted_integral_norm_le hab s (fun k => (|symbol d k|⁻¹) ^ q) g hg hbound
  calc
    _ ≤ ∑ k ∈ s, (‖omega⁻¹‖ * |M|⁻¹ * |symbol d k|⁻¹) ^ q *
        (∫ t in a..b, ‖g k t‖) :=
      Finset.sum_le_sum (fun k hk => coefficient_oscIntegral_norm_le d k M hab hf hs (hz k hk) hM q)
    _ = (‖omega⁻¹‖ * |M|⁻¹) ^ q *
        ∑ k ∈ s, (|symbol d k|⁻¹) ^ q * (∫ t in a..b, ‖g k t‖) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

end CoefficientCurves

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

#print axioms ProofAudit.EndpointOscillatory.shell_coeff_square_bound
#print axioms ProofAudit.EndpointOscillatory.shell_cauchy
#print axioms ProofAudit.EndpointOscillatory.near_shell_coeff_bound
#print axioms ProofAudit.EndpointOscillatory.far_shell_coeff_bound
#print axioms ProofAudit.EndpointOscillatory.ball_reciprocal_power_square_bound
#print axioms ProofAudit.EndpointOscillatory.low_shell_coeff_bound

#print axioms ProofAudit.EndpointOscillatory.near_threshold_sqrt_le
#print axioms ProofAudit.EndpointOscillatory.far_threshold_sqrt_le
#print axioms ProofAudit.EndpointOscillatory.high_near_scaled
#print axioms ProofAudit.EndpointOscillatory.high_far_scaled
#print axioms ProofAudit.EndpointOscillatory.high_radius_pow_inv_le
#print axioms ProofAudit.EndpointOscillatory.high_shell_geometric
#print axioms ProofAudit.EndpointOscillatory.geometric_half_range_le_two
#print axioms ProofAudit.EndpointOscillatory.high_shell_sum_le

#print axioms ProofAudit.EndpointOscillatory.oscKernel_continuous
#print axioms ProofAudit.EndpointOscillatory.oscKernel_hasDerivAt
#print axioms ProofAudit.EndpointOscillatory.oscKernel_norm
#print axioms ProofAudit.EndpointOscillatory.oscIntegral_ibp_once
#print axioms ProofAudit.EndpointOscillatory.lineJet_smooth
#print axioms ProofAudit.EndpointOscillatory.oscIntegral_ibp
#print axioms ProofAudit.EndpointOscillatory.oscIntegral_norm_le_integral_norm
#print axioms ProofAudit.EndpointOscillatory.mode_translate_direction
#print axioms ProofAudit.EndpointOscillatory.oscillatory_slope_re_zero
#print axioms ProofAudit.EndpointOscillatory.oscillatory_slope_ne_zero

#print axioms ProofAudit.EndpointOscillatory.parameterJet_supported
#print axioms ProofAudit.EndpointOscillatory.coefficient_curve_supported
#print axioms ProofAudit.EndpointOscillatory.lineJet_coefficient
#print axioms ProofAudit.EndpointOscillatory.coefficient_curve_boundary
#print axioms ProofAudit.EndpointOscillatory.coefficient_oscIntegral_ibp
#print axioms ProofAudit.EndpointOscillatory.oscillatory_slope_inv_norm
#print axioms ProofAudit.EndpointOscillatory.coefficient_oscIntegral_norm_le
#print axioms ProofAudit.EndpointOscillatory.finite_weighted_integral_norm_le
#print axioms ProofAudit.EndpointOscillatory.finite_coefficient_oscIntegral_norm_le
