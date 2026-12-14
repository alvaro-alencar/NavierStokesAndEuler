import Std

namespace Endpoint

theorem critical (d r : Nat) (hr : 1 ≤ r) :
    2*r + d = 2*(d-1) ↔ d = 2*r+2 := by omega

theorem firstPair (d r : Nat) (hr : 1 ≤ r) (h : 2*r+d = 2*(d-1)) :
    4 ≤ d ∧ (d = 4 ↔ r = 1) := by omega

theorem balance (R d r : Nat) (h : d = 2*r+2) :
    R^d = R^r * R^r * R^2 := by
  rw [← Nat.pow_add, ← Nat.pow_add, show d = r+r+2 by omega]

theorem windows (m n t d : Nat) :
    m + 12*t ≤ (d-1)*n ∨
    ((d-1)*n < m+12*t ∧ m < (d-1)*n+12*t) ∨
    (d-1)*n+12*t ≤ m := by omega

theorem early (m n t d : Nat) (hn : n ≤ 2^t)
    (h : m + 12*t ≤ (d-1)*n) :
    2^m * n^12 ≤ (2^n)^(d-1) := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 12))
  rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm t, Nat.mul_comm n]
  exact Nat.pow_le_pow_right (by decide) h

theorem late (m n t d : Nat) (hn : n ≤ 2^t)
    (h : (d-1)*n + 12*t ≤ m) :
    (2^n)^(d-1) * n^12 ≤ 2^m := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 12))
  rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm t, Nat.mul_comm n]
  exact Nat.pow_le_pow_right (by decide) h

theorem minorGap {d : Nat} (k l : Fin d → Int) (i j : Fin d)
    (h : k i*l j ≠ k j*l i) :
    1 ≤ (k i*l j - k j*l i)^2 := by
  have aux (z : Int) (hz : z ≠ 0) : 1 ≤ z^2 := by
    rcases (show z ≥ 1 ∨ -z ≥ 1 by omega) with hp | hp
    · have := Int.mul_le_mul_of_nonneg_right hp (show 0 ≤ z by omega)
      grind
    · have := Int.mul_le_mul_of_nonneg_right hp (show 0 ≤ -z by omega)
      simp only [Int.neg_mul_neg, Int.one_mul] at this
      grind
  exact aux _ (by omega)

theorem lagrange (a b c d : Int) :
    (a*d-b*c)^2 + (a*c+b*d)^2 = (a^2+b^2)*(c^2+d^2) := by grind

theorem schurPair (a b q : Int) (hq : 0 ≤ q) :
    2*a*b*q ≤ (a^2+b^2)*q := by
  apply Int.mul_le_mul_of_nonneg_right _ hq
  have : 0 ≤ (a-b)*(a-b) := by
    by_cases h : 0 ≤ a-b
    · exact Int.mul_nonneg h h
    · have hn : 0 ≤ -(a-b) := by omega
      simpa only [Int.neg_mul_neg] using Int.mul_nonneg hn hn
  grind

#print axioms critical
#print axioms firstPair
#print axioms balance
#print axioms windows
#print axioms early
#print axioms late
#print axioms minorGap
#print axioms lagrange
#print axioms schurPair

-- Columns of the two-row integer matrix, in any order.
abbrev Col := Int × Int
def xx : List Col → Int
  | [] => 0
  | p :: s => p.1^2 + xx s
def yy : List Col → Int
  | [] => 0
  | p :: s => p.2^2 + yy s
def xy : List Col → Int
  | [] => 0
  | p :: s => p.1*p.2 + xy s
def det (p q : Col) := p.1*q.2 - p.2*q.1
def crossSum (p : Col) : List Col → Int
  | [] => 0
  | q :: s => det p q ^ 2 + crossSum p s
def gram (s : List Col) := xx s * yy s - xy s ^ 2

theorem expandCross (p : Col) (s : List Col) :
    crossSum p s = p.1^2 * yy s + p.2^2 * xx s - 2*p.1*p.2*xy s := by
  induction s with
  | nil => simp [crossSum, xx, yy, xy]
  | cons q s ih =>
    simp only [crossSum, xx, yy, xy, ih, det]
    grind

theorem gramStep (p : Col) (s : List Col) :
    gram (p :: s) = gram s + crossSum p s := by
  rw [expandCross]
  simp only [gram, xx, yy, xy]
  grind

theorem crossPos (p : Col) (s : List Col) : 0 ≤ crossSum p s := by
  induction s with
  | nil => exact Int.le_refl 0
  | cons q s ih =>
    rw [crossSum]
    have aux (z : Int) : 0 ≤ z^2 := by
      rcases (show z ≥ 0 ∨ -z ≥ 0 by omega) with h | h <;>
        have := Int.mul_nonneg h h <;> grind
    exact Int.add_nonneg (aux _) ih

theorem gramPos (s : List Col) : 0 ≤ gram s := by
  induction s with
  | nil => simp [gram, xx, yy, xy]
  | cons p s ih =>
    rw [gramStep]
    exact Int.add_nonneg ih (crossPos _ _)

theorem gramGap (p q : Col) (s : List Col) (h : det p q ≠ 0) :
    1 ≤ gram (p :: q :: s) := by
  rw [gramStep, crossSum]
  have hp := gramPos (q :: s)
  have hc := crossPos p s
  have hd : 1 ≤ det p q ^ 2 := by
    rcases (show det p q ≥ 1 ∨ -(det p q) ≥ 1 by omega) with h1 | h1
    · have := Int.mul_le_mul_of_nonneg_right h1 (show 0 ≤ det p q by omega)
      grind
    · have := Int.mul_le_mul_of_nonneg_right h1 (show 0 ≤ -(det p q) by omega)
      grind
  omega

#print axioms expandCross
#print axioms gramStep
#print axioms crossPos
#print axioms gramPos
#print axioms gramGap

theorem invariance {s t : List Col} (h : s.Perm t) :
    xx s = xx t ∧ yy s = yy t ∧ xy s = xy t := by
  induction h with
  | nil => simp
  | cons p h ih => simp only [xx, yy, xy, ih.1, ih.2.1, ih.2.2, and_self]
  | swap p q s => simp only [xx, yy, xy]; omega
  | trans h1 h2 ih1 ih2 => omega

theorem gapAnyOrder (s t : List Col) (p q : Col)
    (hp : s.Perm (p :: q :: t)) (hd : det p q ≠ 0) :
    1 ≤ xx s * yy s - xy s ^ 2 := by
  obtain ⟨hx,hy,hxy⟩ := invariance hp
  rw [hx,hy,hxy]
  exact gramGap p q t hd

#print axioms invariance
#print axioms gapAnyOrder
end Endpoint
