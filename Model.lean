module
public import Mathlib.NumberTheory.EllipticDivisibilitySequence
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-! The integer sequence and the positive-index predicate of the fixed source. -/
@[expose] public section
namespace EDS

def W (t : ℤ) : ℤ → ℤ := normEDS 1 (-1) (t - 1)

def Has (t : ℤ) (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ W t n ∧
    ∀ k : ℕ, 1 ≤ k → k < n → ¬ ((p : ℤ) ∣ W t k)

def Exceptional (t : ℤ) : Prop :=
  ∃ h : ℕ, 5 ≤ h ∧ Odd h ∧ 3*t = (2 : ℤ)^h + 1

theorem W_eds (t : ℤ) : IsEllipticDvdSequence (W t) :=
  IsEllipticDvdSequence.normEDS ..

theorem W_one (t : ℤ) : W t 1 = 1 := normEDS_one ..
theorem W_two (t : ℤ) : W t 2 = 1 := normEDS_two ..
theorem W_three (t : ℤ) : W t 3 = -1 := normEDS_three ..
theorem W_four (t : ℤ) : W t 4 = t - 1 := by simp [W]

theorem W_even (t m : ℤ) : W t (2*m) =
    W t (m-1)^2 * W t m * W t (m+2) - W t (m-2) * W t m * W t (m+1)^2 := by
  simpa only [W, mul_one] using normEDS_even (1 : ℤ) (-1) (t-1) m

theorem W_odd (t m : ℤ) : W t (2*m+1) =
    W t (m+2) * W t m ^ 3 - W t (m-1) * W t (m+1) ^ 3 :=
  normEDS_odd ..

theorem W_five (t : ℤ) : W t 5 = t := by
  have h := W_odd t 2
  norm_num [W_one, W_two, W_three, W_four] at h
  exact h

theorem W_six (t : ℤ) : W t 6 = t^2 - 3*t + 1 := by
  have h := W_even t 3
  norm_num [W_one, W_two, W_three, W_four, W_five] at h
  rw [h]
  ring

theorem W_eight (t : ℤ) : W t 8 = -(t-1)*(3*t-1) := by
  have h := W_even t 4
  norm_num [W_two, W_three, W_four, W_five, W_six] at h
  rw [h]
  ring

end EDS
