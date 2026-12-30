module
public import Model
public import Mathlib.Data.Int.ModEq

/-! The integral quotient at a double index. -/
@[expose] public section
namespace EDS

def Qd (t m : ℤ) : ℤ :=
  W t (m-1)^2 * W t (m+2) - W t (m-2)*W t (m+1)^2

theorem double_eq (t m : ℤ) : W t (2*m) = W t m * Qd t m := by
  rw [W_even, Qd]
  ring

end EDS
