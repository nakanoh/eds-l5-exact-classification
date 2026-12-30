module
public import Model

/-!
A sum of squares at odd indices, derived from the elliptic net relator.
The identities use no cancellation of sequence terms.
-/
@[expose] public section
namespace EDS

private theorem step (t i : ℤ) :
    W t (i+2)*W t (i-2) = W t (i+1)*W t (i-1) + W t i^2 := by
  have h := (W_eds t).1 i 2 1
  norm_num [IsEllipticNet.rel, W_one, W_two, W_three] at h
  linear_combination h

private theorem step5 (t i : ℤ) :
    W t (i+3)*W t (i-2) + W t (i-1)*W t (i+2) + (t-1)*W t i*W t (i+1) = 0 := by
  have hn : IsEllipticNet (W t) := IsEllipticNet.normEDS 1 (-1) (t-1)
  have h := hn i 2 1 1
  unfold IsEllipticNet.rel at h
  rw [show i + 2 + 1 = i + 3 by ring, show i + 1 + 1 = i + 2 by ring] at h
  norm_num [W_one, W_two, W_three, W_four] at h
  linear_combination h

private theorem squares (t a b c d e f : ℤ) (h₁ : e*a = d*b + c^2)
    (h₂ : d*f = c*a + b^2) (h₃ : e*f + a*d + (t-1)*b*c = 0) :
    (d*b^3-a*c^3)^2 + t * ((b^2*c*e - a*c*d^2)*(a^2*b*d - f*b*c^2)) =
    ((a*d)^2-(b*c)^2)^2 + (2*(a*d)*(b*c)+(t-1)*(b*c)^2)^2 +
      (t-1)*(b*c)^4 := by
  have hi : (a*d)^2 + a*c^3 + d*b^3 + (b*c)^2 + t*(a*d)*(b*c) = 0 := by
    linear_combination a*d*h₃ - d*f*h₁ - (b*d+c^2)*h₂
  linear_combination (-(a*d)^2 + a*c^3 + b^3*d - (b*c)^2)*hi +
    t*b*c*(a*d*b^2*h₁ + a*d*c^2*h₂ - b^2*c^2*h₃)

theorem odd_bound (t m : ℤ) (ht : 4 ≤ t) :
    0 ≤ W t (2*m+1)^2 + t * (W t (2*m+2) * W t (2*m)) := by
  have h := step t (m+1)
  rw [show m+1+2=m+3 by ring, show m+1-2=m-1 by ring,
    show m+1+1=m+2 by ring, add_sub_cancel_right] at h
  have h' := W_even t (m+1)
  rw [show 2*(m+1) = 2*m+2 by ring, add_sub_cancel_right,
    show m+1+2=m+3 by ring, show m+1-2=m-1 by ring, show m+1+1=m+2 by ring] at h'
  rw [W_odd, h', W_even, squares t _ _ _ _ _ _ h (step t m) (step5 t m)]
  have : 0 ≤ t - 1 := by omega
  positivity

end EDS
