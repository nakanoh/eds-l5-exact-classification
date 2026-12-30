module
public import OddBound

/-! Strict growth in both odd residue classes modulo four. -/
@[expose] public section
namespace EDS

private theorem odd_product (t m : ℤ) (ht : 4 ≤ t)
    (hne : W t (2*m+1) ≠ 0) :
    W t (2*m+1)^2 < W t (2*m+1+4) * W t (2*m+1-4) := by
  have hw := (W_eds t).1 (2*m+1) 4 1
  simp only [IsEllipticNet.rel, add_zero, W_one, mul_one, W_four,
    show (4 : ℤ)+1 = 5 by decide, show (4 : ℤ)-1 = 3 by decide,
    W_five, W_three, show 2*m+1+1 = 2*m+2 by ring, add_sub_cancel_right] at hw
  have h₁ := mul_nonneg (sq_nonneg (t-1)) (odd_bound t m ht)
  have h₂ := mul_pos (show 0 < t-1 by omega) (sq_pos_of_ne_zero hne)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ t by omega)
  linear_combination -t * hw + h₁ + h₂

private theorem next_larger {x y z : ℤ} (h : z^2 < x*y) (hy : y.natAbs ≤ z.natAbs) :
    z.natAbs < x.natAbs := by
  rw [sq] at h
  have h₀ := mul_self_nonneg z
  have h₁ : (z*z).natAbs < (x*y).natAbs := by omega
  rw [Int.natAbs_mul, Int.natAbs_mul] at h₁
  exact lt_of_not_ge fun hx => (not_le_of_gt h₁) (Nat.mul_le_mul hx hy)

private theorem odd_induction (t : ℤ) (ht : 4 ≤ t) (m : ℕ) :
    0 < (W t (2*(m : ℤ)+1)).natAbs ∧
    (W t (2*(m : ℤ)+1-4)).natAbs ≤ (W t (2*(m : ℤ)+1)).natAbs := by
  have hneg (i : ℤ) : W t (-i) = -W t i := normEDS_neg ..
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm : m < 2
    · interval_cases m <;> norm_num [W_one, W_three, hneg]
    obtain ⟨hp, hle⟩ := ih (m-2) (by omega)
    have hlt := next_larger (odd_product t (↑(m-2 : ℕ)) ht (by omega)) hle
    rw [show 2*(m : ℤ)+1-4 = 2*↑(m-2 : ℕ)+1 by omega]
    rw [show 2*↑(m-2 : ℕ)+1+4 = 2*(m : ℤ)+1 by omega] at hlt
    exact ⟨hp.trans hlt, hlt.le⟩

theorem odd_strict (t : ℤ) (ht : 4 ≤ t) (m : ℕ) :
    (W t (2*(m : ℤ)+1)).natAbs < (W t (2*(m : ℤ)+1+4)).natAbs := by
  obtain ⟨hp, hle⟩ := odd_induction t ht m
  exact next_larger (odd_product t m ht (by omega)) hle

theorem odd_large (t : ℤ) (ht : 4 ≤ t) (n : ℕ) (hn : 5 ≤ n) (ho : Odd n) :
    1 < (W t n).natAbs := by
  obtain ⟨k, rfl⟩ := ho
  obtain ⟨hp, _⟩ := odd_induction t ht (k-2)
  have hlt := odd_strict t ht (k-2)
  rw [show (↑(2*k+1 : ℕ) : ℤ) = 2*↑(k-2 : ℕ)+1+4 by omega]
  omega

end EDS
