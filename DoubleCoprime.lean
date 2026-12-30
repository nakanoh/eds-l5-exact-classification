module
public import Nonzero
public import DoubleModel
import Mathlib.Data.Nat.Find

/-!
The doubling quotient modulo the original term.

A six-term relation and two Ward identities give the residue after
multiplication by the term two places earlier. This direction of the
congruence requires no division. Only the two immediate neighbors occur
on its right hand side, and a prime at the center misses both of them.
-/

@[expose] public section
namespace EDS

private theorem double_pair (t i : ℤ) :
    W t (i+2)*W t (i-2) = W t (i+1)*W t (i-1) + W t i^2 := by
  have h := (W_eds t).1 i 2 1
  norm_num [IsEllipticNet.rel, W_one, W_two, W_three] at h
  linear_combination h

private theorem double_aux (t a b c d e f : ℤ)
    (h₁ : e*a = d*b + c^2) (h₂ : d*f = c*a + b^2)
    (h₃ : e*f + a*d + (t-1)*b*c = 0) :
    c ∣ a*(b^2*e-a*d^2) - 2*(b^3*d) := by
  have hs : b^2*e+a*d^2 = -c*(a*e+(t-1)*b*d) := by
    linear_combination d*h₃ - e*h₂
  refine ⟨2*b^2*c + a*(a*e+(t-1)*b*d), ?_⟩
  linear_combination 2*b^2*h₁ - a*hs

private theorem double_residue (t m : ℤ) :
    W t m ∣ W t (m-2)*Qd t m - 2*(W t (m-1)^3*W t (m+1)) := by
  have hn : IsEllipticNet (W t) := IsEllipticNet.normEDS 1 (-1) (t-1)
  have h := hn (m-1) 2 1 1
  unfold IsEllipticNet.rel at h
  rw [show m-1+2+1=m+2 by ring, show m-1-2=m-3 by ring,
    sub_add_cancel, show m-1-1=m-2 by ring] at h
  norm_num [W_one, W_two, W_three, W_four] at h
  have hg := double_pair t (m-1)
  rw [show m-1+2=m+1 by ring, show m-1-2=m-3 by ring, sub_add_cancel,
    show m-1-1=m-2 by ring] at hg
  unfold Qd
  exact double_aux t _ _ _ _ _ _ (double_pair t m) hg (by linear_combination h)

private theorem double_not_neighbors {t : ℤ} {m p : ℕ} (hm : 8 ≤ m) (hp : p.Prime)
    (hc : (p : ℤ) ∣ W t m) : ¬ (p : ℤ) ∣ W t (↑m-1)^3*W t (↑m+1) := by
  have hex : ∃ k : ℕ, 1 ≤ k ∧ (p : ℤ) ∣ W t k := ⟨m, by omega, hc⟩
  obtain ⟨hr, hrd⟩ := Nat.find_spec hex
  have hmin : ∀ k : ℕ, 1 ≤ k → k < Nat.find hex → ¬ ((p : ℤ) ∣ W t k) :=
    fun _ hk hlt hdk => Nat.find_min hex hlt ⟨hk, hdk⟩
  have hmdiv := first_dvd hp hr hrd hmin hc
  intro hd
  rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_pow] at hd
  have hu : Nat.find hex ∣ 1 := by
    rcases hp.dvd_mul.mp hd with hb | hb
    · have hprev := Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow hb)
      rw [show (m : ℤ)-1=↑(m-1 : ℕ) by omega] at hprev
      have hdiv := first_dvd hp hr hrd hmin hprev
      simpa [show m - (m-1) = 1 by omega] using Nat.dvd_sub hmdiv hdiv
    · have hnext := Int.natCast_dvd.mpr hb
      rw [← Nat.cast_succ] at hnext
      exact (Nat.dvd_add_right hmdiv).mp (first_dvd hp hr hrd hmin hnext)
  rw [Nat.eq_one_of_dvd_one hu, Nat.cast_one, W_one, Int.natCast_dvd] at hrd
  exact hp.ne_one (Nat.eq_one_of_dvd_one hrd)

private theorem double_factor {t m k : ℤ} (hc : k ∣ W t m) (hq : k ∣ Qd t m) :
    k ∣ 2*(W t (m-1)^3*W t (m+1)) := by
  have h := Int.dvd_sub (dvd_mul_of_dvd_right hq (W t (m-2)))
    (dvd_trans hc (double_residue t m))
  rwa [sub_sub_cancel] at h

/-- The only possible shared prime is two. -/
theorem double_common {t : ℤ} {m p : ℕ} (hm : 8 ≤ m) (hp : p.Prime)
    (hc : (p : ℤ) ∣ W t m) (hq : (p : ℤ) ∣ Qd t m) : p = 2 := by
  have h := double_factor hc hq
  rw [Int.natCast_dvd, Int.natAbs_mul] at h
  rcases hp.dvd_mul.mp h with h | h
  · exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
  · exact False.elim (double_not_neighbors hm hp hc (Int.natCast_dvd.mpr h))

/-- A multiple of four cannot share this factor with its doubling quotient. -/
theorem double_four {t : ℤ} {m : ℕ} (hm : 8 ≤ m) (hc : (4 : ℤ) ∣ W t m) :
    ¬ (4 : ℤ) ∣ Qd t m := by
  intro hq
  have h := double_factor hc hq
  have h₂ : ((2 : ℕ) : ℤ) ∣ W t m := dvd_trans (by decide : ((2 : ℕ) : ℤ) ∣ 4) hc
  apply double_not_neighbors hm Nat.prime_two h₂
  rw [Nat.cast_ofNat]
  omega

end EDS
