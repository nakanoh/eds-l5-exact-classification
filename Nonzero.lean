module
public import Rank
public import OddGrowth
import Mathlib.Data.Nat.Find

/-!
If a positive-index term vanished, it would be divisible by any prime
dividing the term at twice the index plus one.  Their first occurrence
would then divide one.  Strict odd growth supplies such a prime.
-/

@[expose] public section
namespace EDS

private theorem positive_nonzero (t : ℤ) (ht : 4 ≤ t) (n : ℕ) (hn : 1 ≤ n) :
    W t n ≠ 0 := by
  by_cases h1 : n = 1
  · simp [h1, W_one]
  intro hz
  have hbig := odd_large t ht (2*n+1) (by omega) ⟨n, rfl⟩
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hbig)
  have hd' : (p : ℤ) ∣ W t (↑(2*n+1 : ℕ)) := by
    rwa [← Int.dvd_natAbs, Int.natCast_dvd_natCast]
  have hex : ∃ k : ℕ, 1 ≤ k ∧ (p : ℤ) ∣ W t k := ⟨2*n+1, by omega, hd'⟩
  obtain ⟨hr, hrd⟩ := Nat.find_spec hex
  have hmin : ∀ k : ℕ, 1 ≤ k → k < Nat.find hex → ¬ ((p : ℤ) ∣ W t k) :=
    fun _ hk hlt hdk => Nat.find_min hex hlt ⟨hk, hdk⟩
  have hrn : Nat.find hex ∣ n := first_dvd hp hr hrd hmin (by rw [hz]; exact dvd_zero _)
  have hrm := first_dvd hp hr hrd hmin hd'
  have hunit := Nat.eq_one_of_dvd_one
    ((Nat.dvd_add_right (dvd_mul_of_dvd_right hrn 2)).mp hrm)
  rw [hunit, Nat.cast_one, W_one] at hrd
  exact hp.ne_one (Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using hrd)))

/-- Every nonzero integer index gives a nonzero term. -/
theorem nonzero (t : ℤ) (ht : 4 ≤ t) (i : ℤ) (hi : i ≠ 0) : W t i ≠ 0 := by
  have h := positive_nonzero t ht i.natAbs (by omega)
  rcases lt_or_gt_of_ne hi with hl | hg
  · rw [show (i.natAbs : ℤ) = -i by omega, show W t (-i) = -W t i from normEDS_neg ..] at h
    exact neg_ne_zero.mp h
  · rwa [show (i.natAbs : ℤ) = i by omega] at h

end EDS
