module
public import DoubleCoprime
public import Specialize

/-! Doubling a prime index in either non-square class modulo five. -/
@[expose] public section
namespace EDS

private theorem residue_factor (t q : ℤ) (ht : 4 ≤ t) (ha : q ≡ -1 [ZMOD t])
    (hb : q ≡ 1 [ZMOD (t-1)]) : q.natAbs ≠ 1 ∧ ¬ (2 : ℤ) ∣ q := by
  constructor
  · intro he
    rcases (show q = 1 ∨ q = -1 by omega) with rfl | rfl
    · have := Nat.le_of_dvd (by decide : 0 < ((-1 : ℤ)-1).natAbs)
        (Int.natAbs_dvd_natAbs.mpr ha.dvd)
      omega
    · have := Nat.le_of_dvd (by decide : 0 < ((1 : ℤ)- -1).natAbs)
        (Int.natAbs_dvd_natAbs.mpr hb.dvd)
      omega
  · intro hq
    by_cases h : 2 ∣ t
    · have := dvd_trans h ha.dvd
      omega
    · have := dvd_trans (show 2 ∣ t-1 by omega) hb.dvd
      omega

theorem twice_prime (t : ℤ) (ht : 4 ≤ t) (p : ℕ) (hp : p.Prime) (h : 11 ≤ p)
    (hr : p % 5 = 2 ∨ p % 5 = 3) : Has t (2*p) := by
  obtain ⟨ha,hb⟩ := double_residues t p (by omega) (hp.odd_of_ne_two (by omega)) hr
  obtain ⟨hu,h2⟩ := residue_factor t _ ht ha hb
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hu
  have hqf := Int.natCast_dvd.mpr hd
  refine has_of_dvd hq (by omega) ?_ ?_
  · rw [Nat.cast_mul, Nat.cast_ofNat, double_eq]
    exact dvd_mul_of_dvd_right hqf _
  · intro d lo hi div hdw
    have hdp : d ∣ p := by
      by_cases he : 2 ∣ d
      · obtain ⟨m,rfl⟩ := he
        have hm := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) div
        rcases (Nat.dvd_prime hp).mp hm with h1 | h1 <;> omega
      · exact (Nat.prime_two.coprime_iff_not_dvd.mpr he).symm.dvd_of_dvd_mul_left div
    have hw := dvd_trans hdw ((W_eds t).2 _ _ (Nat.cast_dvd_cast hdp))
    have heq := double_common (by omega : 8 ≤ p) hq hw hqf
    subst q
    exact h2 hqf

end EDS
