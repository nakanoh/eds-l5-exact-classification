module
public import DoubleModel
public import DoubleCoprime
public import Specialize
public import FourMod
public import Sieve
import Mathlib.Data.Int.ModEq

/-!
## Powers of two

The specializations exclude all quotients of magnitude at most two.
An even quotient forces the parameter to be odd. The eighth term then
supplies a factor of four at the half-index, so the quotient cannot
contain a second factor of two.
-/

@[expose] public section
namespace EDS

private theorem size_by_residues {t q : ℤ} (ht : 4 ≤ t)
    (hz : q^2 ≡ 1 [ZMOD t]) (ho : q ≡ 2 [ZMOD (t-1)])
    (h4 : t = 4 → q ≡ 2 [ZMOD 9]) : 2 < q.natAbs := by
  by_contra! h
  have hlow : -2 ≤ q := by omega
  have hhigh : q ≤ 2 := by omega
  have hs : q^2 ≤ 4 := by interval_cases q <;> decide
  have he : q^2 = 1 := by
    by_contra hn
    have hpos : 0 < (1-q^2).natAbs := by omega
    have hbound := Nat.le_of_dvd hpos (Int.natAbs_dvd_natAbs.mpr hz.dvd)
    have := sq_nonneg q
    omega
  have hunit : q = -1 ∨ q = 1 := by interval_cases q <;> first | decide | contradiction
  have hpos : 0 < (2-q).natAbs := by omega
  have hbound := Nat.le_of_dvd hpos (Int.natAbs_dvd_natAbs.mpr ho.dvd)
  have h9 := (h4 (by omega)).dvd
  omega

private theorem eight_four {t q : ℤ} (hz : q^2 ≡ 1 [ZMOD t])
    (hq : (4 : ℤ) ∣ q) : (4 : ℤ) ∣ W t 8 := by
  have ht : ¬ 2 ∣ t := by
    intro he
    have hs : (2 : ℤ) ∣ q^2 := by
      rw [sq]
      exact dvd_mul_of_dvd_left (dvd_trans (by decide : (2 : ℤ) ∣ 4) hq) _
    have h := dvd_trans he hz.dvd
    omega
  rw [W_eight]
  exact Int.mul_dvd_mul (show (2 : ℤ) ∣ -(t-1) by omega) (show (2 : ℤ) ∣ 3*t-1 by omega)

/-- Every term at a power of two starting with sixteen has a primitive prime divisor. -/
theorem powers_two (t : ℤ) (ht : 4 ≤ t) (k : ℕ) (hk : 4 ≤ k) : Has t (2^k) := by
  cases k with
  | zero => contradiction
  | succ k =>
    have hk3 : 3 ≤ k := by omega
    have hm : (8 : ℕ) ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk3
    have hz := double_zero t k hk3
    have hbig := size_by_residues ht hz (double_one t k hk3)
      (by intro he; rw [he]; exact four_mod k hk3)
    have hf : Qd t ((2 : ℤ)^k) ∣ W t (↑(2^(k+1) : ℕ)) := by
      rw [pow_succ', Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, double_eq]
      exact dvd_mul_left _ _
    refine large_factor (D := 2) (Nat.one_le_pow _ _ (by decide)) hf (by decide) hbig ?_ ?_
    · intro p hp hp2
      have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
      subst p
      intro hq
      have he8 : (8 : ℤ) ∣ (↑(2^k : ℕ) : ℤ) :=
        Nat.cast_dvd_cast (show (8 : ℕ) ∣ 2^k from pow_dvd_pow 2 hk3)
      have hwm := dvd_trans (eight_four hz hq) ((W_eds t).2 _ _ he8)
      apply double_four hm hwm
      rwa [Nat.cast_pow, Nat.cast_ofNat]
    · intro d _ hlt hdiv p hp hq hwd
      obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
      have hne : j ≠ k+1 := by rintro rfl; exact lt_irrefl _ hlt
      have hjk : j ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne hj hne)
      have hwm := dvd_trans hwd ((W_eds t).2 _ _ (Nat.cast_dvd_cast (pow_dvd_pow 2 hjk)))
      have heq := double_common hm hp hwm (by rwa [Nat.cast_pow, Nat.cast_ofNat])
      exact dvd_of_eq heq

end EDS
