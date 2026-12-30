module

public import Rank

/-! The exceptional index. No primes of bad reduction are discarded. -/
@[expose] public section
namespace EDS

/-- Any odd prime of the residual factor is new, and every new prime is obtained this way. -/
theorem has_eight_iff (t : ℤ) :
    Has t 8 ↔ ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ (p : ℤ) ∣ 3*t-1 := by
  constructor
  · rintro ⟨p, hp, hd, hprev⟩
    have h4 := hprev 4 (by decide) (by decide)
    change ¬(p : ℤ) ∣ W t 4 at h4
    rw [W_four, Int.natCast_dvd] at h4
    change (p : ℤ) ∣ W t 8 at hd
    rw [W_eight, Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_neg] at hd
    have h3 := Int.natCast_dvd.mpr ((hp.dvd_mul.mp hd).resolve_left h4)
    refine ⟨p, hp, ?_, h3⟩
    rintro rfl
    apply h4
    rw [← Int.natCast_dvd]
    omega
  · rintro ⟨p, hp, hn, hd⟩
    refine has_of_dvd hp (by decide) ?_ ?_
    · change (p : ℤ) ∣ W t 8
      rw [W_eight]
      exact dvd_mul_of_dvd_right hd _
    · intro d h₁ h₂ h₃
      have eq : d = 4 := by interval_cases d <;> first | rfl | contradiction
      subst d
      change ¬(p : ℤ) ∣ W t 4
      rw [W_four]
      intro h4
      have h2 : (p : ℤ) ∣ 2 := by
        rw [show (2 : ℤ) = (3*t-1) - 3*(t-1) by ring]
        exact Int.dvd_sub hd (dvd_mul_of_dvd_right h4 _)
      exact hn ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (Int.natCast_dvd_natCast.mp h2))

private theorem only_two (n : ℕ) (hpos : 0 < n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p = 2) : ∃ k : ℕ, n = 2^k := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases ho : n = 1
    · exact ⟨0, ho⟩
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd ho
    obtain rfl := h p hp hd
    obtain ⟨m, rfl⟩ := hd
    obtain ⟨k, hk⟩ := ih m (by omega) (by omega)
      (fun q hq hqm => h q hq (dvd_mul_of_dvd_right hqm 2))
    exact ⟨k + 1, by rw [pow_succ, hk, mul_comm]⟩

private theorem exponent_odd {t : ℤ} {h : ℕ} (he : 3*t = (2 : ℤ)^h + 1) : Odd h := by
  apply Nat.not_even_iff_odd.mp
  rintro ⟨k, rfl⟩
  rw [← two_mul, pow_mul] at he
  have hmod : ((2 : ℤ)^2)^k % 3 = 1 := by
    clear he
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ]
      omega
  omega

/-- Exact classification at index eight, uniformly over all allowed parameters. -/
theorem eight (t : ℤ) (ht : 4 ≤ t) : ¬ Has t 8 ↔ Exceptional t := by
  rw [has_eight_iff]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := only_two (3*t-1).natAbs (by omega)
      (fun p hp hd => by
        by_contra hn
        exact h ⟨p, hp, hn, Int.natCast_dvd.mpr hd⟩)
    have he : 3*t = (2 : ℤ)^k + 1 := by
      have hc : ((3*t-1).natAbs : ℤ) = (2 : ℤ)^k := by exact_mod_cast hk
      omega
    refine ⟨k, ?_, exponent_odd he, he⟩
    by_contra! hlt
    interval_cases k <;> norm_num at he <;> omega
  · rintro ⟨k, _, _, he⟩ ⟨p, hp, hn, hd⟩
    rw [show 3*t-1 = (2 : ℤ)^k by omega, Int.natCast_dvd, Int.natAbs_pow] at hd
    exact hn (Nat.prime_eq_prime_of_dvd_pow hp Nat.prime_two hd)

end EDS
