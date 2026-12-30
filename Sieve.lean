module
public import Rank

/-! A certificate for finding a new prime without factoring the term. -/
@[expose] public section
namespace EDS

/-- If all possible shared primes divide a small integer and occur at
most once in the chosen factor, the factor contains a new prime. -/
theorem large_factor {t f : ℤ} {n D : ℕ} (hn : 1 ≤ n) (hd : f ∣ W t n)
    (hD : 0 < D) (hbig : D < f.natAbs)
    (hsq : ∀ p : ℕ, p.Prime → p ∣ D → ¬ ((p : ℤ)^2 ∣ f))
    (hbad : ∀ d : ℕ, 4 ≤ d → d < n → d ∣ n → ∀ p : ℕ, p.Prime →
      (p : ℤ) ∣ f → (p : ℤ) ∣ W t d → p ∣ D) : Has t n := by
  have hsmall := Nat.le_of_dvd hD (Nat.gcd_dvd_left D f.natAbs)
  obtain ⟨m, hm⟩ := Nat.gcd_dvd_right D f.natAbs
  have hm1 : m ≠ 1 := by
    intro he
    rw [he, mul_one] at hm
    omega
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
  have hpf : p ∣ f.natAbs := by
    exact dvd_trans hpm ⟨Nat.gcd D f.natAbs, hm.trans (mul_comm _ _)⟩
  have hpi := Int.natCast_dvd.mpr hpf
  refine has_of_dvd hp hn (dvd_trans hpi hd) ?_
  intro d h₁ h₂ h₃ hpd
  have hpD := hbad d h₁ h₂ h₃ p hp hpi hpd
  apply hsq p hp hpD
  rw [← Nat.cast_pow, Int.natCast_dvd]
  exact dvd_trans (show p^2 ∣ Nat.gcd D f.natAbs * m by
    rw [sq]
    exact Nat.mul_dvd_mul (Nat.dvd_gcd hpD hpf) hpm) (dvd_of_eq hm.symm)

end EDS
