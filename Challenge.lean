module
public import Curve
public import Finite

/-! Reference statements with checked proofs. -/
@[expose] public section
namespace EDS.Verified

theorem pointed_curve (t : ℤ) (ht : 4 ≤ t) :
    (curve t).Δ ≠ 0 ∧ (curve t).toAffine.Equation 0 0 ∧
    ∀ i : ℤ, (W t i : ℚ) = ((curve t).ψ i).evalEval 0 0 :=
  by exact ⟨curve_delta_ne_zero t ht, curve_equation t, W_eq_psi t⟩

theorem nonsingular_sequence (t : ℤ) (ht : 4 ≤ t) :
    IsNonsingularEDS (W t) ∧ ∀ i : ℤ, i ≠ 0 → W t i ≠ 0 :=
  by exact ⟨W_nonsingular t ht, nonzero t ht⟩

theorem divisor_test (t : ℤ) (n : ℕ) (hn : 1 ≤ n) :
    Has t n ↔ ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ W t n ∧
      ∀ d : ℕ, 4 ≤ d → d < n → d ∣ n → ¬ ((p : ℤ) ∣ W t d) :=
  by exact has_iff_dvd hn

theorem odd_growth (t : ℤ) (ht : 4 ≤ t) (m : ℕ) :
    (W t (2*(m : ℤ)+1)).natAbs < (W t (2*(m : ℤ)+1+4)).natAbs :=
  by exact odd_strict t ht m

theorem prime_indices (t : ℤ) (ht : 4 ≤ t) (n : ℕ) (hn : 5 ≤ n) (hp : n.Prime) :
    Has t n :=
  by exact at_prime t ht n hn hp

theorem two_powers (t : ℤ) (ht : 4 ≤ t) (k : ℕ) (hk : 4 ≤ k) :
    Has t (2^k) :=
  by exact powers_two t ht k hk

theorem twice_prime_classes (t : ℤ) (ht : 4 ≤ t) (p : ℕ) (hp : p.Prime) (h : 11 ≤ p)
    (hr : p % 5 = 2 ∨ p % 5 = 3) : Has t (2*p) :=
  by exact twice_prime t ht p hp h hr

theorem three_powers (t : ℤ) (ht : 4 ≤ t) (k : ℕ) (hk : 2 ≤ k) :
    Has t (3^k) :=
  by exact powers_three t ht k hk

theorem three_times_prime (t : ℤ) (ht : 4 ≤ t) (p : ℕ) (hp : p.Prime) (h : 11 ≤ p) :
    Has t (3*p) :=
  by exact triple_prime t ht p hp h

theorem index_eight (t : ℤ) (ht : 4 ≤ t) :
    ¬ Has t 8 ↔ ∃ h : ℕ, 5 ≤ h ∧ Odd h ∧ 3*t = (2 : ℤ)^h + 1 :=
  by exact eight t ht

theorem sufficient (t : ℤ) (ht : 4 ≤ t) (n : ℕ)
    (h : n = 1 ∨ n = 2 ∨ n = 3 ∨
      (n = 8 ∧ ∃ e : ℕ, 5 ≤ e ∧ Odd e ∧ 3*t = (2 : ℤ)^e + 1)) : ¬ Has t n :=
  by exact exceptions t ht n h

theorem exact_on_domain (t : ℤ) (ht : 4 ≤ t) (n : ℕ) (hn : 1 ≤ n)
    (domain : n ≤ 64 ∨ n.Prime ∨ (∃ k : ℕ, n = 2^k) ∨ (∃ k : ℕ, n = 3^k) ∨
      (∃ p : ℕ, p.Prime ∧ n = 3*p) ∨
      ∃ p : ℕ, p.Prime ∧ (p % 5 = 2 ∨ p % 5 = 3) ∧ n = 2*p) :
    ¬ Has t n ↔ n = 1 ∨ n = 2 ∨ n = 3 ∨
      (n = 8 ∧ ∃ e : ℕ, 5 ≤ e ∧ Odd e ∧ 3*t = (2 : ℤ)^e + 1) :=
  by exact classification t ht n hn domain

end EDS.Verified
