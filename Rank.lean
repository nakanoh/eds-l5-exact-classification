module
public import Model
import Mathlib.Data.Nat.Find

/-!
A divisibility test at the proper divisors of the index suffices.  The
argument works even at primes of bad reduction.  It uses the Ward relation
over the integers, without division by a term of the sequence.
-/

@[expose] public section

namespace EDS

private theorem split_prime {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (h : (p : ℤ) ∣ a * b) : (p : ℤ) ∣ a ∨ (p : ℤ) ∣ b := by
  rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast, Int.natAbs_mul, hp.dvd_mul] at h
  rwa [← Int.dvd_natAbs, Int.natCast_dvd_natCast, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]

private theorem relation (t i j : ℤ) :
    W t (i + j) * W t (i - j) - W t (i + 1) * W t (i - 1) * W t j * W t j +
      W t (j + 1) * W t (j - 1) * W t i * W t i = 0 := by
  have h : IsEllipticSequence (W t) := (W_eds t).1
  simpa only [IsEllipticNet.rel, add_zero, W_one, mul_one] using h i j 1

private theorem first_ge_four {t : ℤ} {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    (hd : (p : ℤ) ∣ W t r) : 4 ≤ r := by
  have hu : ¬ (p : ℤ) ∣ (1 : ℤ) := by
    intro h
    have : p ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using h)
    exact hp.ne_one (Nat.eq_one_of_dvd_one this)
  by_contra! h
  have : r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases this with rfl | rfl | rfl
  · exact hu (by simpa only [Nat.cast_one, W_one] using hd)
  · exact hu (by simpa only [Nat.cast_ofNat, W_two] using hd)
  · exact hu (by simpa only [Nat.cast_ofNat, W_three, dvd_neg] using hd)

/-- At the first positive multiple of a prime, the following term is nonzero
modulo that prime.  The preceding term is nonzero by minimality. -/
private theorem next_nonzero {t : ℤ} {p : ℕ} {r : ℤ} (hp : p.Prime)
    (hd : (p : ℤ) ∣ W t r) (hprev : ¬ (p : ℤ) ∣ W t (r - 1)) :
    ¬ (p : ℤ) ∣ W t (r + 1) := by
  intro ha
  have h := relation t (r - 1) 2
  rw [show r - 1 + 2 = r + 1 by omega, sub_add_cancel, W_two, mul_one, mul_one,
    show (2 : ℤ) + 1 = 3 by decide, show (2 : ℤ) - 1 = 1 by decide, W_three, W_one,
    mul_one, neg_one_mul, neg_mul, ← sub_eq_add_neg, sub_eq_zero] at h
  have hs : (p : ℤ) ∣ W t (r - 1) * W t (r - 1) := by
    rw [← h]
    exact Int.dvd_sub (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hd _)
  exact (split_prime hp hs).elim hprev hprev

/-- If the first occurrence is at index `r`, a later occurrence at `r+j`
forces one at `j`. -/
private theorem descend {t : ℤ} {p : ℕ} {r j : ℤ} (hp : p.Prime)
    (hd : (p : ℤ) ∣ W t r) (hprev : ¬ (p : ℤ) ∣ W t (r - 1))
    (ha : (p : ℤ) ∣ W t (r + j)) : (p : ℤ) ∣ W t j := by
  have h := relation t r j
  have hs : (p : ℤ) ∣ W t (r + 1) * W t (r - 1) * W t j * W t j := by
    rw [show W t (r + 1) * W t (r - 1) * W t j * W t j =
      W t (r + j) * W t (r - j) + W t (j + 1) * W t (j - 1) * W t r * W t r by
      linear_combination -h]
    exact Int.dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right hd _)
  rcases split_prime hp hs with h₁ | h₁
  · rcases split_prime hp h₁ with h₂ | h₂
    · exact False.elim ((split_prime hp h₂).elim (next_nonzero hp hd hprev) hprev)
    · exact h₂
  · exact h₁

/-- Every positive occurrence has index divisible by the first one. -/
theorem first_dvd {t : ℤ} {p r n : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    (hd : (p : ℤ) ∣ W t r)
    (hmin : ∀ k : ℕ, 1 ≤ k → k < r → ¬ ((p : ℤ) ∣ W t k))
    (hn : (p : ℤ) ∣ W t n) : r ∣ n := by
  have hr4 := first_ge_four hp hr hd
  have hprev := hmin (r - 1) (by omega) (by omega)
  rw [Int.natCast_sub hr, Nat.cast_one] at hprev
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · rw [h0]
      exact dvd_zero r
    by_cases hs : n < r
    · exact False.elim (hmin n (by omega) hs hn)
    have hj : (p : ℤ) ∣ W t (↑(n - r : ℕ)) := by
      apply descend hp hd hprev
      rwa [show (r : ℤ) + ↑(n - r : ℕ) = n by omega]
    have hsub := ih (n - r) (by omega) hj
    simpa only [Nat.sub_add_cancel (show r ≤ n by omega)] using Nat.dvd_add hsub (dvd_refl r)

/-- A prime that divides this term and misses the proper divisor indices
is primitive.  The first three terms are units and need no testing. -/
theorem has_of_dvd {t : ℤ} {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (hd : (p : ℤ) ∣ W t n)
    (hf : ∀ d : ℕ, 4 ≤ d → d < n → d ∣ n → ¬ ((p : ℤ) ∣ W t d)) : Has t n := by
  classical
  have hex : ∃ k : ℕ, 1 ≤ k ∧ (p : ℤ) ∣ W t k := ⟨n, hn, hd⟩
  have hmin : ∀ k : ℕ, 1 ≤ k → k < Nat.find hex → ¬ ((p : ℤ) ∣ W t k) :=
    fun _ hk hlt hdk => Nat.find_min hex hlt ⟨hk, hdk⟩
  obtain ⟨hr, hrd⟩ := Nat.find_spec hex
  have hle : n ≤ Nat.find hex := le_of_not_gt fun hlt =>
    hf _ (first_ge_four hp hr hrd) hlt (first_dvd hp hr hrd hmin hd) hrd
  exact ⟨p, hp, hd, fun k hk hlt => hmin k hk (lt_of_lt_of_le hlt hle)⟩

theorem has_iff_dvd {t : ℤ} {n : ℕ} (hn : 1 ≤ n) :
    Has t n ↔ ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ W t n ∧
      ∀ d : ℕ, 4 ≤ d → d < n → d ∣ n → ¬ ((p : ℤ) ∣ W t d) := by
  constructor
  · rintro ⟨p, hp, hd, hf⟩
    exact ⟨p, hp, hd, fun d hlo hlt _ => hf d (by omega) hlt⟩
  · rintro ⟨p, hp, hd, hf⟩
    exact has_of_dvd hp hn hd hf

/-- At any prime index, having a primitive prime divisor is equivalent to
the term not being a unit. -/
theorem prime_index {t : ℤ} {n : ℕ} (hn : n.Prime) :
    Has t n ↔ (W t n).natAbs ≠ 1 := by
  constructor
  · rintro ⟨p, hp, hd, _⟩ he
    rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast, he] at hd
    exact hp.ne_one (Nat.eq_one_of_dvd_one hd)
  · intro he
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd he
    refine has_of_dvd hp hn.pos ?_ ?_
    · rwa [← Int.dvd_natAbs, Int.natCast_dvd_natCast]
    · intro d hd4 hlt hdvd
      exact False.elim ((ne_of_lt hlt) ((Nat.dvd_prime_two_le hn (by omega)).mp hdvd))

end EDS
