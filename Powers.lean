module
public import Rank
public import Nonzero
import Mathlib.Data.Nat.Find

/-!
## Primitive divisors at powers of three and three times a large prime

The Ward identity and the six-term relation give the tripling quotient
modulo the original term. A shared prime must divide three or a neighboring
term. The first-occurrence divisibility lemma rules out neighbors and the
residues of the parameter modulo three rule out the prime three itself.

To show that this quotient is a nonunit, we compare squares. Growth over
four steps beats a factor of two, while crossing from one odd residue
class to the other costs at most a factor of two.
-/
@[expose] public section
namespace EDS

private theorem pair_step (t i : ℤ) :
    W t (i+2)*W t (i-2) = W t (i+1)*W t (i-1) + W t i^2 := by
  have h := (W_eds t).1 i 2 1
  norm_num [IsEllipticNet.rel, W_one, W_two, W_three] at h
  linear_combination h

/-- Here the six consecutive values start two places before the central term c. -/
private theorem triple_aux (t f b c d e g : ℤ)
    (hf : e*f = d*b + c^2) (hg : d*g = c*f+b^2)
    (he : e*g + f*d + (t-1)*b*c = 0) :
    c ∣ (e*c^3-b*d^3)*(d*b^3-f*c^3) - (b^2*e-f*d^2)^2*d*b - 3*(b*d)^4 := by
  have hs : b^2*e+f*d^2 = -c*(f*e+(t-1)*b*d) := by
    linear_combination d * he - e * hg
  refine ⟨2^2*b^3*d^3*c - c*(f*e+(t-1)*b*d)^2*d*b +
    c^2*(e*d*b^3+b*d^3*f-e*f*c^3), ?_⟩
  linear_combination 4*b^3*d^3*hf - d*b*(b^2*e+f*d^2-c*(f*e+(t-1)*b*d))*hs

/-- The residue of the tripling quotient requires no division modulo a prime. -/
private theorem triple (t r : ℤ) (hr : W t r ≠ 0) :
    ∃ q : ℤ, W t (3*r) = W t r * q ∧
      W t r ∣ q - 3*(W t (r-1)*W t (r+1))^4 := by
  let q := W t (2*r+1)*W t (2*r-1) -
    (W t (r-1)^2*W t (r+2)-W t (r-2)*W t (r+1)^2)^2*W t (r+1)*W t (r-1)
  refine ⟨q, ?_, ?_⟩
  · have hw := (W_eds t).1 (2*r) r 1
    simp only [IsEllipticNet.rel, add_zero, W_one, mul_one, show 2*r+r = 3*r by ring,
      show 2*r-r = r by ring, W_even] at hw
    apply mul_right_cancel₀ hr
    unfold q
    linear_combination hw
  · have hn : IsEllipticNet (W t) := IsEllipticNet.normEDS 1 (-1) (t-1)
    have h := hn (r-1) 2 1 1
    unfold IsEllipticNet.rel at h
    rw [show r-1+2+1=r+2 by ring, show r-1-2=r-3 by ring,
      sub_add_cancel, show r-1-1=r-2 by ring] at h
    norm_num [W_one, W_two, W_three, W_four] at h
    have hg := pair_step t (r-1)
    rw [show r-1+2=r+1 by ring, show r-1-2=r-3 by ring, sub_add_cancel,
      show r-1-1=r-2 by ring] at hg
    have hm := W_odd t (r-1)
    rw [show 2*(r-1)+1=2*r-1 by ring, show r-1+2=r+1 by ring, sub_add_cancel,
      show r-1-1=r-2 by ring] at hm
    unfold q
    rw [W_odd, hm]
    exact triple_aux t _ _ _ _ _ _ (pair_step t r) hg (by linear_combination h)

private theorem sq_abs_le {a b : ℤ} (h : a.natAbs ≤ b.natAbs) : a^2 ≤ b^2 := by
  rw [sq, sq, ← Int.natAbs_mul_self, ← Int.natAbs_mul_self]
  exact Int.ofNat_le.mpr (Nat.mul_le_mul h h)

private theorem grow4 (t : ℤ) (ht : 4 ≤ t) (m : ℕ) :
    2*W t (2*(m : ℤ)+1)^2 < W t (2*(m : ℤ)+1+4)^2 := by
  have hprev : (W t (2*(m : ℤ)+1-4)).natAbs ≤ (W t (2*(m : ℤ)+1)).natAbs := by
    by_cases hm : m < 2
    · have hneg (i : ℤ) : W t (-i) = -W t i := normEDS_neg ..
      interval_cases m <;> norm_num [W_one, W_three, hneg]
    have h := odd_strict t ht (m-2)
    rw [show 2*↑(m-2 : ℕ)+1+4 = 2*(m : ℤ)+1 by omega] at h
    rw [show 2*(m : ℤ)+1-4 = 2*↑(m-2 : ℕ)+1 by omega]
    exact h.le
  have hw := (W_eds t).1 (2*(m : ℤ)+1) 4 1
  simp only [IsEllipticNet.rel, add_zero, W_one, mul_one, W_four,
    show (4 : ℤ)+1 = 5 by decide, show (4 : ℤ)-1 = 3 by decide,
    W_five, W_three, show 2*(m : ℤ)+1+1 = 2*m+2 by ring, add_sub_cancel_right] at hw
  have h₁ := mul_nonneg (sq_nonneg (t-1)) (odd_bound t m ht)
  have h₂ := mul_pos (show 0 < t-2 by omega)
    (sq_pos_of_ne_zero (nonzero t ht (2*m+1) (by omega)))
  have hprod : 3 * W t (2*m+1)^2 <
      2 * (W t (2*m+1+4) * W t (2*m+1-4)) := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ t by omega)
    linear_combination -2*t * hw + 2*h₁ + h₂
  nlinarith only [hprod, sq_abs_le hprev, sq_nonneg (W t (2*m+1+4)-W t (2*m+1-4))]

private theorem cross (t : ℤ) (ht : 4 ≤ t) (m : ℕ) :
    W t (2*(m : ℤ)+1+2)^2 ≤ 2*W t (2*(m : ℤ)+1+4)^2 := by
  have hs := sq_abs_le (odd_strict t ht m).le
  have hb := odd_bound t (m+1) ht
  rw [show 2*((m : ℤ)+1)+1=2*m+1+2 by ring,
    show 2*((m : ℤ)+1)+2=2*m+1+2+1 by ring, show 2*((m : ℤ)+1)=2*m+1+2-1 by ring] at hb
  have hw := pair_step t (2*m+1+2)
  rw [show 2*(m : ℤ)+1+2+2=2*m+1+4 by ring, add_sub_cancel_right] at hw
  have hh : W t (2*m+1+2)^2 ≤ 2*(W t (2*m+1+4)*W t (2*m+1)) := by
    apply le_of_mul_le_mul_left _ (show 0 < t by omega)
    have hp := mul_nonneg (show 0 ≤ t-2 by omega) (sq_nonneg (W t (2*m+1+2)))
    linear_combination -2*t*hw + 2*hb + hp
  nlinarith only [hs, hh, sq_nonneg (W t (2*m+1+4)-W t (2*m+1))]

private theorem tripled_larger (t : ℤ) (ht : 4 ≤ t) (r : ℕ) (hr : 3 ≤ r) (ho : Odd r) :
    (W t r).natAbs < (W t (3*r)).natAbs := by
  obtain ⟨m,rfl⟩ := ho
  have mono (j : ℕ) :
      (W t (2*(m : ℤ)+1+4)).natAbs ≤ (W t (2*m+1+4+4*j)).natAbs := by
    induction j with
    | zero => simp
    | succ j ih =>
      have ha := odd_strict t ht (m+2+2*j)
      rw [show 2*↑(m+2+2*j : ℕ)+1 = 2*(m : ℤ)+1+4+4*j by omega] at ha
      rw [show 2*(m : ℤ)+1+4+4*↑j.succ = 2*m+1+4+4*j+4 by omega]
      exact ih.trans ha.le
  have hx := cross t ht (3*m-1)
  rw [show 2*↑(3*m-1 : ℕ)+1+2=2*(m : ℤ)+1+4+4*↑(m-1 : ℕ) by omega,
    show 2*↑(3*m-1 : ℕ)+1+4=(3 : ℤ)*↑(2*m+1 : ℕ) by omega] at hx
  apply lt_of_not_ge
  intro h
  have hc := sq_abs_le h
  rw [show (↑(2*m+1 : ℕ) : ℤ) = 2*m+1 by omega] at hc hx
  nlinarith only [grow4 t ht m, sq_abs_le (mono (m-1)), hx, hc]

private theorem common_index {t : ℤ} {p i j : ℕ} (hp : p.Prime) (hi : 1 ≤ i)
    (ha : (p : ℤ) ∣ W t i) (hb : (p : ℤ) ∣ W t j) :
    ∃ d : ℕ, 2 ≤ d ∧ d ∣ i ∧ d ∣ j := by
  classical
  have hex : ∃ k : ℕ, 1 ≤ k ∧ (p : ℤ) ∣ W t k := ⟨i, hi, ha⟩
  obtain ⟨hr, hrd⟩ := Nat.find_spec hex
  have hmin : ∀ k : ℕ, 1 ≤ k → k < Nat.find hex → ¬ ((p : ℤ) ∣ W t k) :=
    fun _ hk hlt hdk => Nat.find_min hex hlt ⟨hk, hdk⟩
  refine ⟨Nat.find hex, ?_, first_dvd hp hr hrd hmin ha, first_dvd hp hr hrd hmin hb⟩
  by_contra! h
  rw [show Nat.find hex = 1 by omega, Nat.cast_one, W_one, Int.natCast_dvd] at hrd
  exact hp.ne_one (Nat.eq_one_of_dvd_one hrd)

/-- In the three residue classes of t, the prime three first occurs
at an index dividing five, four or seven, respectively. -/
private theorem first_three (t : ℤ) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 7 ∧ ¬ 3 ∣ j ∧ (3 : ℤ) ∣ W t j := by
  have h : 3 ∣ t ∨ 3 ∣ t-1 ∨ 3 ∣ t-2 := by omega
  rcases h with h | h | h
  · exact ⟨5, by decide, by decide, by decide, by simpa only [Nat.cast_ofNat, W_five]⟩
  · exact ⟨4, by decide, by decide, by decide, by simpa only [Nat.cast_ofNat, W_four]⟩
  · refine ⟨7, by decide, by decide, by decide, ?_⟩
    have hw := W_odd t 3
    norm_num [W_two, W_three, W_four, W_five] at hw
    rw [Nat.cast_ofNat, show W t 7 = (t-2)*(-t^2+t-2) - 3 by rw [hw]; ring]
    exact Int.dvd_sub (dvd_mul_of_dvd_left h _) (dvd_refl _)

private theorem no_three (t : ℤ) (k : ℕ) : ¬ (3 : ℤ) ∣ W t (↑(3^k : ℕ)) := by
  obtain ⟨j, _, _, hj, hd⟩ := first_three t
  intro ha
  obtain ⟨d, hd2, h₁, h₂⟩ := common_index Nat.prime_three
    (show 1 ≤ 3^k by exact Nat.one_le_pow _ _ (by decide)) ha hd
  obtain ⟨e, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp h₁
  cases e with
  | zero => contradiction
  | succ e => exact hj (dvd_trans (dvd_pow_self 3 (Nat.succ_ne_zero e)) h₂)

private theorem quotient_prime {p r : ℕ} {t q : ℤ}
    (hn : 1 ≤ r) (hn3 : ¬ (3 : ℤ) ∣ W t r)
    (hp : p.Prime) (hq : (p : ℤ) ∣ q)
    (he : W t r ∣ q - 3*(W t (↑r-1)*W t (↑r+1))^4) :
    ¬ (p : ℤ) ∣ W t r := by
  intro h
  have hv := Int.dvd_sub hq (dvd_trans h he)
  rw [sub_sub_cancel, Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_mul] at hv
  rcases hp.dvd_mul.mp hv with h₃ | hd
  · have heq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h₃
    subst p
    exact hn3 h
  rcases hp.dvd_mul.mp (hp.dvd_of_dvd_pow hd) with hl | hr
  · have hb := Int.natCast_dvd.mpr hl
    rw [show (↑r : ℤ)-1=↑(r-1 : ℕ) by omega] at hb
    obtain ⟨d, hd2, h₁, h₂⟩ := common_index hp hn h hb
    exact (show d ≠ 1 by omega) (Nat.eq_one_of_dvd_one
      (show d ∣ 1 by simpa [show r - (r-1) = 1 by omega] using Nat.dvd_sub h₁ h₂))
  · have hb := Int.natCast_dvd.mpr hr
    rw [← Nat.cast_succ] at hb
    obtain ⟨d, hd2, h₁, h₂⟩ := common_index hp hn h hb
    exact (show d ≠ 1 by omega) (Nat.eq_one_of_dvd_one (by simpa using Nat.dvd_sub h₂ h₁))

private theorem has_triple (t : ℤ) (ht : 4 ≤ t) (r : ℕ) (hr : 3 ≤ r) (ho : Odd r)
    (hn3 : ¬ (3 : ℤ) ∣ W t r)
    (hf : ∀ d : ℕ, 4 ≤ d → d < 3*r → d ∣ 3*r → d ∣ r) : Has t (3*r) := by
  obtain ⟨q, hq, he⟩ := triple t r (nonzero t ht _ (by omega))
  have hl := tripled_larger t ht _ hr ho
  rw [hq, Int.natAbs_mul] at hl
  have hu : q.natAbs ≠ 1 := by
    intro hu
    rw [hu, mul_one] at hl
    exact lt_irrefl _ hl
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hu
  have hpi := Int.natCast_dvd.mpr hd
  have hnew := quotient_prime (by omega) hn3 hp hpi he
  refine has_of_dvd hp (by omega) ?_ ?_
  · rw [Nat.cast_mul, Nat.cast_ofNat, hq]
    exact dvd_mul_of_dvd_right hpi _
  · intro d hd hlt hdiv hpd
    exact hnew (dvd_trans hpd ((W_eds t).2 _ _ (Nat.cast_dvd_cast (hf d hd hlt hdiv))))

/-- All powers of three starting with nine have a primitive prime divisor. -/
theorem powers_three (t : ℤ) (ht : 4 ≤ t) (k : ℕ) (hk : 2 ≤ k) : Has t (3^k) := by
  cases k with
  | zero => contradiction
  | succ k =>
    have hr : 3 ≤ 3^k := by
      have hv : 3^1 ≤ (3 : ℕ)^k := Nat.pow_le_pow_right (by decide) (by omega)
      exact hv
    have ho : Odd ((3 : ℕ)^k) := (show Odd (3 : ℕ) from ⟨1,rfl⟩).pow
    rw [pow_succ']
    apply has_triple t ht _ hr ho (no_three t k)
    intro d _ hlt hdiv
    rw [← pow_succ'] at hlt hdiv
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hdiv
    have hne : j ≠ k+1 := by rintro rfl; exact lt_irrefl _ hlt
    exact pow_dvd_pow 3 (by omega)

/-- Tripling any prime at least eleven introduces a new prime divisor. -/
theorem triple_prime (t : ℤ) (ht : 4 ≤ t) (p : ℕ) (hp : p.Prime) (hp₁ : 11 ≤ p) :
    Has t (3*p) := by
  apply has_triple t ht p (by omega) (hp.odd_of_ne_two (by omega))
  · intro h
    obtain ⟨j, hj, hj7, _, hd⟩ := first_three t
    obtain ⟨d, hd2, h₁, h₂⟩ := common_index Nat.prime_three (by omega) h hd
    have hdp := (Nat.dvd_prime_two_le hp hd2).mp h₁
    have hle := Nat.le_of_dvd hj h₂
    omega
  · intro d hd hlt hdiv
    by_cases h3 : 3 ∣ d
    · obtain ⟨m,rfl⟩ := h3
      have hmp := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) hdiv
      rcases (Nat.dvd_prime hp).mp hmp with h | h <;> omega
    · exact (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm.dvd_of_dvd_mul_left hdiv

end EDS
