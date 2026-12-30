module
public import Certificates
public import MoreFactors
public import Twos
public import Twice
public import Eight
public import Nonzero
public import Powers

/-! The positive-index domain covered by the proof. -/
@[expose] public section
namespace EDS

theorem at_prime (t : ℤ) (ht : 4 ≤ t) (n : ℕ) (hn : 5 ≤ n) (hp : n.Prime) :
    Has t n :=
  (prime_index hp).mpr (ne_of_gt (odd_large t ht n hn (hp.odd_of_ne_two (by omega))))

theorem initial (t : ℤ) (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 3) : ¬ Has t n := by
  rintro ⟨p,hp,hd,_⟩
  apply hp.ne_one
  rw [Int.natCast_dvd] at hd
  interval_cases n <;> norm_num [W_one, W_two, W_three] at hd <;> assumption

theorem exceptions (t : ℤ) (ht : 4 ≤ t) (n : ℕ)
    (h : n = 1 ∨ n = 2 ∨ n = 3 ∨ (n = 8 ∧ Exceptional t)) : ¬ Has t n := by
  rcases h with rfl | rfl | rfl | ⟨rfl, h⟩
  · exact initial t 1 (by decide) (by decide)
  · exact initial t 2 (by decide) (by decide)
  · exact initial t 3 (by decide) (by decide)
  · exact (eight t ht).mpr h

theorem regular_small (t : ℤ) (ht : 4 ≤ t) (n : ℕ) (lo : 4 ≤ n)
    (hi : n ≤ 64) (h8 : n ≠ 8) : Has t n := by
  interval_cases n
  · exact Cert.at4 t ht
  · exact at_prime t ht 5 (by decide) (by decide)
  · exact Cert.at6 t ht
  · exact at_prime t ht 7 (by decide) (by decide)
  · contradiction
  · exact Cert.at9 t ht
  · exact Cert.at10 t ht
  · exact at_prime t ht 11 (by decide) (by decide)
  · exact Cert.at12 t ht
  · exact at_prime t ht 13 (by decide) (by decide)
  · exact Cert.at14 t ht
  · exact Cert.at15 t ht
  · exact Cert.at16 t ht
  · exact at_prime t ht 17 (by decide) (by decide)
  · exact Cert.at18 t ht
  · exact at_prime t ht 19 (by decide) (by decide)
  · exact Cert.at20 t ht
  · exact Cert.at21 t ht
  · exact Cert.at22 t ht
  · exact at_prime t ht 23 (by decide) (by decide)
  · exact Cert.at24 t ht
  · exact Cert.at25 t ht
  · exact Cert.at26 t ht
  · exact Cert.at27 t ht
  · exact Cert.at28 t ht
  · exact at_prime t ht 29 (by decide) (by decide)
  · exact Cert.at30 t ht
  · exact at_prime t ht 31 (by decide) (by decide)
  · exact Cert.at32 t ht
  · exact Cert.at33 t ht
  · exact Cert.at34 t ht
  · exact Cert.at35 t ht
  · exact Cert.at36 t ht
  · exact at_prime t ht 37 (by decide) (by decide)
  · exact Cert.at38 t ht
  · exact Cert.at39 t ht
  · exact Cert.at40 t ht
  · exact at_prime t ht 41 (by decide) (by decide)
  · exact Cert.at42 t ht
  · exact at_prime t ht 43 (by decide) (by decide)
  · exact Cert.at44 t ht
  · exact Cert.at45 t ht
  · exact twice_prime t ht 23 (by decide) (by decide) (by decide)
  · exact at_prime t ht 47 (by decide) (by decide)
  · exact Cert.at48 t ht
  · exact Cert.at49 t ht
  · exact Cert.at50 t ht
  · exact triple_prime t ht 17 (by decide) (by decide)
  · exact Cert.at52 t ht
  · exact at_prime t ht 53 (by decide) (by decide)
  · exact Cert.at54 t ht
  · exact Cert.at55 t ht
  · exact Cert.at56 t ht
  · exact triple_prime t ht 19 (by decide) (by decide)
  · exact Cert.at58 t ht
  · exact at_prime t ht 59 (by decide) (by decide)
  · exact Cert.at60 t ht
  · exact at_prime t ht 61 (by decide) (by decide)
  · exact Cert.at62 t ht
  · exact Cert.at63 t ht
  · exact powers_two t ht 6 (by decide)

theorem classification (t : ℤ) (ht : 4 ≤ t) (n : ℕ) (hn : 1 ≤ n)
    (domain : n ≤ 64 ∨ n.Prime ∨ (∃ k : ℕ, n = 2^k) ∨ (∃ k : ℕ, n = 3^k) ∨
      (∃ p : ℕ, p.Prime ∧ n = 3*p) ∨
      ∃ p : ℕ, p.Prime ∧ (p % 5 = 2 ∨ p % 5 = 3) ∧ n = 2*p) :
    ¬ Has t n ↔ n = 1 ∨ n = 2 ∨ n = 3 ∨ (n = 8 ∧ Exceptional t) := by
  refine ⟨?_, exceptions t ht n⟩
  intro h
  by_cases hlo : n ≤ 3
  · omega
  by_cases h8 : n = 8
  · subst n
    exact Or.inr (Or.inr (Or.inr ⟨rfl, (eight t ht).mp h⟩))
  exfalso
  apply h
  by_cases hfin : n ≤ 64
  · exact regular_small t ht n (by omega) hfin h8
  rcases domain with hd | hp | ⟨k,rfl⟩ | ⟨k,rfl⟩ | ⟨p,hp,rfl⟩ | ⟨p,hp,hr,rfl⟩
  · contradiction
  · exact at_prime t ht n (by omega) hp
  · apply powers_two t ht
    by_contra! hlt
    interval_cases k <;> norm_num at hfin
  · apply powers_three t ht
    by_contra! hlt
    interval_cases k <;> norm_num at hfin
  · exact triple_prime t ht p hp (by omega)
  · exact twice_prime t ht p hp (by omega) hr

end EDS
