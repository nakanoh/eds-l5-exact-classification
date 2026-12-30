module
public import DoubleModel
public import Mathlib.Data.Int.ModEq

/-! Specialization at zero and one by short periodic residue tables. -/
@[expose] public section
namespace EDS

private def tab (d : ℤ) (f : ℤ → ℤ) (m : ℤ) := f (m % d)

private def atZero (r : ℤ) : ℤ :=
  if r = 0 then 0 else if r ≤ 2 then 1 else -1

private def atOne (r : ℤ) : ℤ :=
  if r = 0 ∨ r = 4 then 0 else if r ≤ 2 ∨ r = 5 then 1 else -1

private def dbl (V : ℤ → ℤ) (m : ℤ) :=
  V (m-1)^2 * V (m+2) - V (m-2) * V (m+1)^2

private def RecAt (V : ℤ → ℤ) (m : ℤ) : Prop :=
  V (2*m) = V (m-1)^2 * V m * V (m+2) - V (m-2) * V m * V (m+1)^2 ∧
  V (2*m+1) = V (m+2) * V m ^ 3 - V (m-1) * V (m+1) ^ 3

private theorem tab_eq {d m r : ℤ} {f : ℤ → ℤ} (h : m ≡ r [ZMOD d]) :
    tab d f m = tab d f r := congrArg f h

private theorem tab_rec {d : ℤ} {f : ℤ → ℤ} (hd : 0 < d)
    (check : ∀ r, 0 ≤ r → r < d → RecAt (tab d f) r) (m : ℤ) :
    RecAt (tab d f) m := by
  have h := (Int.mod_modEq m d).symm
  unfold RecAt
  rw [tab_eq ((h.mul_left 2).add_right 1), tab_eq (h.mul_left 2),
    tab_eq (h.sub_right 1), tab_eq (h.add_right 2), tab_eq (h.sub_right 2),
    tab_eq (h.add_right 1), tab_eq h]
  exact check _ (Int.emod_nonneg _ hd.ne') (Int.emod_lt_of_pos _ hd)

private theorem tab_dbl {d m r : ℤ} {f : ℤ → ℤ} (h : m ≡ r [ZMOD d]) :
    dbl (tab d f) m = dbl (tab d f) r := by
  unfold dbl
  rw [tab_eq (h.sub_right 1), tab_eq (h.add_right 2), tab_eq (h.sub_right 2),
    tab_eq (h.add_right 1)]

private theorem specialize (t a : ℤ) (V : ℤ → ℤ) (h0 : V 0 = 0)
    (h1 : V 1 = 1) (h2 : V 2 = 1) (h3 : V 3 = -1) (h4 : V 4 = a - 1)
    (rec : ∀ m, RecAt V m) (n : ℕ) : W t n ≡ V n [ZMOD (t-a)] := by
  induction n using normEDSRec with
  | zero => simp [W, h0]
  | one => simp [W_one, h1]
  | two => norm_num [W_two, h2]
  | three => norm_num [W_three, h3]
  | four =>
    have he : t ≡ a [ZMOD (t-a)] := (Int.modEq_iff_dvd.mpr (dvd_refl (t-a))).symm
    simpa only [Nat.cast_ofNat, W_four, h4] using he.sub_right 1
  | even m hm1 hm2 hm3 hm4 hm5 =>
    push_cast at *
    rw [W_even, (rec _).1, show (m:ℤ)+3-1=m+2 by omega, show (m:ℤ)+3+2=m+5 by omega,
      show (m:ℤ)+3-2=m+1 by omega, show (m:ℤ)+3+1=m+4 by omega]
    exact (((hm2.pow 2).mul hm3).mul hm5).sub ((hm1.mul hm3).mul (hm4.pow 2))
  | odd m hm1 hm2 hm3 hm4 =>
    push_cast at *
    rw [W_odd, (rec _).2, show (m:ℤ)+2+2=m+4 by omega, show (m:ℤ)+2-1=m+1 by omega,
      show (m:ℤ)+2+1=m+3 by omega]
    exact (hm4.mul (hm2.pow 3)).sub (hm1.mul (hm3.pow 3))

private theorem dbl_congr (t a m : ℤ) (V : ℤ → ℤ) (hm : 2 ≤ m)
    (spec : ∀ n : ℕ, W t n ≡ V n [ZMOD (t-a)]) :
    Qd t m ≡ dbl V m [ZMOD (t-a)] := by
  have h (i : ℤ) (hi : 0 ≤ i) : W t i ≡ V i [ZMOD (t-a)] := by
    simpa only [Int.toNat_of_nonneg hi] using spec i.toNat
  exact (((h (m-1) (by omega)).pow 2).mul (h (m+2) (by omega))).sub
    ((h (m-2) (by omega)).mul ((h (m+1) (by omega)).pow 2))

private theorem pow_ne_zero_mod_five (k : ℕ) : (2 : ℤ)^k % 5 ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

theorem double_zero (t : ℤ) (k : ℕ) (hk : 3 ≤ k) :
    (Qd t ((2 : ℤ)^k))^2 ≡ 1 [ZMOD t] := by
  have hr : ∀ m, RecAt (tab 5 atZero) m := by
    apply tab_rec (by decide)
    intro r h₁ h₂
    interval_cases r <;> unfold RecAt <;> decide
  have hs := specialize t 0 (tab 5 atZero) rfl rfl rfl rfl rfl hr
  have hm : (2 : ℤ)^3 ≤ 2^k := pow_le_pow_right₀ (by decide) hk
  have h := (dbl_congr t 0 (2^k) _ (by omega) hs).pow 2
  have hv : ∀ r : ℤ, 1 ≤ r → r < 5 → (dbl (tab 5 atZero) r)^2 = 1 := by
    intro r h₁ h₂
    interval_cases r <;> decide
  have hn := pow_ne_zero_mod_five k
  rw [sub_zero, tab_dbl (Int.mod_modEq _ 5).symm, hv _ (by omega) (by omega)] at h
  exact h

theorem double_one (t : ℤ) (k : ℕ) (hk : 3 ≤ k) :
    Qd t ((2 : ℤ)^k) ≡ 2 [ZMOD (t-1)] := by
  have hr : ∀ m, RecAt (tab 8 atOne) m := by
    apply tab_rec (by decide)
    intro r h₁ h₂
    interval_cases r <;> unfold RecAt <;> decide
  have hs := specialize t 1 (tab 8 atOne) rfl rfl rfl rfl rfl hr
  have hm : (2 : ℤ)^3 ≤ 2^k := pow_le_pow_right₀ (by decide) hk
  have h := dbl_congr t 1 (2^k) _ (by omega) hs
  have hm8 : (2 : ℤ)^k ≡ 0 [ZMOD 8] := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add]
    exact Int.modEq_zero_iff_dvd.mpr ⟨2^j,rfl⟩
  rw [tab_dbl hm8, show dbl (tab 8 atOne) 0 = 2 by decide] at h
  exact h

/-- An odd doubling index in either residue class ±2 modulo five. -/
theorem double_residues (t : ℤ) (m : ℕ) (hm : 2 ≤ m) (ho : Odd m)
    (hr : m % 5 = 2 ∨ m % 5 = 3) :
    Qd t m ≡ -1 [ZMOD t] ∧ Qd t m ≡ 1 [ZMOD (t-1)] := by
  constructor
  · have hrec : ∀ j, RecAt (tab 5 atZero) j := by
      apply tab_rec (by decide)
      intro r h₁ h₂
      interval_cases r <;> unfold RecAt <;> decide
    have hs := specialize t 0 (tab 5 atZero) rfl rfl rfl rfl rfl hrec
    have h := dbl_congr t 0 m _ (by omega) hs
    have hv : ∀ r : ℤ, r = 2 ∨ r = 3 → dbl (tab 5 atZero) r = -1 := by
      rintro r (rfl | rfl) <;> decide
    rw [sub_zero, tab_dbl (Int.mod_modEq _ 5).symm, hv _ (by omega)] at h
    exact h
  · have hrec : ∀ j, RecAt (tab 8 atOne) j := by
      apply tab_rec (by decide)
      intro r h₁ h₂
      interval_cases r <;> unfold RecAt <;> decide
    have hs := specialize t 1 (tab 8 atOne) rfl rfl rfl rfl rfl hrec
    have h := dbl_congr t 1 m _ (by omega) hs
    have hv : ∀ r : ℤ, r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 → dbl (tab 8 atOne) r = 1 := by
      rintro r (rfl | rfl | rfl | rfl) <;> decide
    obtain ⟨j,hj⟩ := ho
    rw [tab_dbl (Int.mod_modEq _ 8).symm, hv _ (by omega)] at h
    exact h

end EDS
