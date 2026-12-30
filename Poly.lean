module
public import Model
public import Mathlib.Data.Int.ModEq

/-! Checked univariate certificates in ascending degree. -/
@[expose] public section
namespace EDS.Poly

def val (x : ℤ) : List ℤ → ℤ
  | [] => 0
  | a :: l => a + x * val x l

def plus : List ℤ → List ℤ → List ℤ
  | [], r => r
  | l, [] => l
  | a::l, b::r => (a+b)::plus l r

def scale (n : ℤ) : List ℤ → List ℤ
  | [] => []
  | a::l => n*a :: scale n l

def times : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a::l, r => plus (scale a r) (0::times l r)

theorem plus_val (x : ℤ) (l r : List ℤ) : val x (plus l r) = val x l + val x r := by
  induction l generalizing r with
  | nil => simp [plus, val]
  | cons a l ih =>
    cases r with
    | nil => simp [plus, val]
    | cons b r => rw [plus, val, ih, val, val]; ring

theorem scale_val (x k : ℤ) (l : List ℤ) : val x (scale k l) = k * val x l := by
  induction l with
  | nil => simp [scale, val]
  | cons a l ih => rw [scale, val, ih, val]; ring

theorem times_val (x : ℤ) (l r : List ℤ) : val x (times l r) = val x l * val x r := by
  induction l with
  | nil => simp [times, val]
  | cons a l ih => rw [times, plus_val, scale_val, val, ih, val]; ring

theorem val_mod {x y k : ℤ} (h : x ≡ y [ZMOD k]) (l : List ℤ) :
    val x l ≡ val y l [ZMOD k] := by
  induction l with
  | nil => exact Int.ModEq.refl _
  | cons a l ih => exact (h.mul ih).add_left a

def noRoots (k : ℕ) (l : List ℤ) : Bool :=
  (List.range k).all fun x => val x l % (k : ℤ) != 0

theorem noRoots_sound (x : ℤ) (k : ℕ) (l : List ℤ) (hk : 0 < k) (h : noRoots k l = true) :
    ¬ (k : ℤ) ∣ val x l := by
  let r := (x % (k : ℤ)).toNat
  have hh : 0 ≤ x % (k : ℤ) := Int.emod_nonneg _ (by omega)
  have hr : (r : ℤ) = x % (k : ℤ) := by omega
  have hl : r < k := by have := Int.emod_lt_of_pos x (show (0 : ℤ) < k by omega); omega
  have hn := List.all_eq_true.mp h r (List.mem_range.mpr hl)
  have hm := val_mod (Int.mod_modEq x k) l
  rw [← hr] at hm
  intro hd
  have he := hm.trans (Int.modEq_zero_iff_dvd.mpr hd)
  unfold Int.ModEq at he
  exact (bne_iff_ne.mp hn) (by simpa only [Int.zero_emod] using he)

theorem val_nonneg {x : ℤ} (hx : 0 ≤ x) {l : List ℤ}
    (hl : l.all (fun a => decide (0 ≤ a)) = true) : 0 ≤ val x l := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
    exact add_nonneg hl.1 (mul_nonneg hx (ih hl.2))

theorem big (x : ℤ) (a : ℤ) (l : List ℤ) (D : ℕ) (hx : 0 ≤ x) (ha : (D : ℤ) < a)
    (hl : l.all (fun b => decide (0 ≤ b)) = true) : D < (val x (a::l)).natAbs := by
  rw [val]
  have := mul_nonneg hx (val_nonneg hx hl)
  omega

end EDS.Poly

namespace EDS.Poly

def equal (l r : List ℤ) : Bool :=
  (plus l (scale (-1) r)).all (· == 0)

theorem equal_sound (x : ℤ) (l r : List ℤ) (h : equal l r = true) :
    val x l = val x r := by
  have hz (u : List ℤ) (hu : u.all (· == 0) = true) : val x u = 0 := by
    induction u with
    | nil => rfl
    | cons a u ih =>
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hu
      simp only [val, hu.1, ih hu.2, mul_zero, add_zero]
  have h0 := hz _ h
  rw [plus_val, scale_val] at h0
  omega

theorem eq_mul (x : ℤ) (w f g : List ℤ) (h : equal w (times f g) = true) :
    val x w = val x f * val x g := by
  rw [← times_val]
  exact equal_sound x _ _ h

theorem bezout (x : ℤ) (w f a b : List ℤ) (k : ℕ)
    (h : equal (plus (times w a) (times f b)) [↑k] = true)
    {p : ℕ} (hf : (p : ℤ) ∣ val x f) (hw : (p : ℤ) ∣ val x w) : p ∣ k := by
  have he := equal_sound x _ _ h
  rw [plus_val, times_val, times_val, val, val, mul_zero, add_zero] at he
  rw [← Int.natCast_dvd_natCast, ← he]
  exact Int.dvd_add (dvd_mul_of_dvd_left hw _) (dvd_mul_of_dvd_left hf _)

def doubleP (a b c d e : List ℤ) :=
  plus (times (times (times b b) c) e) (scale (-1) (times (times a c) (times d d)))

def oddP (b c d e : List ℤ) :=
  plus (times e (times c (times c c))) (scale (-1) (times b (times d (times d d))))

theorem double_val (x : ℤ) (a b c d e f : List ℤ) (h : equal (doubleP a b c d e) f = true) :
    val x b^2 * val x c * val x e - val x a * val x c * val x d^2 = val x f := by
  rw [← equal_sound x _ _ h]
  simp only [doubleP, plus_val, times_val, scale_val]
  ring

theorem odd_val (x : ℤ) (b c d e f : List ℤ) (h : equal (oddP b c d e) f = true) :
    val x e * val x c^3 - val x b * val x d^3 = val x f := by
  rw [← equal_sound x _ _ h]
  simp only [oddP, plus_val, times_val, scale_val]
  ring

end EDS.Poly

namespace EDS.Poly

def translate (k : ℤ) : List ℤ → List ℤ
  | [] => []
  | a::l => plus [a] (times [k,1] (translate k l))

theorem translate_val (x k : ℤ) (l : List ℤ) :
    val x (translate k l) = val (x+k) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [translate, plus_val, times_val, ih]
    simp only [val, mul_zero, add_zero, mul_one, add_comm k x]

def boundOK (D k : ℕ) (l g : List ℤ) : Bool :=
  ((List.range k).all fun x => decide (D < (val x l).natAbs)) &&
  equal (translate k l) g &&
  match g with
  | [] => false
  | a::r => decide ((D : ℤ) < a) && r.all (fun b => decide (0 ≤ b))

theorem bound_sound (D k : ℕ) (l g : List ℤ) (h : boundOK D k l g = true)
    (x : ℤ) (hx : 0 ≤ x) : D < (val x l).natAbs := by
  simp only [boundOK, Bool.and_eq_true] at h
  by_cases hlt : x.toNat < k
  · have hb := of_decide_eq_true (List.all_eq_true.mp h.1.1 x.toNat (List.mem_range.mpr hlt))
    rwa [Int.toNat_of_nonneg hx] at hb
  have hv := equal_sound (x-k) _ _ h.1.2
  rw [translate_val, sub_add_cancel] at hv
  rw [hv]
  cases g with
  | nil => exact False.elim (by simpa using h.2)
  | cons a r =>
    have ha := Bool.and_eq_true_iff.mp h.2
    exact big _ _ _ _ (by omega) (of_decide_eq_true ha.1) ha.2

theorem index_mem (d n : ℕ) (l : List ℕ)
    (h : (List.range n).filter (fun j => decide (4 ≤ j ∧ j ∣ n)) = l)
    (lo : 4 ≤ d) (hi : d < n) (div : d ∣ n) : d ∈ l := by
  rw [← h]
  exact List.mem_filter.mpr ⟨List.mem_range.mpr hi, decide_eq_true ⟨lo, div⟩⟩

theorem prime_mem (p D : ℕ) (l : List ℕ)
    (h : (List.range (D+1)).filter (fun j => decide (j ∣ D ∧ j.Prime)) = l)
    (hD : 0 < D) (hp : p.Prime) (hd : p ∣ D) : p ∈ l := by
  rw [← h]
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hD hd)),
    decide_eq_true ⟨hd, hp⟩⟩

end EDS.Poly
