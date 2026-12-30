module
public import DoubleModel
public import Table

/-! At t = 4, two seven-term windows alternate modulo nine under doubling. -/
@[expose] public section
namespace EDS
namespace Window

private def block (m a b c d e f g : ℤ) : Prop :=
  W 4 (m-3) ≡ a [ZMOD 9] ∧ W 4 (m-2) ≡ b [ZMOD 9] ∧
  W 4 (m-1) ≡ c [ZMOD 9] ∧ W 4 m ≡ d [ZMOD 9] ∧
  W 4 (m+1) ≡ e [ZMOD 9] ∧ W 4 (m+2) ≡ f [ZMOD 9] ∧ W 4 (m+3) ≡ g [ZMOD 9]

private def o (a b c d : ℤ) := d * b^3 - a*c^3
private def v (a b c d e : ℤ) := b^2*c*e - a*c*d^2

private theorem odd_step (i : ℤ) {a b c d : ℤ}
    (ha : W 4 (i-1) ≡ a [ZMOD 9]) (hb : W 4 i ≡ b [ZMOD 9])
    (hc : W 4 (i+1) ≡ c [ZMOD 9]) (hd : W 4 (i+2) ≡ d [ZMOD 9]) :
    W 4 (2*i+1) ≡ o a b c d [ZMOD 9] := by
  rw [W_odd]
  exact (hd.mul (hb.pow 3)).sub (ha.mul (hc.pow 3))

private theorem even_step (i : ℤ) {a b c d e : ℤ}
    (ha : W 4 (i-2) ≡ a [ZMOD 9]) (hb : W 4 (i-1) ≡ b [ZMOD 9])
    (hc : W 4 i ≡ c [ZMOD 9]) (hd : W 4 (i+1) ≡ d [ZMOD 9])
    (he : W 4 (i+2) ≡ e [ZMOD 9]) :
    W 4 (2*i) ≡ v a b c d e [ZMOD 9] := by
  rw [W_even]
  exact (((hb.pow 2).mul hc).mul he).sub ((ha.mul hc).mul (hd.pow 2))

private theorem advance {m a b c d e f g : ℤ} (h : block m a b c d e f g) :
    block (2*m) (o a b c d % 9) (v a b c d e % 9) (o b c d e % 9)
      (v b c d e f % 9) (o c d e f % 9) (v c d e f g % 9) (o d e f g % 9) := by
  obtain ⟨ha,hb,hc,hd,he,hf,hg⟩ := h
  have hb' : W 4 (m-1-1) ≡ b [ZMOD 9] := by rwa [show m-1-1=m-2 by ring]
  have hd' : W 4 (m-1+1) ≡ d [ZMOD 9] := by rwa [sub_add_cancel]
  have he' : W 4 (m-1+2) ≡ e [ZMOD 9] := by rwa [show m-1+2=m+1 by ring]
  have hd'' : W 4 (m+1-1) ≡ d [ZMOD 9] := by rwa [add_sub_cancel_right]
  have hf' : W 4 (m+1+1) ≡ f [ZMOD 9] := by rwa [show m+1+1=m+2 by ring]
  have hg' : W 4 (m+1+2) ≡ g [ZMOD 9] := by rwa [show m+1+2=m+3 by ring]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [show 2*m-3=2*(m-2)+1 by ring]
    exact (odd_step _ (by rwa [show m-2-1=m-3 by ring]) hb
      (by rwa [show m-2+1=m-1 by ring]) (by rwa [sub_add_cancel])).trans
      (Int.mod_modEq _ _).symm
  · rw [show 2*m-2=2*(m-1) by ring]
    exact (even_step _ (by rwa [show m-1-2=m-3 by ring]) hb' hc hd' he').trans
      (Int.mod_modEq _ _).symm
  · rw [show 2*m-1=2*(m-1)+1 by ring]
    exact (odd_step _ hb' hc hd' he').trans (Int.mod_modEq _ _).symm
  · exact (even_step _ hb hc hd he hf).trans (Int.mod_modEq _ _).symm
  · exact (odd_step _ hc hd he hf).trans (Int.mod_modEq _ _).symm
  · rw [show 2*m+2=2*(m+1) by ring]
    exact (even_step _ (by rwa [show m+1-2=m-1 by ring]) hd'' he hf' hg').trans
      (Int.mod_modEq _ _).symm
  · rw [show 2*m+3=2*(m+1)+1 by ring]
    exact (odd_step _ hd'' he hf' hg').trans (Int.mod_modEq _ _).symm

open Table in
private theorem states (k : ℕ) (hk : 3 ≤ k) :
    block (2^k) 4 5 5 3 1 1 8 ∨ block (2^k) 1 8 8 6 4 4 5 := by
  induction k, hk using Nat.le_induction with
  | base =>
    left
    norm_num only [block, Int.reducePow, Int.reduceAdd, Int.reduceSub]
    rw [tab5, tab6, tab7, tab8, tab9, tab10, tab11]
    decide +kernel
  | succ k _ ih =>
    rw [pow_succ']
    rcases ih with h | h
    · exact Or.inr (advance h)
    · exact Or.inl (advance h)

end Window

theorem four_mod (k : ℕ) (hk : 3 ≤ k) : Qd 4 ((2 : ℤ)^k) ≡ 2 [ZMOD 9] := by
  unfold Qd
  rcases Window.states k hk with ⟨_,hb,hc,_,he,hf,_⟩ | ⟨_,hb,hc,_,he,hf,_⟩ <;>
    exact (((hc.pow 2).mul hf).sub (hb.mul (he.pow 2))).trans (by decide)

end EDS
