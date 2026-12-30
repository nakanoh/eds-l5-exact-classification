module
/-
Copyright 2026 Hirofumi Nakano
The definition of IsNonsingularEDS is from the Formal Conjectures Authors,
Copyright 2026, Apache License 2.0. It is reproduced in the EDS namespace.
SPDX-License-Identifier: Apache-2.0
-/
public import Model
public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic

/-! Identification with the division polynomials of the pointed rational curve. -/
@[expose] public section

namespace EDS

/-- The equation is y² - txy + y = x³ - x². -/
def curve (t : ℤ) : WeierstrassCurve ℚ := ⟨-(t : ℚ), -1, 1, 0, 0⟩

theorem curve_delta_pos (t : ℤ) (ht : 4 ≤ t) : 0 < (curve t).Δ := by
  have h : (4 : ℚ) ≤ t := by exact_mod_cast ht
  have hx : 0 ≤ (t : ℚ) - 4 := sub_nonneg.mpr h
  have hd : (curve t).Δ =
      ((t : ℚ) - 4)^4 + 15 * ((t : ℚ) - 4)^3 + 76 * ((t : ℚ) - 4)^2 +
      180 * ((t : ℚ) - 4) + 197 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, curve]
    ring
  rw [hd]
  positivity

theorem curve_delta_ne_zero (t : ℤ) (ht : 4 ≤ t) : (curve t).Δ ≠ 0 :=
  (curve_delta_pos t ht).ne'

theorem curve_equation (t : ℤ) : (curve t).toAffine.Equation 0 0 := by
  simp [curve, WeierstrassCurve.Affine.equation_iff]

/-- Evaluation and integer casting both commute with the normalized EDS construction. -/
theorem W_eq_psi (t i : ℤ) :
    (W t i : ℚ) = ((curve t).ψ i).evalEval 0 0 := by
  change Int.castRingHom ℚ (W t i) =
    Polynomial.evalEvalRingHom 0 0 ((curve t).ψ i)
  unfold W WeierstrassCurve.ψ
  rw [map_normEDS, map_normEDS]
  simp [WeierstrassCurve.ψ₂,
    WeierstrassCurve.Affine.polynomialY, WeierstrassCurve.Ψ₃, WeierstrassCurve.preΨ₄,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, curve]

/-- From FormalConjectures/Wikipedia/EllipticDivisibilitySequence.lean, lines 52–57,
at commit d3dbc6f0a6e87ee69238d653b045db30ca5a6c63. -/
def IsNonsingularEDS (W : ℤ → ℤ) : Prop :=
  IsEllipticDvdSequence W ∧
  W 1 = 1 ∧
  ∃ (E : WeierstrassCurve ℚ) (x y : ℚ),
    E.Δ ≠ 0 ∧ E.toAffine.Equation x y ∧
    ∀ n : ℤ, (W n : ℚ) = (E.ψ n).evalEval x y

theorem W_nonsingular (t : ℤ) (ht : 4 ≤ t) : IsNonsingularEDS (W t) :=
  ⟨W_eds t, W_one t, curve t, 0, 0, curve_delta_ne_zero t ht, curve_equation t, W_eq_psi t⟩

end EDS
