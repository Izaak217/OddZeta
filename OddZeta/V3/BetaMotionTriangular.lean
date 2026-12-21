module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaMotionMatrix

/-! # The filtration for a triangular mixed Tate coefficient family · v3.0.0

An ordered basis with lower triangular action and Tate characters on
the diagonal suffices. The diagonal weights are unrestricted integers
and may repeat. The pure kernel is required to fix the Tate line.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta

namespace Triangular

variable {Γ K : Type} [Group Γ] [Field K] {n : ℕ}
    {σ : Γ →* Matrix (Fin n) (Fin n) K} {τ : Γ →* Kˣ}

/-- The marked triangular old representation with arbitrary Tate diagonal weights. -/
structure Old (σ : Γ →* Matrix (Fin n) (Fin n) K) (τ : Γ →* Kˣ) where
  /-- Weight on each diagonal slot. -/
  w : Fin n → ℤ
  /-- No entries above the diagonal. -/
  lower : ∀ g i j, i < j → σ g i j = 0
  /-- Precisely the indicated Tate powers on the diagonal. -/
  diagonal : ∀ g i, σ g i i = ((τ g ^ w i : Kˣ) : K)

namespace Old

variable (U : Old σ τ)

include U in
/-- Fixing the Tate multiplier leaves a strictly triangular increment. -/
theorem initial {g : Γ} (hg : τ g = 1) : σ g-1 ∈ layer K n 0 := by
  intro i j h
  rw [Matrix.sub_apply, Matrix.one_apply]
  rcases (h.resolve_right (Nat.not_lt_zero _)).eq_or_lt with rfl|hij
  · rw [U.diagonal, hg, one_zpow, Units.val_one, ite_eq_left rfl, sub_self]
  · rw [U.lower _ _ _ hij, ite_eq_right hij.ne, sub_zero]

/-- Conjugation on each associated graded slot is a single Tate power. -/
theorem graded (d : ℕ) (g : Γ) {a : Matrix (Fin n) (Fin n) K} (ha : a ∈ layer K n d) :
    adjoint K σ g a - ((τ g ^ weight U.w d : Kˣ) : K) • a ∈ layer K n (d+1) := by
  intro i j h
  change (σ g * a * σ g⁻¹ - ((τ g ^ weight U.w d : Kˣ) : K) • a) i j = 0
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    leading ha _ _ (U.lower g) (U.lower g⁻¹) i j h]
  by_cases hz : i ≤ j ∨ position i j < d
  · rw [ha i j hz, mul_zero, zero_mul, mul_zero, sub_zero]
  have hd : d = position i j := by omega
  rw [hd, weight_position, U.diagonal, U.diagonal, map_inv, zpow_sub,
    inv_zpow, Units.val_mul, mul_right_comm, sub_self]

/-- All filtration hypotheses follow from the triangular matrices. -/
def layers (N : Subgroup Γ) (h : ∀ g ∈ N, τ g = 1) : TateLayers N σ τ where
  depth := n*n
  layer := layer K n
  down := down
  final := final
  initial g hg := U.initial (h g hg)
  mul _ _ ha _ hb := product ha hb
  weight := weight U.w
  graded d g _ ha := U.graded d g ha

end Old

end Triangular

end OddZeta.V3.Beta

#lint+ docBlameThm
