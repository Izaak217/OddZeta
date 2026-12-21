module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaMotionPoles
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # The relative pairing and its contribution to a lifted row · v3.0.0

The closed part of a punctured path system pairs with the relative
cycle joining two punctures. Its restriction to compact cycles is the
symplectic form, up to scalar. In the difference of two lifted
readings the unspecified endpoint pairing of a compact lift cancels.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta

/-- All pole labels retained on the path to one endpoint. -/
abbrev Punct (n : ℕ) {D : Type} [LinearOrder D] (j : D) :=
  {b : D × Slot n // j < b.1 ∨ (j = b.1 ∧ 2 * index b.2 < n)}

/-- The homological coordinates of a single path with all its punctures. -/
abbrev PathRow (K : Type) (n : ℕ) {D : Type} [LinearOrder D] (j : D) :=
  K × Plane K n × (Punct n j → K)

/-- The homological coordinates of the relative cycle between two poles. -/
abbrev PoleRow (K : Type) (n : ℕ) := K × Plane K n

variable {K L : Type} [Field K] {n : ℕ} {P : Polarization K n}

/-- The pairing with one chosen pole path in coordinates. -/
structure Pairing (P : Polarization K n) (k : L) where
  /-- Closed punctured cycles against the relative compact system. -/
  B : (Plane K n × (L → K)) →ₗ[K] PoleRow K n →ₗ[K] K
  /-- The multiplier of the compact pairing. -/
  α : K
  /-- Nondegeneracy of the compact restriction. -/
  hα : α ≠ 0
  /-- The marked residue normalization. -/
  β : K
  /-- The selected antisymmetric puncture has nonzero pairing. -/
  hβ : β ≠ 0
  /-- On compact cycles the pairing is a multiple of the polarization. -/
  absolute : ∀ v w u, B (v,w) (0,u) = α * P.ψ v u
  /-- A pole difference pairs only with its corresponding puncture. -/
  puncture : ∀ w, B (0,w) (1,0) = β * w k

namespace Pairing

variable {k : L} (B : Pairing P k)

/-- The sum of the compact pairing and the puncture increment accounts
for the entire difference, without choosing a canonical splitting. -/
theorem change (v u : Plane K n) (w w' : L → K) :
    B.B (v,w') (1,u) = B.B (v,w) (1,0) + B.β * (w' k-w k) + B.α * P.ψ v u := by
  have hu : ((1,u) : PoleRow K n) = (1,0) + (0,u) := by ext <;> simp
  have hw : ((v,w') : Plane K n × (L → K)) = (v,w) + (0,w'-w) := by
    ext <;> simp
  rw [hu,map_add,B.absolute,hw,map_add,LinearMap.add_apply,B.puncture,Pi.sub_apply]

/-- A compact identity action forces the Tate pairing multiplier to be one. -/
theorem fixed (r : Slot n) {a : K} (h : ∀ v u, ∃ w, B.B (v,w) (0,u) =
    a * B.B (v,0) (0,u)) : a = 1 := by
  by_contra hn
  have he : (1 : Plane K n) = 0 := by
    apply P.perfect
    intro v
    obtain ⟨w,hw⟩ := h v 1
    rw [B.absolute,B.absolute] at hw
    by_contra hz
    exact hn (mul_right_cancel₀ (mul_ne_zero B.hα hz) (hw.symm.trans (one_mul _).symm))
  exact one_ne_zero (show (1 : K) = 0 from congrFun he r)

/-- The scale used only during the calculation of the group law. -/
def normalizer : K := B.β / (2*B.α)

variable [CharZero K]

/-- All coordinates can be restored to their given normalizations. -/
theorem normalizer_ne : B.normalizer ≠ 0 :=
  div_ne_zero B.hβ (mul_ne_zero (by norm_num) B.hα)

/-- Invariance against the doubled pole endpoint gives the symplectic term. -/
theorem normalize (v x : Plane K n) (w w' : L → K)
    (h : B.B (v,w') (1,(2 : ℕ) • x) = B.B (v,w) (1,0)) :
    B.normalizer * (w' k - w k) = P.ψ x v := by
  rw [B.change,add_assoc,add_eq_left] at h
  have he : B.β * (w' k - w k) = (2*B.α) * P.ψ x v := by
    rw [eq_neg_of_add_eq_zero_left h,two_nsmul,map_add,P.skew v x]
    ring
  rw [normalizer,div_mul_eq_mul_div,he,mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) B.hα)]

end Pairing
end OddZeta.V3.Beta

#lint+ docBlameThm
