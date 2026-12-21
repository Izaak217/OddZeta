module

import Batteries.Tactic.Lint
public import OddZeta.V3.EllipticJoint
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Pairing calculation on a punctured elliptic curve · v3.0.0

The marked pairing of closed cycles with a relative path between
the poles restricts on compact cycles to a nonzero multiple of the
alternating area form. Pairing the puncture part with the endpoint
direction reads the corresponding puncture coordinate. We leave the
pairing of a compact lift with the endpoint direction arbitrary.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Elliptic

/-- The puncture labels selected for the path to point `j`. -/
abbrev Poles {D : Type} [LinearOrder D] (j : D) := {k : D // j ≤ k}

/-- The marked relative homology coordinates of one punctured path system. -/
abbrev PathRow (K P : Type) := K × V K × (P → K)

/-- The marked relative homology coordinates of the compact dual pole path. -/
abbrev PoleRow (K : Type) := K × V K

/-- A marked pairing restricted to a single pole pair. -/
structure PolePair (K : Type) [Field K] {P : Type} (k : P) where
  /-- Closed punctured cycles paired with compact relative cycles. -/
  B : (V K × (P → K)) →ₗ[K] (PoleRow K →ₗ[K] K)
  /-- Normalization of the alternating form. -/
  α : K
  /-- The compact alternating pairing is nondegenerate. -/
  hα : α ≠ 0
  /-- Normalization of the puncture coordinate. -/
  β : K
  /-- The puncture pairs nontrivially with its endpoint direction. -/
  hβ : β ≠ 0
  /-- Compact cycles on the dual side annihilate the puncture part. -/
  absolute : ∀ v w u, B (v,w) (0,u) = α * Period.area v u
  /-- Only the corresponding puncture pairs with this endpoint. -/
  puncture : ∀ w, B (0,w) (1,0) = β * w k

namespace PolePair

variable {K P : Type} [Field K] {k : P} (B : PolePair K k)

/-- The change on a lifted pole path splits into the puncture increment
and the area pairing. The unspecified compact lift cancels. -/
theorem change_pairing (v u : V K) (w w' : P → K) :
    B.B (v,w') (1,u) = B.B (v,w) (1,0) + B.β * (w' k-w k) + B.α * Period.area v u := by
  have hu : ((1,u) : PoleRow K) = (1,0) + (0,u) := by ext <;> simp
  have hw : ((v,w') : V K × (P → K)) = (v,w) + (0,w'-w) := by
    ext <;> simp
  rw [hu, map_add, B.absolute, hw, map_add, LinearMap.add_apply, B.puncture, Pi.sub_apply]

/-- The unit in the Tate line is forced by fixing the compact planes. -/
theorem tate_fixed {a : K}
    (h : ∀ v u : V K, ∃ w : P → K, B.B (v,w) (0,u) = a * B.B (v,0) (0,u)) :
    a = 1 := by
  obtain ⟨w,hw⟩ := h (1,0) (0,1)
  rw [B.absolute, B.absolute] at hw
  have he : Period.area ((1,0) : V K) (0,1) = 1 := by simp [Period.area]
  rw [he, mul_one] at hw
  exact mul_right_cancel₀ B.hα (hw.symm.trans (one_mul _).symm)

/-- Scale converting the marked central coordinate to the common bracket convention. -/
def normalizer : K := B.β / (2*B.α)

variable [CharZero K]

/-- Passing to the bracket normalization never loses a coordinate. -/
theorem normalizer_ne : B.normalizer ≠ 0 :=
  div_ne_zero B.hβ (mul_ne_zero (by norm_num) B.hα)

/-- Pairing invariance and the doubled endpoint give the cross term in the lifted action. -/
theorem normalize (v x : V K) (w w' : P → K)
    (h : B.B (v,w') (1,(2 : ℕ) • x) = B.B (v,w) (1,0)) :
    B.normalizer * (w' k - w k) = Period.area x v := by
  rw [B.change_pairing, add_assoc, add_eq_left] at h
  have he : B.β * (w' k - w k) = (2*B.α) * Period.area x v := by
    rw [eq_neg_of_add_eq_zero_left h]
    simp only [Period.area, two_nsmul, Prod.fst_add, Prod.snd_add]
    ring
  rw [normalizer, div_mul_eq_mul_div, he,
    mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) B.hα)]

end PolePair

end OddZeta.V3.Elliptic

#lint+ docBlameThm
