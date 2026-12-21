module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticSpace
import Mathlib.Tactic.Ring

/-! # The unit dual path and the residue normalization · v3.0.0

Here the path goes from the involuted moving point to infinity.
Its displacement is a single marked compact vector. The factor two
in the geometric residues is recorded in the scalar for the selected
puncture and does not double this path.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic


variable {K V L : Type} [Field K] [AddCommGroup V] [Module K V] {P : Form K V}

/-- The pairing with one chosen pole path in coordinates. -/
structure Pairing (P : Form K V) (k : L) where
  /-- Closed punctured cycles against the relative compact system. -/
  B : (V × (L → K)) →ₗ[K] PoleRow K V →ₗ[K] K
  /-- The multiplier of the compact pairing. -/
  α : K
  /-- Nondegeneracy of the compact restriction. -/
  hα : α ≠ 0
  /-- The marked residue normalization. -/
  β : K
  /-- The selected puncture has nonzero pairing. -/
  hβ : β ≠ 0
  /-- On compact cycles the pairing is a multiple of the polarization. -/
  absolute : ∀ v w u, B (v,w) (0,u) = α * P.ψ v u
  /-- A pole difference pairs only with its corresponding puncture. -/
  puncture : ∀ w, B (0,w) (1,0) = β * w k

namespace Pairing

variable {k : L} (B : Pairing P k)

/-- The sum of the compact pairing and the puncture increment accounts
for the entire difference, without choosing a canonical splitting. -/
theorem change (v u : V) (w w' : L → K) :
    B.B (v,w') (1,u) = B.B (v,w) (1,0) + B.β * (w' k-w k) + B.α * P.ψ v u := by
  have hu : ((1,u) : PoleRow K V) = (1,0) + (0,u) := by ext <;> simp
  have hw : ((v,w') : V × (L → K)) = (v,w) + (0,w'-w) := by
    ext <;> simp
  rw [hu,map_add,B.absolute,hw,map_add,LinearMap.add_apply,B.puncture,Pi.sub_apply]

/-- The scale used only during the calculation of the group law. -/
def normalizer : K := B.β / B.α

/-- All coordinates can be restored to their given normalizations. -/
theorem normalizer_ne : B.normalizer ≠ 0 :=
  div_ne_zero B.hβ B.hα

/-- Pairing of the chosen compact lift against the chosen relative
path, normalized in the same way as the residue coordinate. -/
def tilt : V →ₗ[K] K where
  toFun v := B.B (v,0) (1,0) / B.α
  map_add' v w := by
    rw [show ((v+w,0) : V × (L → K)) = (v,0)+(w,0) by simp,
      map_add,LinearMap.add_apply,add_div]
  map_smul' t v := by
    rw [show ((t • v,0) : V × (L → K)) = t • (v,0) by simp,
      map_smul,LinearMap.smul_apply,smul_eq_mul,RingHom.id_apply,smul_eq_mul,mul_div_assoc]

/-- Corrected scalar coordinate of a closed lift. -/
def read (v : V) (w : L → K) := B.normalizer * w k + B.tilt v

/-- Computation at an arbitrary unit pole displacement. -/
theorem value (v u : V) (w : L → K) :
    B.B (v,w) (1,u) = B.α * (B.read v w - P.ψ u v) := by
  rw [B.change v _ 0,P.skew v u,Pi.zero_apply,sub_zero]
  change _ = B.α * (B.β/B.α * w k + B.B (v,0) (1,0)/B.α - _)
  rw [mul_sub,mul_add B.α,← mul_assoc,mul_div_cancel₀ _ B.hα,
    mul_div_cancel₀ _ B.hα]
  ring

/-- Equivariance determines the complete reading of each closed lift.
This holds for any linear action on the compact layer. -/
theorem normalize (v v' u : V) (w w' : L → K) (t : K)
    (h : B.B (v',w') (1,u) = t * B.B (v,w) (1,0)) :
    B.read v' w' = t * B.read v w + P.ψ u v' := by
  have hv := B.value v 0 w
  rw [map_zero,LinearMap.zero_apply,sub_zero] at hv
  rw [B.value,hv,mul_left_comm t] at h
  exact sub_eq_iff_eq_add.mp (mul_left_cancel₀ B.hα h)

end Pairing
end OddZeta.V3.Symplectic

#lint+ docBlameThm
