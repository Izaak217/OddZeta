module

import Batteries.Tactic.Lint
public import OddZeta.V3.LevelMotionPolarization
import Mathlib.Tactic.Abel

/-! # A fixed chain between the two base points · v3.0.0

In relative homology choose any chain from the involuted base
point to the base point. Correct it by a compact cycle to make it
rotation invariant. This gives the same class as averaging and
makes its arithmetic invariance a consequence of uniqueness.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.LevelMotion


open Module

variable {Γ K D : Type} [Group Γ] [Field K] {n : ℕ}
    {P : Polarization K n} {ρ : Γ →* End K (Plane K n)} {x : Γ → D → Plane K n}

/-- Relative homology on the full set of endpoints, its compact
submodule and the geometric maps on the chosen lifts. -/
structure Chains (P : Polarization K n) (ρ : Γ →* End K (Plane K n))
    (x : Γ → D → Plane K n) where
  /-- The simultaneous relative homology. -/
  Y : Type
  /-- The additive group of relative homology. -/
  [add : AddCommGroup Y]
  /-- Its coefficient space structure. -/
  [space : Module K Y]
  /-- Inclusion of compact homology. -/
  incl : Plane K n →ₗ[K] Y
  /-- Injectivity in the relative sequence. -/
  faithful : Function.Injective incl
  /-- The arithmetic action on relative homology. -/
  act : Γ →* End K Y
  /-- The marked rotation. -/
  rot : End K Y
  /-- The hyperelliptic involution. -/
  inv : End K Y
  /-- A chain from the involuted base point to the base point. -/
  base : Y
  /-- The endpoint paths in the chosen marking. -/
  path : D → Y
  /-- Equivariance of the absolute subspace. -/
  compact : ∀ g v, act g (incl v) = incl (ρ g v)
  /-- Eigenbasis of the rotation on that subspace. -/
  eigen : ∀ v, rot (incl v) = incl (rotate P.ζ 1 v)
  /-- The involution is negative on compact homology. -/
  negative : ∀ v, inv (incl v) = -incl v
  /-- Rotations are defined over the ground field. -/
  commute : ∀ g, Commute (act g) rot
  /-- The involution is defined over the same field. -/
  involution : ∀ g, Commute (act g) inv
  /-- Rotation fixes both base points. -/
  base_rot : ∃ v, rot base = base + incl v
  /-- The arithmetic action fixes both base points. -/
  base_act : ∀ g, ∃ v, act g base = base + incl v
  /-- The compact displacement of each of the marked paths. -/
  displacement : ∀ g j, act g (path j) = path j + incl (x g j)

attribute [instance] Chains.add Chains.space

namespace Chains

variable (C : Chains P ρ x)

/-- The compact rotation minus the identity is invertible. -/
theorem solve (P : Polarization K n) (v : Plane K n) :
    ∃ y, v + rotate P.ζ 1 y = y := by
  have hi : Function.Injective (1-rotate P.ζ 1 : End K (Plane K n)) := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro y hy
    exact no_fixed P.primitive (sub_eq_zero.mp (show y-rotate P.ζ 1 y = 0 from hy)).symm
  obtain ⟨y,hy⟩ := LinearMap.injective_iff_surjective.mp hi v
  change y-rotate P.ζ 1 y = v at hy
  exact ⟨y,by rw [← hy,sub_add_cancel]⟩

/-- The unique rotation-invariant representative with the prescribed boundary exists. -/
theorem correction : ∃ v, C.rot (C.base + C.incl v) = C.base + C.incl v := by
  obtain ⟨w,hw⟩ := C.base_rot
  obtain ⟨v,hv⟩ := solve P w
  exact ⟨v,by rw [map_add,hw,C.eigen,add_assoc,← map_add,hv]⟩

/-- The base chain corrected by an absolute class. -/
def bridge : C.Y := C.base + C.incl C.correction.choose

/-- This corrected chain is rotation invariant. -/
theorem bridge_rot : C.rot C.bridge = C.bridge := C.correction.choose_spec

/-- An invariant relative class has no further invariant compact correction. -/
theorem unique {v : Plane K n} (h : C.rot (C.bridge+C.incl v) = C.bridge+C.incl v) :
    v = 0 := by
  rw [map_add,C.bridge_rot,C.eigen] at h
  exact no_fixed P.primitive (C.faithful (add_left_cancel h))

/-- The corrected base chain is automatically fixed by the whole Galois action. -/
theorem bridge_act (g : Γ) : C.act g C.bridge = C.bridge := by
  obtain ⟨w,hw⟩ := C.base_act g
  let v := C.correction.choose
  have he : C.act g C.bridge = C.bridge + C.incl (w+ρ g v-v) := by
    rw [bridge,map_add,hw,C.compact,map_sub,map_add]
    unfold v
    abel
  have hi : C.rot (C.act g C.bridge) = C.act g C.bridge := by
    rw [← mul_apply_eq_comp,← (C.commute g).eq,mul_apply_eq_comp,C.bridge_rot]
  rw [he] at hi
  rw [he,C.unique hi,map_zero,add_zero]

end Chains
end OddZeta.V3.LevelMotion

#lint+ docBlameThm
