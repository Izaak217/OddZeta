module

import Batteries.Tactic.Lint
public import OddZeta.V3.LevelMotionChains
import Mathlib.Tactic.Abel

/-! # Arithmetic displacement of the dual puncture paths · v3.0.0

The bridge contributes no displacement. The involution negates
the compact summand, so every dual path has exactly twice the
rotated displacement of the corresponding original path. These
identities are proved on the full arithmetic group.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.LevelMotion


open Module
open Beta (Slot index)

variable {Γ K D : Type} [Group Γ] [Field K] {n : ℕ}
    {P : Polarization K n} {ρ : Γ →* End K (Plane K n)} {x : Γ → D → Plane K n}

namespace Chains

variable (C : Chains P ρ x)

/-- The full rotation action on the compact subspace. -/
theorem eigen_pow (k : ℕ) (v : Plane K n) :
    (C.rot^k) (C.incl v) = C.incl (rotate P.ζ k v) := by
  induction k with
  | zero =>
    have he : rotate P.ζ 0 v = v := by funext a; simp [rotate]
    rw [pow_zero,one_apply_eq_self,he]
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,C.eigen,rotate_add,Nat.add_comm 1 k]

/-- The Galois action commutes with every rotation power. -/
theorem act_rot (g : Γ) (k : ℕ) (v : C.Y) :
    C.act g ((C.rot^k) v) = (C.rot^k) (C.act g v) := by
  rw [← mul_apply_eq_comp,((C.commute g).pow_right k).eq,mul_apply_eq_comp]

include C in
/-- Equivariance on compact coordinates follows by restriction. -/
theorem compact_rot (g : Γ) (k : ℕ) (v : Plane K n) :
    ρ g (rotate P.ζ k v) = rotate P.ζ k (ρ g v) := by
  apply C.faithful
  rw [← C.compact,← C.eigen_pow,C.act_rot,C.compact,C.eigen_pow]

include C in
/-- The original compact entries are a crossed cocycle. -/
theorem crossed (g h : Γ) (j : D) :
    x (g*h) j = x g j + ρ g (x h j) := by
  apply C.faithful
  apply add_left_cancel (a := C.path j)
  rw [← C.displacement,map_mul,mul_apply_eq_comp,C.displacement,map_add,C.displacement,
    C.compact,add_assoc,← map_add]

/-- Relative class joining a puncture to its conjugate under the involution. -/
def dual (j : D) (r : Slot n) : C.Y :=
  (C.rot^index r) (C.path j) - C.inv ((C.rot^index r) (C.path j)) + C.bridge

/-- Exact displacement of a dual puncture path in the full relative space. -/
theorem double (g : Γ) (j : D) (r : Slot n) :
    C.act g (C.dual j r) = C.dual j r + C.incl ((2 : ℕ) • rotate P.ζ (index r) (x g j)) := by
  have he (v : C.Y) : C.act g (C.inv v) = C.inv (C.act g v) := by
    rw [← mul_apply_eq_comp,(C.involution g).eq,mul_apply_eq_comp]
  rw [dual,map_add,map_sub,he,C.act_rot,C.displacement,map_add,C.eigen_pow,
    map_add C.inv,C.negative,C.bridge_act,two_nsmul,map_add]
  abel

end Chains
end OddZeta.V3.LevelMotion

#lint+ docBlameThm
