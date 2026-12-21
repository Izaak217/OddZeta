module

import Batteries.Tactic.Lint
public import OddZeta.V3.LevelMotionRotations

/-! # Pairings on the compact part at all levels · v3.0.0

Every array on the consecutive list of off-diagonal rotations can be
obtained by pairing against one vector. This lets us distinguish all
retained sums of opposite rotations, including the half-turn.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.LevelMotion


open Beta (Slot index)
variable {K : Type} [Field K] {n : ℕ}

/-- Marked symplectic data, including invariance under the single rotation. -/
structure Polarization (K : Type) [Field K] (n : ℕ) where
  /-- The marked rotation eigenvalue. -/
  ζ : K
  /-- All non-exceptional eigenvalues are present once. -/
  primitive : IsPrimitiveRoot ζ n
  /-- The alternating pairing in eigen-coordinates. -/
  ψ : Plane K n →ₗ[K] Plane K n →ₗ[K] K
  /-- The pairing is skew-symmetric. -/
  skew : ∀ x y, ψ x y = -ψ y x
  /-- The pairing has zero right kernel. -/
  perfect : ∀ y, (∀ x, ψ x y = 0) → y = 0
  /-- The marked rotation is an isometry. -/
  invariant : ∀ x y, ψ (rotate ζ 1 x) (rotate ζ 1 y) = ψ x y

namespace Polarization

variable (P : Polarization K n)

/-- Every rotation power preserves the marked pairing. -/
theorem invariant_pow (k : ℕ) (x y : Plane K n) :
    P.ψ (rotate P.ζ k x) (rotate P.ζ k y) = P.ψ x y := by
  induction k with
  | zero =>
    have he (v : Plane K n) : rotate P.ζ 0 v = v := by funext a; simp [rotate]
    rw [he, he]
  | succ k ih => rw [Nat.add_comm k 1, ← rotate_add, ← rotate_add, P.invariant, ih]

/-- The adjoint of a rotation is its inverse. -/
theorem adjoint (a : Slot n) (x y : Plane K n) :
    P.ψ (rotate P.ζ (index a) x) y = P.ψ x (rotate P.ζ (index (Beta.opposite a)) y) := by
  rw [← P.invariant_pow (index (Beta.opposite a)) (rotate P.ζ (index a) x) y,
    rotate_add, Beta.index_opposite, rotate_full P.primitive]

/-- The pairing against all selected powers applied to one vector. -/
def read : Module.End K (Plane K n) :=
  LinearMap.pi fun a => P.ψ (rotate P.ζ (start n + (enumerate n a).val) 1)

/-- These pairings can realize an arbitrary tuple of values on the rotations. -/
theorem read_surjective : Function.Surjective P.read := by
  apply LinearMap.injective_iff_surjective.mp
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro y hy
  change y = 0
  apply P.perfect
  intro x
  have hs := (orbit_independent P.primitive).span_eq_top_of_card_eq_finrank'
    ((Fintype.card_congr (enumerate n).symm).trans (Module.finrank_pi K).symm)
  have hx : x ∈ Submodule.span K (Set.range fun a : Fin (2*genus n) =>
      rotate P.ζ (start n+a.val) (1 : Plane K n)) := by rw [hs]; exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨a,rfl⟩ := h
    have he := congrFun (LinearMap.mem_ker.mp hy) ((enumerate n).symm a)
    simp only [read,LinearMap.pi_apply,Equiv.apply_symm_apply] at he
    exact he
  | zero => rw [map_zero, LinearMap.zero_apply]
  | add x z _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
  | smul a x _ hx => rw [map_smul, LinearMap.smul_apply, hx, smul_zero]

/-- Prescribe arbitrary readings on the entire off-diagonal list. -/
theorem prescribe (hn : 3 ≤ n) (c : Slot n → K) :
    ∃ v, ∀ r : Slot n, outer r → P.ψ (rotate P.ζ (index r) 1) v = c r := by
  obtain ⟨v,hv⟩ := P.read_surjective (fun a => c (outerLabel hn (enumerate n a)))
  refine ⟨v,fun r hr => ?_⟩
  obtain ⟨i,hi⟩ := (outerEquiv hn).surjective ⟨r,hr⟩
  have he := congrFun hv ((enumerate n).symm i)
  rw [show r = outerLabel hn i from congrArg Subtype.val hi.symm,index_outer hn]
  simp only [read,LinearMap.pi_apply,Equiv.apply_symm_apply] at he
  exact he

end Polarization
end OddZeta.V3.LevelMotion

#lint+ docBlameThm
