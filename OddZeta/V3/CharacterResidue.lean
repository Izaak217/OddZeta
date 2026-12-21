module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterProjector
public import OddZeta.V3.CharacterCube
public import OddZeta.V3.CharacterPolar
import Mathlib.Tactic.Ring

/-! # The rank-two pullback and its marked entries · v3.0.0

An exact residue sequence is used in each realization. The spectral
projector is applied on the quotient and the inverse image is computed
by linear algebra. The cube functional fixes the lift in the Betti
frame. A Hodge filtration bound places the logarithmic form inside the
pullback. The arithmetic upper entry is recovered from the action on
the same marked frame.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Cube

variable {K E V : Type} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup V] [Module K V] {d : ℕ}

/-- The exact localization sequence with the unit and the marked cube
functional. The twist is implicit in the arithmetic action and periods. -/
structure Residue (K E V : Type) [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup V] [Module K V] (d : ℕ) where
  /-- The filtered torus quotient. -/
  A : Filtered K V d
  /-- The residue map. -/
  res : E →ₗ[K] V
  /-- Surjectivity of the residue. -/
  onto : Function.Surjective res
  /-- Image of the unit generator. -/
  unit : E
  /-- It dies on the relative torus. -/
  zero : res unit = 0
  /-- The only classes with zero residue come from the unit. -/
  ker : ∀ x, res x = 0 → ∃ t : K, x = t • unit
  /-- Pairing with the oriented cube. -/
  row : E →ₗ[K] K
  /-- Evaluation of the volume form. -/
  one : row unit = 1

namespace Residue

variable (D : Residue K E V d)

/-- A lift of the top generator on which the cube coordinate vanishes. -/
def lift : E :=
  let x := Classical.choose (D.onto D.A.generator)
  x - D.row x • D.unit

/-- The corrected lift still maps to the marked generator. -/
theorem res_lift : D.res D.lift = D.A.generator := by
  simp only [lift, map_sub, map_smul, D.zero, smul_zero, sub_zero]
  exact Classical.choose_spec (D.onto D.A.generator)

/-- The lift is normalized at the actual Betti coordinate. -/
theorem row_lift : D.row D.lift = 0 := by
  simp only [lift, map_sub, map_smul, D.one, smul_eq_mul, mul_one, sub_self]

/-- The inverse image defining the two-dimensional summand. -/
def pullback : Submodule K E :=
  (D.A.projector.range).comap D.res

/-- Membership is a condition on the quotient alone. -/
theorem mem_pullback (x : E) :
    x ∈ D.pullback ↔ D.A.projector (D.res x) = D.res x := by
  constructor
  · rintro ⟨y, hy⟩
    rw [← hy, D.A.idempotent]
  · exact fun h => ⟨D.res x, h⟩

/-- The inverse image contains the unit. -/
theorem unit_mem : D.unit ∈ D.pullback :=
  (D.mem_pullback _).mpr (by rw [D.zero, map_zero])

/-- It contains the normalized lift. -/
theorem lift_mem : D.lift ∈ D.pullback :=
  (D.mem_pullback _).mpr (by rw [D.res_lift, Filtered.generator, D.A.idempotent])

/-- Coordinates of any element of the rank-two system. -/
theorem decompose {x : E} (hx : x ∈ D.pullback) :
    x = D.row x • D.unit + D.A.top (D.res x) • D.lift := by
  have hm := (D.mem_pullback x).mp hx
  have h : D.res (x - D.A.top (D.res x) • D.lift) = 0 := by
    rw [map_sub, map_smul, D.res_lift, ← D.A.image, hm, sub_self]
  obtain ⟨t, ht⟩ := D.ker _ h
  have e := congrArg D.row ht
  rw [map_sub, map_smul, D.row_lift, smul_zero, sub_zero, map_smul,
    D.one, smul_eq_mul, mul_one] at e
  rw [e]
  exact sub_eq_iff_eq_add.mp ht

/-- These are independent coordinates even if the cube period vanishes. -/
theorem coordinates (x y : K) :
    D.row (x • D.unit + y • D.lift) = x ∧
    D.A.top (D.res (x • D.unit + y • D.lift)) = y := by
  simp only [map_add, map_smul, D.one, D.zero, D.row_lift, D.res_lift, D.A.generator_top,
    smul_eq_mul, mul_one, mul_zero, smul_zero, add_zero, zero_add, and_self]

/-- A class at Hodge level d+1 has no component in the lower part of
the residue. This only needs preservation of the filtration and the top
bound on its kernel. -/
theorem hodge_mem (F : Submodule K V) (stable : ∀ v ∈ F, D.A.P v ∈ F)
    (bound : ∀ v ∈ F, D.A.top v = 0 → v = 0) {x : E} (hx : D.res x ∈ F) :
    x ∈ D.pullback := by
  have hs : ∀ n v, v ∈ F → numerator D.A.P D.A.val n v ∈ F := by
    intro n
    induction n with
    | zero => exact fun _ hv => hv
    | succ n ih =>
      intro v hv
      rw [numerator_succ]
      exact ih _ (F.sub_mem (stable v hv) (F.smul_mem _ hv))
  have hp : D.A.projector (D.res x) ∈ F := F.smul_mem _ (hs d _ hx)
  rw [D.mem_pullback, ← sub_eq_zero]
  apply bound _ (F.sub_mem hp hx)
  rw [map_sub, D.A.top_projector, sub_self]

end Residue

/-- The marked action in a realization. Equivariance of the quotient
power map suffices, however the ambient relative system need not carry
a lift of it. -/
structure Action {G : Type} [Group G] (D : Residue K E V d) (δ : G → K) where
  /-- Action on the original relative system. -/
  act : G → Module.End K E
  /-- Group law on the original space. -/
  comp : ∀ g h x, act (g*h) x = act g (act h x)
  /-- The unit is invariant. -/
  unit : ∀ g, act g D.unit = D.unit
  /-- Action on the residue quotient. -/
  quot : G → Module.End K V
  /-- Compatibility with localization. -/
  res : ∀ g x, D.res (act g x) = quot g (D.res x)
  /-- Equivariance of the power pullback. -/
  commute : ∀ g v, quot g (D.A.P v) = D.A.P (quot g v)
  /-- Character on the twisted top quotient. -/
  top : ∀ g v, D.A.top (quot g v) = δ g * D.A.top v

namespace Action

variable {G : Type} [Group G] {D : Residue K E V d} {δ : G → K} (U : Action D δ)

/-- The arithmetic upper entry in the marked lift. -/
def entry (g : G) : K := D.row (U.act g D.lift)

/-- The entire second column follows from the quotient and the unit. -/
theorem second (g : G) :
    U.act g D.lift = U.entry g • D.unit + δ g • D.lift := by
  have h : D.res (U.act g D.lift) = δ g • D.A.generator := by
    rw [U.res, D.res_lift, D.A.generator_action _ (δ g) (U.commute g) (U.top g)]
  have hm : U.act g D.lift ∈ D.pullback := by
    rw [D.mem_pullback, h, map_smul, Filtered.generator, D.A.idempotent]
  have he := D.decompose hm
  rw [h, map_smul, D.A.generator_top, smul_eq_mul, mul_one] at he
  exact he

/-- The arithmetic entry really is a cocycle of the required convention. -/
theorem entry_mul (g h : G) : U.entry (g * h) = U.entry h + U.entry g * δ h := by
  rw [entry, U.comp, U.second h, map_add, map_smul, U.unit, map_smul, map_add, map_smul,
    map_smul, D.one, smul_eq_mul, mul_one, smul_eq_mul, mul_comm (δ h)]
  rfl

/-- The cube row after transport is the pair with the computed entry. -/
theorem row_transport (g : G) (x y : K) :
    D.row (U.act g (x • D.unit + y • D.lift)) = x + y * U.entry g := by
  rw [map_add, map_smul, U.unit, map_smul, map_add, map_smul, map_smul, D.one,
    smul_eq_mul, mul_one, smul_eq_mul]
  rfl

end Action

/-- Hodge and de Rham input on the ambient relative cohomology. -/
structure Form {E V : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    (D : Residue ℂ E V d) (z : ℂ) where
  /-- The logarithmic rational form transported to the Betti space. -/
  omega : E
  /-- Top Hodge filtration on the twisted residue. -/
  F : Submodule ℂ V
  /-- The power operation preserves the Hodge filtration. -/
  stable : ∀ v ∈ F, D.A.P v ∈ F
  /-- The lower steps have Hodge levels at most d. -/
  bound : ∀ v ∈ F, D.A.top v = 0 → v = 0
  /-- Logarithmicity of the form puts its residue in the top filtration. -/
  hodge : D.res omega ∈ F
  /-- Ordered torus marking, including the Tate twist. -/
  top : D.A.top (D.res omega) = tau ^ (d+1)
  /-- Pairing with the oriented real cube by integration. -/
  eval : D.row omega = period (d+1) z

namespace Form

variable {E V : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  {D : Residue ℂ E V d} {f : ℕ} [NeZero f] {a : ZMod f}
  (U : Form D (ZMod.stdAddChar a))

/-- The actual higher-weight comparison in the normalized Betti frame. -/
theorem column (hd : 1 < d+1) :
    U.omega = HurwitzZeta.expZeta (ZMod.toAddCircle a) (d+1 : ℕ) • D.unit +
      tau ^ (d+1) • D.lift := by
  have h := D.decompose (D.hodge_mem U.F U.stable U.bound U.hodge)
  rwa [U.eval, U.top, period_eq _ hd] at h

/-- Normalizing at the chosen Betti lift retains the exact complex value. -/
theorem evaluation (hd : 1 < d+1) :
    D.row U.omega = HurwitzZeta.expZeta (ZMod.toAddCircle a) (d+1 : ℕ) := by
  rw [U.column hd]
  exact (D.coordinates _ _).1

end Form

end OddZeta.V3.Character.Cube

#lint+ docBlameThm

