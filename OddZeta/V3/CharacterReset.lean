module

import Batteries.Tactic.Lint
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Ring

/-! # The face suspension and commuting resets · v3.0.0

The pointwise geometry is over an arbitrary coefficient field. The
selected summand in cohomology is treated separately, using the ordered
list of face labels. This construction uses pairs of coordinates with
product equal to a face equation, so the whole boundary is not assumed
to be a single smooth divisor.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Cube.Suspension

variable {K I Y : Type} [Field K] {f : I → Y → K}

/-- Points of the suspension over the given face functions. -/
structure Space (f : I → Y → K) where
  /-- The base point. -/
  base : Y
  /-- First coordinate at every face. -/
  u : I → K
  /-- Second coordinate at every face. -/
  v : I → K
  /-- Their product is the marked face equation. -/
  prod : ∀ i, u i * v i = f i base

/-- The coordinates determine the suspension point. -/
theorem Space.ext {x y : Space f} (hb : x.base = y.base) (hu : x.u = y.u) (hv : x.v = y.v) :
    x = y := by
  cases x
  cases y
  simp_all

/-- The boundary is the entire inverse image of the union of faces. -/
def boundary (x : Space f) : Prop := ∃ i, f i x.base = 0

/-- Its two components over a face have exactly the indicated labels. -/
theorem boundary_iff (x : Space f) :
    boundary x ↔ ∃ i, x.u i = 0 ∨ x.v i = 0 := by
  simp only [boundary, ← x.prod, mul_eq_zero]

/-- Complement of the first components. -/
abbrev Open (f : I → Y → K) := {x : Space f // ∀ i, x.u i ≠ 0}

/-- The open suspension is the product of the base with the torus. -/
def openEquiv (f : I → Y → K) : Open f ≃ Y × (I → Kˣ) where
  toFun x := (x.val.base, fun i => Units.mk0 (x.val.u i) (x.property i))
  invFun p :=
    ⟨⟨p.1, fun i => (p.2 i).val, fun i => f i p.1 / (p.2 i).val, fun i =>
      mul_div_cancel₀ _ (p.2 i).ne_zero⟩, fun i => (p.2 i).ne_zero⟩
  left_inv x := by
    apply Subtype.ext
    refine Space.ext rfl rfl ?_
    funext i
    change f i x.val.base / x.val.u i = x.val.v i
    rw [← x.val.prod i, mul_div_cancel_left₀ _ (x.property i)]
  right_inv p := by
    apply Prod.ext
    · rfl
    · funext i
      exact Units.ext rfl

variable [DecidableEq I]

/-- Reset both coordinates at one label, keeping their product fixed. -/
def reset (i : I) (x : Space f) : Space f where
  base := x.base
  u := Function.update x.u i 1
  v := Function.update x.v i (f i x.base)
  prod j := by
    by_cases h : j = i
    · subst j
      rw [Function.update_self, Function.update_self, one_mul]
    · rw [Function.update_of_ne h, Function.update_of_ne h, x.prod]

/-- Every reset preserves the entire inverse-image boundary. -/
theorem reset_boundary (i : I) (x : Space f) : boundary (reset i x) ↔ boundary x := Iff.rfl

/-- Both components over a vanishing face map to the same target label. -/
theorem reset_labels (i : I) (x : Space f) (h : x.u i = 0 ∨ x.v i = 0) :
    (reset i x).u i = 1 ∧ (reset i x).v i = 0 := by
  simp only [reset, Function.update_self, ← x.prod i, mul_eq_zero.mpr h, and_self]

/-- The reset is idempotent. -/
theorem reset_idem (i : I) (x : Space f) : reset i (reset i x) = reset i x := by
  apply Space.ext
  · rfl
  · simp only [reset, Function.update_idem]
  · simp only [reset, Function.update_idem]

/-- Different labels give commuting algebraic maps. -/
theorem reset_comm (i j : I) (x : Space f) : reset i (reset j x) = reset j (reset i x) := by
  by_cases h : i = j
  · subst j
    rfl
  apply Space.ext
  · rfl
  · exact Function.update_comm (Ne.symm h) _ _ _
  · exact Function.update_comm (Ne.symm h) _ _ _

/-- On the open chart the operation resets just the one torus factor. -/
theorem reset_open (i : I) (x : Open f) :
    ∃ y : Open f, y.val = reset i x.val ∧
      openEquiv f y = ((openEquiv f x).1, Function.update (openEquiv f x).2 i 1) := by
  have hn (j : I) : (reset i x.val).u j ≠ 0 := by
    by_cases h : j = i
    · subst j
      simp [reset]
    · simpa only [reset, Function.update_of_ne h] using x.property j
  refine ⟨⟨reset i x.val, hn⟩, rfl, Prod.ext rfl ?_⟩
  funext j
  apply Units.ext
  by_cases h : j = i
  · subst j
    simp [openEquiv, reset]
  · simp [openEquiv, reset, Function.update_of_ne h]

end OddZeta.V3.Character.Cube.Suspension

#lint+ docBlameThm
