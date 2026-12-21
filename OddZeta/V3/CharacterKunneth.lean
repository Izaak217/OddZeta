module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterActionSpace

/-! # The top torus summand in a fixed cohomological degree · v3.0.0

Different subsets of the torus factors contribute different degrees of
base cohomology. This calculation allows a distinct coefficient space for
every subset, including zero in degrees outside the geometric range.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Cube.Suspension

/-- A Künneth family for one total degree. -/
structure Pieces (I K : Type) [Field K] where
  /-- Base cohomology in degree complementary to the chosen subset. -/
  V : Finset I → Type
  /-- Additive group of each term. -/
  [addV : ∀ s, AddCommGroup (V s)]
  /-- Vector space law of each term. -/
  [modV : ∀ s, Module K (V s)]

attribute [instance] Pieces.addV Pieces.modV

namespace Pieces

variable {I K : Type} [Field K] [DecidableEq I] (T : Pieces I K)

/-- Product of the spaces of all complementary degrees. -/
abbrev All := ∀ s, T.V s

/-- Reset acts by pullback of the constant map on the single torus factor. -/
abbrev action : ActionSpace I K where
  V := T.All
  op :=
    { op := fun i =>
        { toFun := fun v s => if i ∈ s then 0 else v s
          map_add' := by intro v w; funext s; by_cases h : i ∈ s <;> simp [h]
          map_smul' := by intro c v; funext s; by_cases h : i ∈ s <;> simp [h] }
      idem := by
        intro i v
        funext s
        by_cases h : i ∈ s <;> simp [h]
      comm := by
        intro i j v
        funext s
        by_cases h : i ∈ s <;> by_cases h' : j ∈ s <;> simp [h, h'] }

variable [Fintype I]

/-- The projector preserves exactly the top torus component. -/
theorem project (l : List I) (hl : ∀ i, i ∈ l) (v : T.All) (s : Finset I) :
    T.action.op.select l v s = if s = Finset.univ then v s else 0 := by
  split
  next hs =>
    subst s
    clear hl
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [Resets.select_cons, Pi.sub_apply, ih]
      simp [action]
  next hs =>
    obtain ⟨i, hi⟩ := not_forall.mp (mt Finset.eq_univ_of_forall hs)
    have h := congrFun (T.action.op.killed l (hl i) v) s
    change (if i ∈ s then 0 else T.action.op.select l v s) = 0 at h
    rwa [ite_eq_right hi] at h

/-- Reading the top coordinate. -/
def top (l : List I) : (T.action.op.select l).range →ₗ[K] T.V Finset.univ where
  toFun v := v.val Finset.univ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Reading just this coordinate gives an isomorphism. -/
theorem top_bijective (l : List I) (hl : ∀ i, i ∈ l) : Function.Bijective (T.top l) := by
  constructor
  · intro x y he
    apply Subtype.ext
    funext s
    by_cases hs : s = Finset.univ
    · subst s
      exact he
    obtain ⟨u,hu⟩ := x.property
    obtain ⟨v,hv⟩ := y.property
    rw [← hu, ← hv, T.project l hl, T.project l hl, ite_eq_right hs, ite_eq_right hs]
  · intro v
    let u : T.All := Pi.single Finset.univ v
    refine ⟨⟨T.action.op.select l u,u,rfl⟩,?_⟩
    change T.action.op.select l u Finset.univ = v
    rw [T.project l hl, ite_eq_left rfl]
    exact Pi.single_eq_same _ _

end Pieces


end OddZeta.V3.Character.Cube.Suspension

#lint+ docBlameThm
