module

import Batteries.Tactic.Lint
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Basic

/-! # The selected cohomology of a face suspension · v3.0.0

For a commuting family of idempotent resets we construct the projector,
prove naturality and transfer exactness. An identity reset kills the
whole selected summand. On a torus product only the term in which every
factor contributes its positive degree remains.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Cube.Suspension

/-- The induced actions of the resets on a realization. -/
structure Resets (I K V : Type) [Field K] [AddCommGroup V] [Module K V] where
  /-- Pullback for each labelled face. -/
  op : I → Module.End K V
  /-- Resetting an already reset coordinate changes nothing. -/
  idem : ∀ i v, op i (op i v) = op i v
  /-- Distinct labels may be treated in either order. -/
  comm : ∀ i j v, op i (op j v) = op j (op i v)

namespace Resets

variable {I K V W U Z : Type} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U] [AddCommGroup Z] [Module K Z]
  (A : Resets I K V) (B : Resets I K W)

/-- Product of the complementary projectors in a given label order. -/
def select : List I → Module.End K V
  | [] => LinearMap.id
  | i :: l => (LinearMap.id - A.op i).comp (select l)

/-- Evaluation after adding a label. -/
theorem select_cons (i : I) (l : List I) (v : V) :
    A.select (i::l) v = A.select l v - A.op i (A.select l v) := rfl

/-- Every selected vector is killed by every listed reset. -/
theorem killed (l : List I) {i : I} (hi : i ∈ l) (v : V) : A.op i (A.select l v) = 0 := by
  induction l with
  | nil => exact (List.not_mem_nil hi).elim
  | cons j l ih =>
    rw [select_cons, map_sub]
    rcases List.mem_cons.mp hi with rfl | h
    · rw [A.idem, sub_self]
    · rw [A.comm, ih h, map_zero, sub_self]

/-- Conversely a vector killed by every listed reset is already selected. -/
theorem fixed (l : List I) (v : V) (h : ∀ i ∈ l, A.op i v = 0) :
    A.select l v = v := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [select_cons, ih (fun j hj => h j (List.mem_cons_of_mem i hj)),
      h i List.mem_cons_self, sub_zero]

/-- The product is an idempotent, even with repetitions. -/
theorem idempotent (l : List I) (v : V) :
    A.select l (A.select l v) = A.select l v :=
  A.fixed l _ (fun _ h => A.killed l h v)

/-- Pullback through a morphism of labelled diagrams commutes with selection. -/
theorem natural (l : List I) (f : V →ₗ[K] W)
    (hf : ∀ i v, f (A.op i v) = B.op i (f v)) (v : V) :
    f (A.select l v) = B.select l (f v) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [select_cons, select_cons, map_sub, hf, ih]

/-- The induced morphism on the selected summands. -/
def restrict (l : List I) (f : V →ₗ[K] W)
    (hf : ∀ i v, f (A.op i v) = B.op i (f v)) :
    (A.select l).range →ₗ[K] (B.select l).range :=
  (f.domRestrict (A.select l).range).codRestrict _ fun v => by
    obtain ⟨x, hx⟩ := v.property
    exact ⟨f x, (A.natural B l f hf x).symm.trans (congrArg f hx)⟩

/-- Any one reset that acts as the identity kills the selected stalk. -/
theorem vanishes (l : List I) {i : I} (hi : i ∈ l) (h : ∀ v, A.op i v = v) :
    A.select l = 0 := by
  apply LinearMap.ext
  intro v
  exact (h _).symm.trans (A.killed l hi v)

/-- In an equivariant exact sequence the middle map becomes an
isomorphism if the adjacent selected terms vanish. -/
theorem selected_isomorphism (L : Resets I K U) (C : Resets I K Z) (l : List I)
    (inclusion : U →ₗ[K] V) (f : V →ₗ[K] W) (boundary : W →ₗ[K] Z)
    (hin : ∀ i v, inclusion (L.op i v) = A.op i (inclusion v))
    (hf : ∀ i v, f (A.op i v) = B.op i (f v))
    (hout : ∀ i v, boundary (B.op i v) = C.op i (boundary v))
    (left : ∀ v, f v = 0 → ∃ u, inclusion u = v)
    (right : ∀ w, boundary w = 0 → ∃ v, f v = w)
    (hL : L.select l = 0) (hC : C.select l = 0) :
    Function.Bijective (A.restrict B l f hf) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    obtain ⟨x, hx⟩ := v.property
    obtain ⟨u, hu⟩ := left v.val (congrArg Subtype.val hv)
    apply Subtype.ext
    have he := L.natural A l inclusion hin u
    rw [hL, LinearMap.zero_apply, map_zero, hu, ← hx, A.idempotent, hx] at he
    exact he.symm
  · intro w
    obtain ⟨x, hx⟩ := w.property
    have he : boundary w.val = 0 := by
      rw [← hx, B.natural C l boundary hout, hC, LinearMap.zero_apply]
    obtain ⟨v, hv⟩ := right w.val he
    refine ⟨⟨A.select l v, ⟨v, rfl⟩⟩, Subtype.ext ?_⟩
    change f (A.select l v) = w.val
    rw [A.natural B l f hf, hv, ← hx, B.idempotent]

variable [DecidableEq I]

/-- On the torus decomposition indexed by subsets of factors, resetting
a factor kills exactly the summands which contain its positive class. -/
def torus (I K V : Type) [DecidableEq I] [Field K] [AddCommGroup V] [Module K V] :
    Resets I K (Finset I → V) where
  op i :=
    { toFun v s := if i ∈ s then 0 else v s
      map_add' := by intro v w; funext s; by_cases h : i ∈ s <;> simp [h]
      map_smul' := by intro c v; funext s; by_cases h : i ∈ s <;> simp [h] }
  idem := by
    intro i v
    funext s
    by_cases h : i ∈ s <;> simp [h]
  comm := by
    intro i j v
    funext s
    by_cases h : i ∈ s <;> by_cases h' : j ∈ s <;> simp [h, h']

/-- After selection over all labels, the top torus product is the only
surviving summand, with multiplicity one. -/
theorem top_product [Fintype I] (l : List I) (hl : ∀ i, i ∈ l) (v : Finset I → V)
    (s : Finset I) :
    (torus I K V).select l v s = if s = Finset.univ then v s else 0 := by
  split
  next hs =>
    subst s
    clear hl
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [select_cons, Pi.sub_apply, ih]
      simp [torus]
  next hs =>
    obtain ⟨i, hi⟩ := not_forall.mp (mt Finset.eq_univ_of_forall hs)
    have h := congrFun ((torus I K V).killed l (hl i) v) s
    simpa only [torus, LinearMap.coe_mk, AddHom.coe_mk, ite_eq_right hi, Pi.zero_apply] using h

end Resets

end OddZeta.V3.Character.Cube.Suspension

#lint+ docBlameThm
