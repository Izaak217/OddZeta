module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterProjector
public import Mathlib.Algebra.BigOperators.Fin

/-! # From successive face sequences to the power projector · v3.0.0

The input consists of the exact sequences of the distinguished face,
their naturality, and the action on the ordered product of relative
one-dimensional tori. The filtration, all its scalar relations, and
the annihilator are consequences of these sequences.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Cube

/-- A realization space of a relative torus or a relative cube. -/
structure Space (K : Type) [Field K] where
  /-- The underlying set. -/
  carrier : Type
  /-- Addition of classes. -/
  [add : AddCommGroup carrier]
  /-- Action of the coefficient field. -/
  [mod : Module K carrier]

attribute [instance] Space.add Space.mod

instance {K : Type} [Field K] : CoeSort (Space K) Type := ⟨Space.carrier⟩

/-- External localization data for the marked pairs in all dimensions.
The product line is marked by the ordered d logarithmic factors. -/
structure FaceTower (K : Type) [Field K] (N : ℕ) where
  /-- Realization of the d-dimensional torus relative to all one faces. -/
  V : ℕ → Space K
  /-- Pullback by the coordinatewise (N+1)-st power. -/
  P : ∀ d, Module.End K (V d)
  /-- Ordered top projection to the product line. -/
  top : ∀ d, V d →ₗ[K] K
  /-- Nonvanishing of the ordered quotient. -/
  onto : ∀ d, ∃ v, top d v = 1
  /-- The base pair is a point. -/
  base : (top 0).ker = ⊥
  /-- Attachment of the distinguished last face. -/
  attach : ∀ d, V d →ₗ[K] V (d+1)
  /-- Exactness at the middle term. Only this direction of the face
  sequence is needed to obtain the annihilator. -/
  exact : ∀ d, (top (d+1)).ker = (attach d).range
  /-- Naturality on that face. -/
  natural : ∀ d x, P (d+1) (attach d x) = attach d (P d x)
  /-- On the product line the degree on each torus factor is N+1. -/
  product : ∀ d v, top d (P d v) = (∏ _ : Fin d, ((N+1 : ℕ) : K)) * top d v

namespace FaceTower

variable {K : Type} [Field K] {N : ℕ} (T : FaceTower K N)

/-- Filtration by successive images of lower-dimensional pairs. -/
def stage : ∀ d : ℕ, ℕ → Submodule K (T.V d)
  | 0, q => if q = 0 then ⊥ else ⊤
  | d+1, q => if q ≤ d+1 then (stage d q).map (T.attach d) else ⊤

/-- The filtration begins at zero. -/
theorem start (d : ℕ) : T.stage d 0 = ⊥ := by
  induction d with
  | zero => simp [stage]
  | succ d ih => simp only [stage, Nat.zero_le, ite_true, ih, Submodule.map_bot]

/-- The last stage is the entire realization. -/
theorem finish (d : ℕ) : T.stage d (d+1) = ⊤ := by
  cases d <;> simp [stage]

/-- The penultimate stage is exactly the kernel of the top projection. -/
theorem ker (d : ℕ) : (T.top d).ker = T.stage d d := by
  cases d with
  | zero => rw [T.start, T.base]
  | succ d =>
    rw [stage, ite_eq_left le_rfl, T.finish, Submodule.map_top, T.exact]

/-- The graded action on every stage is forced by the top action one
dimension at a time. -/
theorem lower (d q : ℕ) (hq : q ≤ d) (v : T.V d) (hv : v ∈ T.stage d (q+1)) :
    T.P d v - ((N+1 : ℕ) : K) ^ q • v ∈ T.stage d q := by
  induction d generalizing q with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hq
    rw [← T.ker, LinearMap.mem_ker, map_sub, map_smul, T.product, smul_eq_mul]
    simp
  | succ d ih =>
    rcases eq_or_lt_of_le hq with he | he
    · subst q
      rw [← T.ker, LinearMap.mem_ker, map_sub, map_smul, T.product, smul_eq_mul]
      simp
    · rw [stage, ite_eq_left (Nat.succ_le_of_lt he)] at hv
      obtain ⟨x, hx, rfl⟩ := hv
      rw [stage, ite_eq_left hq, T.natural, ← map_smul, ← map_sub]
      exact Submodule.mem_map_of_mem (ih q (Nat.le_of_lt_succ he) x hx)

/-- The entire filtered power object is obtained from the face sequences. -/
def filtered [CharZero K] (hN : 0 < N) (d : ℕ) : Filtered K (T.V d) d where
  P := T.P d
  val q := ((N+1 : ℕ) : K) ^ q
  distinct := separate hN
  step := T.stage d
  start := T.start d
  finish := T.finish d
  lower := T.lower d
  top := T.top d
  ker := T.ker d
  onto := T.onto d

/-- The annihilator relation for the actual tower of face maps. -/
theorem annihilator [CharZero K] (hN : 0 < N) (d : ℕ) (v : T.V d) :
    numerator (T.P d) (fun q => ((N+1 : ℕ) : K) ^ q) (d+1) v = 0 :=
  (T.filtered hN d).annihilates v

end FaceTower

end OddZeta.V3.Character.Cube

#lint+ docBlameThm
