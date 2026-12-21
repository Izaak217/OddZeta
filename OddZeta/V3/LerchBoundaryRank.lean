module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchBoundaryDescent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One-prime endpoint independence from the local arithmetic data · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open Finset
open scoped Classical


variable {V P I : Type} [AddCommGroup V] [Module ℂ V] {J : Finset Index}
    {D : Places V P} {q : Nat.Primes} {k : ℕ}

namespace Boundary

/-- Uniform endpoint lemma. For one prime the two shifts at every primitive
conductor are independent modulo that prime. Only the dyadic whole shift with
trivial character is omitted. The order is fixed solely to rule out repeated labels. -/
theorem independent [Fintype I] (x : I → Index) (hx : Function.Injective x)
    (he : ∀ i, (x i).Endpoint) (hp : ∀ i, (x i).prime = q) (hk : ∀ i, (x i).k = k)
    (hn : ∀ i, (x i).f = 1 → (x i).h = 2 → (x i).p ≠ 2)
    (hc : ∀ i, (x i).f = 1 → Conjugates D q)
    (hs : ∀ i, 1 < (x i).f → Supplied D q.val (x i).f) :
    LinearIndependent ℂ (fun i => D.endpointBase (x i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c h i
  by_contra hi
  let S := univ.filter (fun j => c j ≠ 0)
  have hS : S.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  obtain ⟨u, hu, hmax⟩ := exists_max_image S (fun j => (x j).f) hS
  let m := (x u).f
  let B := {j // (x j).f = m}
  let y := fun j : B => x j.val
  have hm : ∀ j, c j ≠ 0 → (x j).f ≤ m := fun j hj =>
    hmax j (mem_filter.mpr ⟨mem_univ _, hj⟩)
  have hy : Function.Injective y := hx.comp Subtype.val_injective
  have hy' (j : B) : (y j).f = m := j.property
  suffices hz : ∀ j : B, c j.val = 0 from (mem_filter.mp hu).2 (hz ⟨u, rfl⟩)
  by_cases h1 : m = 1
  · have hf (j : B) : (y j).f = 1 := (hy' j).trans h1
    have ht := trivial_independent D (hc u h1) y hy (fun j => he j.val)
      (fun j => hp j.val) (fun j => hk j.val) hf (fun j => hn j.val (hf j))
    apply Fintype.linearIndependent_iff.mp ht (fun j => c j.val)
    exact top_sum x c h hm (LinearMap.id (R := ℂ) (M := V)) (by
      intro j hj
      have hv := (x j).hf
      omega)
  · have hm' : 1 < m := lt_of_le_of_ne (x u).hf (Ne.symm h1)
    apply top_detect (hs u hm') y hy (fun j => he j.val) (fun j => hp j.val)
      (fun j => hk j.val) hy' (fun j => c j.val)
    intro R
    exact top_sum x c h hm (D.valuation R.r) (fun j hj => R.lower_base (x j) (hp j) hj)

/-- Local arithmetic data only for primes and nontrivial conductors actually needed
by the given list. In particular no input is required for the omitted cubic. -/
structure Inputs (J : Finset Index) (D : Places V P) : Prop where
  /-- Quadratic conjugation on each relevant prime. -/
  quadratic : ∀ i ∈ regularPart J, i.Endpoint → ¬i.Special → i.f = 1 → Conjugates D i.prime
  /-- Availability of primitive residue places on each required sign orbit. -/
  supplied : ∀ i ∈ regularPart J, i.Endpoint → ¬i.Special → 1 < i.f →
    Supplied D i.p i.f

/-- The endpoint input for the joint independence theorem follows from the
primitive-place and quadratic action data. -/
theorem Inputs.rank [Fintype I] (A : Inputs J D)
    (x : I → Index) (hx : Function.Injective x) (hJ : ∀ i, x i ∈ regularPart J)
    (he : ∀ i, (x i).Endpoint) (hs : ∀ i, ¬(x i).Special)
    (hk : ∀ i, (x i).k = k) (hp : ∀ i, (x i).prime = q) :
    LinearIndependent ℂ (fun i => D.endpointBase (x i)) := by
  apply independent x hx he hp hk
  · intro i
    exact (x i).whole_not_two (he i) (mem_filter.mp (hJ i)).2 (hs i)
  · intro i hi
    rw [← hp i]
    exact A.quadratic _ (hJ i) (he i) (hs i) hi
  · intro i hi
    rw [← hp i]
    exact A.supplied _ (hJ i) (he i) (hs i) hi

end Boundary

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
