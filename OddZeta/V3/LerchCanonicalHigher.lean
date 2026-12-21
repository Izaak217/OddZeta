module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchCanonicalLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # All higher lower bounds without the upper-bound comparison · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Canonical

open Finset
open scoped Classical

open Primitive Abelian Alternating


open Symbols

namespace Lower

variable {I V P : Type} [AddCommGroup V] [Module ℂ V] {D : Places V P} {J : Finset Index}

/-- Direct prime ranks on any list omitting the unique ordinary cubic. -/
theorem prime_ranks [Fintype I] (R : ArithmeticRanks J D)
    (x : I → Index) (hx : Function.Injective x) (hJ : ∀ i, x i ∈ J)
    (hc : ∀ i, ¬(x i).Cubic) (r : ℕ) (hr : 3 ≤ r) : D.PrimeRanks x r := by
  intro q
  let e := fun j : Places.AtPrime x r q ↦ x j.val.val.val
  have he : Function.Injective e := fun _ _ h ↦
    Subtype.ext (Subtype.ext (Subtype.ext (hx h)))
  refine R.prime_rank e he ?_ (fun i ↦ i.val.property) r hr
    (fun i ↦ i.val.val.property) q (fun i ↦ i.property)
  intro i
  exact mem_filter.mpr ⟨hJ _,(e i).regular_iff.mpr
    (.inr ⟨hr.trans_eq i.val.val.property.symm,hc _⟩)⟩

/-- Every higher observed grade is free modulo the specified old rows.
Only the rank of the second endpoint test is required here. -/
theorem free [Fintype I] {O : Type} [Fintype O]
    (R : ArithmeticRanks J D) (U : Universal D.v)
    (rank : LinearIndependent AlgNumbers (matrixTwo J D.v (pair U)))
    (x : I → Index) (hx : Function.Injective x) (hJ : ∀ i, x i ∈ J)
    (hc : ∀ i, ¬(x i).Cubic) (hk : ∀ i, 2 ≤ (x i).k)
    (other : I → ℂ) (r : ℕ) (old : O → Test V ℂ (r - 2) ⊕ Unit → ℂ)
    (ho : OldVanishing D r old) :
    FreeMod ((observedRows D.v x other).X r) old := by
  apply observed_free D.v x hx other r old ho.1
  by_cases h₂ : r = 2
  · subst r
    apply free_of_zero _ _ (ho.2.1 rfl)
    exact second_rank R U rank (fun i : Unmarked x 2 ↦ x i.val.val)
      (fun _ _ h ↦ Subtype.ext (Subtype.ext (hx h))) (fun _ ↦ hJ _) (fun i ↦ i.val.property)
  by_cases h₃ : 3 ≤ r
  · exact D.high_free x h₃ (prime_ranks R x hx hJ hc r h₃) _ (ho.2.2 h₃)
  intro c d _ i
  have hi : 2 ≤ r := (hk _).trans_eq i.val.property
  omega

/-- The weights on the original family with no basis selections. -/
def weight (J : Finset Index) (j : J) := j.val.k

/-- The original labels at orders at least two. -/
def high (J : Finset Index) (i : Higher (weight J)) := i.val.val

/-- The honest Kummer row in the two complementary coordinate systems. -/
def row (R : ArithmeticRanks J D) (i : First (weight J)) :=
  firstDirections D (R.project ∘ D.v) i.val.val

/-- Its independence requires only the order-one test. -/
theorem row_rank (R : ArithmeticRanks J D)
    (rank : LinearIndependent AlgNumbers (matrixOne J (D.diff ∘ D.v))) :
    LinearIndependent ℂ (row R) := by
  apply first_rank R rank (fun i : First (weight J) ↦ i.val.val)
    (fun _ _ h ↦ Subtype.ext (Subtype.ext h)) (fun i ↦ i.val.property)
  intro i
  have hi := i.val.val.hk
  have h : ¬2 ≤ i.val.val.k := i.property
  omega

end Lower


end OddZeta.V3.Lerch.Canonical
end

#lint+ docBlameThm
