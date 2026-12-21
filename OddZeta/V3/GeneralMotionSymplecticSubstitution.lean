module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticMonomials
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Logic.Equiv.Sum

/-! # Linear changes of matrix entries in bounded words · v3.0.0

Label the occurrences of each variable in a raw word. A choice of
one entry at every occurrence gives another word of exactly the
same degree. The multiplier padding is therefore unchanged.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open scoped Classical
open Period (Powers moments)

variable {K U : Type} [Field K] [Fintype U] {N : ℕ}

/-- One occurrence per factor of the original monomial. -/
abbrev Letters (d : Powers U N) := Σ i : U, Fin (d.val i).val

/-- There are precisely as many occurrences as the degree. -/
theorem letters_card (d : Powers U N) : Fintype.card (Letters d) = wordDegree d := by
  simp only [Letters,Fintype.card_sigma,Fintype.card_fin,wordDegree]

/-- Total multiplicity after a substitution of one variable at each occurrence. -/
theorem choice_count (d : Powers U N) (f : Letters d → U) :
    (∑ i, Fintype.card {a // f a = i}) = wordDegree d := by
  rw [← Fintype.card_sigma,Fintype.card_congr (Equiv.sigmaFiberEquiv f),letters_card]

/-- A choice of one variable per occurrence gives an admissible new exponent list. -/
def substitute (d : Powers U N) (f : Letters d → U) : Powers U N := by
  let a := fun i => Fintype.card {j // f j = i}
  have h : (∑ i, a i) ≤ N := (choice_count d f).le.trans d.property
  have hle (i : U) : a i ≤ N :=
    (Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h
  exact ⟨fun i => ⟨a i,Nat.lt_succ_of_le (hle i)⟩,h⟩

/-- Substitution preserves the precise degree of the original word. -/
theorem substitute_degree (d : Powers U N) (f : Letters d → U) :
    wordDegree (substitute d f) = wordDegree d := choice_count d f

/-- Reading the substituted monomial is the product over the original occurrences. -/
theorem substitute_moment (d : Powers U N) (f : Letters d → U) (x : U → K) :
    moments N x (substitute d f) = ∏ a, x (f a) := by
  rw [← Fintype.prod_fiberwise' f x]
  simp only [Finset.prod_const,Finset.card_univ]
  rfl

/-- Expand an ordinary monomial as the product indexed by all its factors. -/
theorem letters_moment (d : Powers U N) (x : U → K) :
    moments N x d = ∏ a : Letters d, x a.1 := by
  rw [Fintype.prod_sigma]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,moments]

/-- Linear substitution of the marked entries admits a bounded expansion
in which every term has exactly the original degree. -/
theorem substitute_sum (d : Powers U N) (c : U → U → K) (x : U → K) :
    moments N (fun i => ∑ j, c i j * x j) d =
      ∑ f : Letters d → U, (∏ a, c a.1 (f a)) * moments N x (substitute d f) := by
  rw [letters_moment,Fintype.prod_sum (fun (a : Letters d) j => c a.1 j * x j)]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.prod_mul_distrib,substitute_moment]
end OddZeta.V3.Symplectic

#lint+ docBlameThm
