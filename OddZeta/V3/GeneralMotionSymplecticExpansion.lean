module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticCell
public import OddZeta.V3.FrobeniusParity

/-! # Injectivity of compact moment expansion · v3.0.0

A test of the compact moment matrix is evaluated at every matrix
in the free comparison cell. Density is used only for the free
polynomial variables and is never imposed on the actual periods.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open scoped Classical
open GeneralMotion (Regular PolynomialMap)
open Period (Powers moments)

variable {D V₀ C U F : Type} [Fintype D] [AddCommGroup V₀] [Module ℚ V₀]
    [Fintype U] [Field F] [Algebra F ℂ] {degree : D → ℕ}
    {R : Words ℚ V₀ degree} {S₀ : Set (End ℚ V₀)} {N : ℕ} {x : U → ℂ}

/-- Total-degree moments on a coordinate space are regular everywhere. -/
theorem regular_moments (j : Powers U N) :
    Regular (fun y : U → ℂ => moments N y j) := by
  apply Regular.prod Finset.univ (fun a (y : U → ℂ) => y a ^ (j.val a).val)
  intro a _
  exact (Regular.linear (LinearMap.proj a : (U → ℂ) →ₗ[ℂ] ℂ)).pow _

namespace Cell

variable [CharZero F] [Fintype C] (X : Cell R S₀ F N x) (E : Frame R S₀ C)

/-- A coefficient vector transported to the finite quotient. -/
def transport (c : Powers U N → F) (i : C) : F := ∑ k, c k * X.expansion E k i

/-- The transported functional reads the given polynomial on the entire cell. -/
theorem evaluate (c : Powers U N → F) (m : End ℂ X.V) (hm : m ∈ X.Ω) :
    (∑ i, X.transport E c i • E.reduced X.W m i) =
      ∑ k, c k • moments N (X.coords m) k := by
  simp only [transport,Finset.sum_smul,mul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.smul_sum,X.recover E m hm]

/-- Transport to the compact quotient does not lose any coefficient. -/
theorem inject (c : Powers U N → F) (hc : ∀ i, X.transport E c i = 0) (j : Powers U N) :
    c j = 0 := by
  let f := fun y : U → ℂ => ∑ k, algebraMap F ℂ (c k) * moments N y k
  have hf : Regular f := Regular.sum Finset.univ
    (fun k (y : U → ℂ) => algebraMap F ℂ (c k) * moments N y k)
    (fun k _ => (Regular.const _).mul (regular_moments k))
  have hz : ∀ y, f y = 0 := by
    apply X.dense _ hf
    intro m hm
    have h := X.evaluate E c m hm
    simp only [hc,Algebra.smul_def,map_zero,zero_mul,Finset.sum_const_zero] at h
    exact h.symm
  exact (map_eq_zero_iff _ (algebraMap F ℂ).injective).mp
    ((Period.total_iff _).mp (Period.moment_total (K := ℂ) N)
      (fun k => algebraMap F ℂ (c k)) hz j)

variable {Y : Type}

/-- A rectangular compact-relative test in the reduced compact basis. -/
def expandPair (c : Powers U N × Y → F) (i : C × Y) : F :=
  X.transport E (fun k => c (k,i.2)) i.1

/-- Every original coefficient in the rectangle can be detected after expansion. -/
theorem expandPair_injective (c : Powers U N × Y → F)
    (hc : ∀ i, X.expandPair E c i = 0) (j : Powers U N × Y) : c j = 0 :=
  X.inject E (fun k => c (k,j.2)) (fun i => hc (i,j.2)) j.1

/-- Expanding the compact factor preserves the numerical relation
without any condition on the relative numbers. -/
theorem expandPair_sum [Fintype Y] (c : Powers U N × Y → F) (y : Y → ℂ) :
    (∑ i, X.expandPair E c i • (E.reduced X.W X.base i.1 * y i.2)) =
      ∑ j, c j • (moments N x j.1 * y j.2) := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := X.evaluate E (fun k => c (k,j)) X.base X.inside
  rw [X.marked] at h
  simp only [expandPair,← smul_mul_assoc,← Finset.sum_mul,h]

end Cell
end OddZeta.V3.Symplectic

#lint+ docBlameThm
