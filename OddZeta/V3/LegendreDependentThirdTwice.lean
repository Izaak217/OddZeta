module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreDependentThirdReduction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Dependent third-kind values · v3.0.2

Two pole eliminations and their symmetric tensor coefficients. The
basis labels use unordered pairs on each separate curve, with each
diagonal included once.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Third.Dependent

open Forms Forms.Abel Beta
open scoped Classical

variable {I : Type} {J : I → Type} {D : Samples J} [∀ i, Fintype (J i)] {s : D.Selection}
variable {B : IntermediateField ℚ ℂ}

/-- The first logarithm and the ones introduced by the reflected row. -/
def Differential.total (g : Differential s) (p : Square J) : ℂ :=
  g.L p + ∑ b : Fiber s p.1, (coord s p.1 p.2.2 b:ℂ) * g.L ⟨p.1,b,p.2.1⟩

/-- A bilinear combination of symmetric readings on the basis endpoints. -/
def quad (s : D.Selection) (p : Square J) : ℂ :=
  ∑ b : Fiber s p.1, (coord s p.1 p.2.2 b:ℂ) *
    ∑ a : Fiber s p.1, (coord s p.1 p.2.1 a:ℂ) * T D ⟨p.1,b,a⟩

/-- The two reductions are applied on the original and transposed
entries respectively. No affine independence is used. -/
theorem Differential.twice (g : Differential s) (h : Ground D B) (p : Square J) :
    T D p - quad s p - g.total p ∈ B := by
  obtain ⟨i,j,k⟩ := p
  have hu : (∑ b : Fiber s i, (coord s i k b:ℂ) * (T D ⟨i,j,b⟩ -
      (∑ a : Fiber s i, (coord s i j a:ℂ) * T D ⟨i,b,a⟩) -
        g.L ⟨i,b,j⟩)) ∈ B := by
    refine B.sum_mem fun b _ => B.mul_mem (SubfieldClass.ratCast_mem _ _) ?_
    rw [swap D i j b]
    exact g.once h i b j
  convert B.add_mem (g.once h i j k) hu using 1
  simp only [quad,total,mul_sub,Finset.sum_sub_distrib]
  ring

variable [∀ i, LinearOrder (J i)]

/-- One actual normalized value per unordered basis pair. -/
def triangle (s : D.Selection) (u : Pair (Fiber s)) : ℂ :=
  T (D.restrict s.S) (upper u)

omit [∀ i, Fintype (J i)] in
/-- Sorting does not affect the normalized reading, even on the diagonal. -/
theorem triangle_mk (s : D.Selection) (i : I) (a b : Fiber s i) :
    triangle s ⟨i,Sym2.mk a b⟩ = T D ⟨i,a,b⟩ := by
  change T D ⟨i,(min a b).val,(max a b).val⟩ = _
  rcases le_total a b with h|h
  · rw [min_eq_left h,max_eq_right h]
  rw [min_eq_right h,max_eq_left h,swap D i b a]

/-- Rational coordinates of c_j ⊙ c_k. The two orders contribute
separately off the diagonal and only one order contributes on it. -/
def symmetricRow (s : D.Selection) (p : Square J) (u : Pair (Fiber s)) : ℚ :=
  ∑ b : Fiber s p.1, coord s p.1 p.2.2 b *
    ∑ a : Fiber s p.1, coord s p.1 p.2.1 a *
      if u = (⟨p.1,Sym2.mk b a⟩ : Pair (Fiber s)) then 1 else 0

variable [Fintype I]

/-- Read the symmetric tensor row against the genuine upper triangle. -/
theorem symmetric_eval (s : D.Selection) (p : Square J) :
    (∑ u, (symmetricRow s p u:ℂ) * triangle s u) = quad s p := by
  obtain ⟨i,j,k⟩ := p
  simp only [symmetricRow,quad,Rat.cast_sum,Rat.cast_mul,apply_ite (Rat.cast : ℚ → ℂ),
    Rat.cast_one,Rat.cast_zero,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum,Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum]
  simp [ite_mul,triangle_mk]

end OddZeta.V3.Legendre.Third.Dependent
end

#lint+ docBlameThm
