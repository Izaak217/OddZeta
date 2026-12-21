module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreDependentThirdTwice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Dependent third-kind values · v3.0.2

Rational rows of the two reductions. Corrections are removed only
after the residual of each expansion has been put in the stated field.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Third.Dependent

open Forms Forms.Abel Beta
open scoped Classical

variable {I : Type} {J : I → Type} {D : Samples J} [∀ i, Fintype (J i)] {s : D.Selection}
variable {B : IntermediateField ℚ ℂ} {W : Type} [Fintype W] {w : W → ℂ} {g : Differential s}

/-- Coordinates of the pole logarithms modulo the ordinary field. -/
structure Expansion (g : Differential s) (B : IntermediateField ℚ ℂ) (w : W → ℂ) where
  /-- Rational coordinates of each logarithm. -/
  row : Square J → W → ℚ
  /-- Only old terms are omitted. -/
  old : ∀ p, g.L p - (∑ a, (row p a:ℂ) * w a) ∈ B

/-- Logarithm coefficients introduced at both elimination steps. -/
def Expansion.logRow (e : Expansion g B w) (p : Square J) (a : W) : ℚ :=
  e.row p a + ∑ b : Fiber s p.1, coord s p.1 p.2.2 b * e.row ⟨p.1,b,p.2.1⟩ a

/-- Combined logarithm residual. -/
theorem Expansion.total_mem (e : Expansion g B w) (p : Square J) :
    g.total p - (∑ a, (e.logRow p a:ℂ) * w a) ∈ B := by
  obtain ⟨i,j,k⟩ := p
  have hu : (∑ b : Fiber s i, (coord s i k b:ℂ) * (g.L ⟨i,b,j⟩ -
      ∑ a, (e.row ⟨i,b,j⟩ a:ℂ) * w a)) ∈ B :=
    B.sum_mem fun b _ => B.mul_mem (SubfieldClass.ratCast_mem _ _) (e.old _)
  convert B.add_mem (e.old ⟨i,j,k⟩) hu using 1
  simp only [Differential.total,logRow,Rat.cast_add,Rat.cast_sum,Rat.cast_mul,
    add_mul,Finset.sum_add_distrib,Finset.sum_mul,mul_sub,Finset.sum_sub_distrib,
    Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm (s := Finset.univ (α := W)) (t := Finset.univ (α := Fiber s i))]
  ring

variable [∀ i, LinearOrder (J i)]

/-- The row consists of a symmetric tensor and the combined logarithms. -/
def Expansion.matrix (e : Expansion g B w) (p : Square J) : Pair (Fiber s) ⊕ W → ℚ :=
  Sum.elim (symmetricRow s p) (e.logRow p)

/-- Actual normalized basis readings and the new logarithms. -/
def generators (s : D.Selection) (w : W → ℂ) : Pair (Fiber s) ⊕ W → ℂ :=
  Sum.elim (triangle s) w

variable [Fintype I]

/-- Evaluation of one row, without its old-field constant. -/
theorem Expansion.pair_eq (e : Expansion g B w) (p : Square J) :
    AbelianRank.pair B (generators s w) (e.matrix p) =
      quad s p + ∑ a, (e.logRow p a:ℂ) * w a := by
  rw [AbelianRank.pair,Fintype.sum_sum_type,← symmetric_eval s p]
  have hc (x : ℚ) : algebraMap B ℂ (algebraMap ℚ B x) = (x:ℂ) := by
    change algebraMap B ℂ (x : B) = _
    rw [map_ratCast]
  simp only [Algebra.smul_def, matrix, generators, Sum.elim_inl, Sum.elim_inr,
    hc]

/-- The full discarded constant lies in the ordinary field. -/
theorem Expansion.residual_mem (e : Expansion g B w) (h : Ground D B) (p : Square J) :
    T D p - AbelianRank.pair B (generators s w) (e.matrix p) ∈ B := by
  convert B.add_mem (g.twice h p) (e.total_mem p) using 1
  rw [e.pair_eq]
  ring

/-- The residual regarded as an element of the ground field. -/
def Expansion.constant (e : Expansion g B w) (h : Ground D B) (p : Square J) : B :=
  ⟨_,e.residual_mem h p⟩

/-- Affine model for any indexed selection, allowing duplicates. -/
theorem Expansion.read_eq (e : Expansion g B w) (h : Ground D B) {U : Type} (b : U → Square J) :
    T D ∘ b = AbelianRank.read (e.constant h ∘ b) (e.matrix ∘ b) (generators s w) := by
  funext u
  exact (sub_add_cancel _ _).symm

end OddZeta.V3.Legendre.Third.Dependent
end

#lint+ docBlameThm
