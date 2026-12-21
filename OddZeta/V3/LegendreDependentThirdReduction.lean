module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreDependentThirdDifferential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Dependent third-kind values · v3.0.2

The first pole elimination, with principal logarithms of algebraic
numbers. Changes of logarithm branch belong to the old Tate line.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Third.Dependent

open Forms Forms.Abel Beta
open scoped Classical

variable {I : Type} {J : I → Type} {D : Samples J} [∀ i, Fintype (J i)] {s : D.Selection}
variable {B : IntermediateField ℚ ℂ} (g : Differential s)

/-- Algebraic ratio of the endpoint and initial values of the rational function. -/
def Differential.ratio (p : Square J) : ℂ :=
  Complex.exp (g.branch p.1 p.2.2 (D.t p.1 p.2.1) - g.branch p.1 p.2.2 0)

/-- The logarithm always has a nonzero algebraic argument. -/
theorem Differential.ratio_data (p : Square J) :
    g.ratio p ∈ algebraicClosure ℚ ℂ ∧ g.ratio p ≠ 0 :=
  ⟨g.algebraic _ _ _,Complex.exp_ne_zero _⟩

/-- The normalized logarithm for an ordered entry. -/
def Differential.L (p : Square J) : ℂ :=
  Complex.log (g.ratio p) / (2 * g.N p.1 p.2.2)

/-- The lift and the principal value differ by a Tate multiple. -/
theorem Differential.turn_mem (h : Ground D B) (i : I) (j k : J i) :
    g.branch i k (D.t i j) - g.branch i k 0 -
      2 * g.N i k * g.L ⟨i,j,k⟩ ∈ B := by
  have he : Complex.exp (g.branch i k (D.t i j) - g.branch i k 0) =
      Complex.exp (Complex.log (g.ratio ⟨i,j,k⟩)) :=
    (Complex.exp_log (g.ratio_data ⟨i,j,k⟩).2).symm
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have hn' : (2:ℂ) * g.N i k ≠ 0 := mul_ne_zero two_ne_zero
    (Nat.cast_ne_zero.mpr (g.positive i k).ne')
  change _ - (2:ℂ)*g.N i k * (Complex.log (g.ratio ⟨i,j,k⟩) / (2*g.N i k)) ∈ B
  rw [mul_div_cancel₀ _ hn',hn,add_sub_cancel_left]
  exact B.mul_mem (B.intCast_mem _) h.tate

/-- The normalized polar expression after one pole elimination. -/
theorem Differential.polar (h : Ground D B) (i : I) (j k : J i) :
    scale D i k * value D ⟨i,j,k⟩ -
      (∑ b : Fiber s i, (coord s i k b:ℂ) * (scale D i b * value D ⟨i,j,b⟩)) -
      g.L ⟨i,j,k⟩ ∈ B := by
  have ht := g.turn_mem h i j k
  have hc := B.mul_mem (h.alg (g.corr i k).property) (h.first_mem i j)
  have hn : (2:ℂ) * g.N i k ≠ 0 := mul_ne_zero two_ne_zero
    (Nat.cast_ne_zero.mpr (g.positive i k).ne')
  have hm := B.div_mem (B.add_mem ht hc)
    (B.mul_mem (by norm_num : (2:ℂ) ∈ B) (B.natCast_mem (g.N i k)))
  rw [g.integrate] at hm
  convert hm using 1
  rw [eq_div_iff hn]
  have hs : (∑ b : Fiber s i, (coord s i k b:ℂ) * (2 * scale D i b * value D ⟨i,j,b⟩)) =
      2 * ∑ b : Fiber s i, (coord s i k b:ℂ) * (scale D i b * value D ⟨i,j,b⟩) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hs]
  ring

/-- First reduction of the symmetric T, with the ordinary terms
and the winding correction entirely in the ground field. -/
theorem Differential.once (h : Ground D B) (i : I) (j k : J i) :
    T D ⟨i,j,k⟩ - (∑ b : Fiber s i, (coord s i k b:ℂ) * T D ⟨i,j,b⟩) -
      g.L ⟨i,j,k⟩ ∈ B := by
  have hm := g.polar h i j k
  have hf := h.first_mem i j
  have hc := B.mul_mem (h.offset_mem i k) hf
  have hu : (∑ b : Fiber s i, (coord s i k b:ℂ) * (offset D i b * first D i j)) ∈ B :=
    B.sum_mem fun _ _ => B.mul_mem (SubfieldClass.ratCast_mem _ _)
      (B.mul_mem (h.offset_mem _ _) hf)
  convert B.add_mem (B.sub_mem hm hc) hu using 1
  simp only [T,mul_sub,Finset.sum_sub_distrib]
  ring

end OddZeta.V3.Legendre.Third.Dependent
end

#lint+ docBlameThm
