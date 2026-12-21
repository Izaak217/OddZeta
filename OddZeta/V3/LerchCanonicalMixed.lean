module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchCanonical
public import OddZeta.V3.LerchExteriorMixed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The primitive Lerch theorem from cyclotomic and fixed-line comparisons · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Canonical

open Finset
open scoped Classical

open Primitive Abelian Alternating


variable {J : Finset Index}

/-- The rank bound and the marked comparisons of the mixed Tate objects.
A basis, its Fourier coefficients and even the covering of the pure
kernel are consequences of these inputs. -/
abbrev Comparisons : Prop := CyclotomicComparisons canonical

/-- Product rows with the two low-order bases specified by the caller. -/
def Rows (G : Comparisons) (A : Selection (first J)) (B : Selection (second J)) : Prop :=
  Products.Stages (classes G.presentations A B)

/-- The two normalized column kernels suffice for the upper bound. -/
theorem field_eq (G : Comparisons) (A : Selection (first J)) (B : Selection (second J)) :
    IntermediateField.adjoin comparisonField (Set.range (entries J)) =
      IntermediateField.adjoin comparisonField (Set.range (entries J ∘ selected A B)) :=
  adjoin_entries A B (kernels G.presentations J).1 (kernels G.presentations J).2

/-- The upper bound, including the exceptional cubic, uses no fixed-line
or arithmetic translation hypothesis. -/
theorem required (G : Comparisons)
    (h : AlgebraicIndependent AlgNumbers (Sum.elim (entries J) Character.values)) :
    (∀ i ∈ J, ¬i.Cubic) ∧ LinearIndependent AlgNumbers (first J) ∧
      LinearIndependent AlgNumbers (second J) :=
  necessary G.presentations h

variable {A : Selection (first J)} {B : Selection (second J)}

/-- Joint independence after selection, relative transcendence degree
and the whole affine ideal on the original numerical list. -/
theorem complete (C : Character.Systems) (tc : ∀ p s, (C.rows p s).FixedLine)
    (G : Comparisons) (rows : Rows G A B) :
    Conclusion J canonical (exterior bracketTensor_universal G.presentations) A B :=
  conclusion C tc G.presentations rows

/-- Independence of the actual joint numerical family is equivalent to
the two ranks and the absence of the exceptional ordinary cubic. -/
theorem joint (C : Character.Systems) (tc : ∀ p s, (C.rows p s).FixedLine)
    (G : Comparisons) (rows : Rows G A B) :
    AlgebraicIndependent AlgNumbers (Sum.elim (entries J) Character.values) ↔
      (∀ i ∈ J, ¬i.Cubic) ∧ LinearIndependent AlgNumbers (first J) ∧
        LinearIndependent AlgNumbers (second J) :=
  (complete C tc G rows).joint_criterion

/-- The actual degree count over the complete old field does not need
independence of the benchmark itself. -/
theorem relative (G : Comparisons) (rows : Rows G A B) :
    Algebra.trdeg comparisonField (IntermediateField.adjoin comparisonField
      (Set.range (entries J))) = (newCount J (first J) (second J) : Cardinal) :=
  trdeg_entries A B (kernels G.presentations J).1 (kernels G.presentations J).2
    (Products.Stages.independent (J := J) (A := A) (B := B)
      (D := Rotation.restrict canonical)
      (E := actualExterior (exterior bracketTensor_universal G.presentations))
      (L := classes G.presentations A B) rows)

end OddZeta.V3.Lerch.Canonical
end

#lint+ docBlameThm
