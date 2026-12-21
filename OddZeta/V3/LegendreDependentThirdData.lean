module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreThirdIncrement
public import OddZeta.V3.AbelianRankDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Dependent third-kind values · v3.0.2

Actual endpoints, coordinates modulo torsion, the symmetric normalization,
and the ordinary coefficient field for a finite family of curves.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Third.Dependent

open Forms Forms.Abel Beta
open scoped Classical

variable {I : Type} {J : I → Type} [∀ i, LinearOrder (J i)] {D : Samples J}

/-- The basis endpoint types, separately for each curve. -/
abbrev Fiber (s : D.Selection) (i : I) := ↥(s.S i)

/-- The coefficient multiplying the third-kind reading. -/
def scale (D : Samples J) (i : I) (j : J i) : ℂ := A (D.m i) (D.t i j)

/-- An ordinary first-kind reading. -/
def first (D : Samples J) (i : I) (j : J i) : ℂ := F (D.m i) (D.t i j)

/-- The coefficient of the first-kind correction in the symmetric expression. -/
def offset (D : Samples J) (i : I) (j : J i) : ℂ :=
  scale D i j + G (D.m i) (D.t i j)

/-- The actual symmetric normalized third-kind reading. -/
def T (D : Samples J) (p : Square J) : ℂ :=
  scale D p.1 p.2.2 * value D p - offset D p.1 p.2.2 * first D p.1 p.2.1

omit [∀ i, LinearOrder (J i)] in
/-- The scalar is nonzero at every prescribed endpoint. -/
theorem scale_ne (D : Samples J) (i : I) (j : J i) : scale D i j ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (A_pos (D.hm i) (D.ht i j)).ne'

omit [∀ i, LinearOrder (J i)] in
/-- Symmetry holds including coincident arguments on the same curve. -/
theorem swap (D : Samples J) (i : I) (j k : J i) :
    T D ⟨i,j,k⟩ = T D ⟨i,k,j⟩ := by
  have h := congrArg Complex.ofReal (Forms.symmetry (D.hm i)
    (Set.Ioo_subset_Icc_self (D.ht i j)) (Set.Ioo_subset_Icc_self (D.ht i k)))
  simpa only [T,scale,offset,first,value,Complex.ofReal_mul,Complex.ofReal_sub,
    Complex.ofReal_add] using h

/-- The base contains algebraic scalars, the Tate period and all ordinary
readings. No logarithms attached to the dependent poles are included by definition. -/
structure Ground (D : Samples J) (B : IntermediateField ℚ ℂ) : Prop where
  /-- Algebraic scalars. -/
  alg : algebraicClosure ℚ ℂ ≤ B
  /-- Full Tate period, including its sign and normalization. -/
  tate : 2*(Real.pi:ℂ)*Complex.I ∈ B
  /-- Actual complete and ordinary entries. -/
  ordinary : ∀ j, D.ordinary j ∈ B

variable {B : IntermediateField ℚ ℂ}

omit [∀ i, LinearOrder (J i)] in
/-- Every coefficient A is in the ground field. -/
theorem Ground.scale_mem (g : Ground D B) (i : I) (j : J i) :
    scale D i j ∈ B :=
  g.alg (A_mem (D.hm i) (D.ht i j) (D.algm i) (D.algt i j))

omit [∀ i, LinearOrder (J i)] in
/-- Membership for the first-kind factor. -/
theorem Ground.first_mem (g : Ground D B) (i : I) (j : J i) :
    first D i j ∈ B :=
  g.ordinary (.inr (.inr (.inr (.inl ⟨i,j⟩))))

omit [∀ i, LinearOrder (J i)] in
/-- Membership for the other factor of the correction. -/
theorem Ground.offset_mem (g : Ground D B) (i : I) (j : J i) :
    offset D i j ∈ B :=
  B.add_mem (g.scale_mem i j) (g.ordinary (.inr (.inr (.inr (.inr ⟨i,j⟩)))))

variable [∀ i, Fintype (J i)]

/-- Actual rational coordinates in the marked point group modulo torsion. -/
def coord (s : D.Selection) (i : I) (j : J i) : Fiber s i → ℚ :=
  ((Submodule.mem_span_range_iff_exists_fun ℚ).mp (s.spans i j)).choose

omit [∀ i, LinearOrder (J i)] in
/-- These coefficients realize the equality on the original group. -/
theorem coord_eq (s : D.Selection) (i : I) (j : J i) :
    ∑ b : Fiber s i, coord s i j b • rationalPoint (D.hm i) (D.t i b) =
      rationalPoint (D.hm i) (D.t i j) :=
  ((Submodule.mem_span_range_iff_exists_fun ℚ).mp (s.spans i j)).choose_spec

/-- A selected point has its usual coordinate vector. -/
theorem coord_basis (s : D.Selection) (i : I) (a b : Fiber s i) :
    coord s i a b = if a = b then 1 else 0 := by
  let f (u : Fiber s i) := coord s i a u - (if a = u then 1 else 0)
  have hz : ∑ u : Fiber s i, f u • rationalPoint (D.hm i) (D.t i u) = 0 := by
    simp only [f,sub_smul,Finset.sum_sub_distrib,coord_eq,ite_smul,one_smul,zero_smul]
    simp
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp (s.independent i) f hz b)

end OddZeta.V3.Legendre.Third.Dependent
end

#lint+ docBlameThm
