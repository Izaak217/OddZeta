module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterLogRow
public import OddZeta.V3.CharacterConjugation

/-! # Assembly with explicit first-weight entries · v3.0.0

A system is specified by its elementary geometric rules and by the
higher-weight comparisons. The logarithmic comparisons are constructed
from scratch in the fixed field. Every weight, including the empty
ones, is handled on the same arithmetic subgroup.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character

variable {p : Finset Nat.Primes} {s : Finset Index} {w : ℕ}
  {H : Subgroup Gamma} {R : RowTheory H ℚ_[2]}

/-- Comparison data confined to an individual degree. -/
structure Degree (p : Finset Nat.Primes) (s : Finset Index) (w : ℕ)
    (H : Subgroup Gamma) (R : RowTheory H ℚ_[2]) where
  /-- Arithmetic entries. -/
  b : Grade p s w → H → ℚ_[2]
  /-- The triangular group law. -/
  comp : ∀ i, b i ∈ entries H w
  /-- The marked geometric rows at the chosen embedding. -/
  row : ∀ i, R.presented Bool (fun g => pairRow (b i g)) (pairRow (arch p s i.val 1))
  /-- Integral marked comparison on the original pool of columns. -/
  source : IntegralSource H w b (fun i => regulator p s i.val)

/-- Empty weights use a zero source and its zero cochains. -/
def Degree.empty (h : Grade p s w → False) : Degree p s w H R where
  b := 0
  comp i := (h i).elim
  row i := (h i).elim
  source :=
    { B := Fin 0 → ℤ
      c := 0
      m := 1
      positive := Nat.zero_lt_one
      reg := 0
      hodge := fun i => (h i).elim
      z := 0
      offset := 0
      twist := fun i => (h i).elim
      red := 0
      injective := fun _ _ _ _ => ⟨0, Subsingleton.elim _ _⟩
      compatible := fun _ _ i => (h i).elim }

/-- Geometric presentation of the elementary Tate and Kummer pairs. -/
structure Elementary (p : Finset Nat.Primes) (s : Finset Index)
    (H : Subgroup Gamma) (R : RowTheory H ℚ_[2]) : Prop where
  /-- Finite field of definition. -/
  finite : H.index ≠ 0
  /-- The field contains the marked arguments. -/
  fixes : Kummer.Fixes p s H
  /-- The split Tate line. -/
  tateRow : R.presented Bool (fun g => pairRow (tate g.val)) (pairRow tau)
  /-- Positive Kummer path presentation. -/
  path : Kummer.PathRule R
  /-- Rational change of scale on marked systems. -/
  scale : Kummer.ScaleRule R

namespace Elementary

variable (E : Elementary p s H R)

/-- The first-weight comparison on real primes and conjugate logarithm pairs. -/
def first : Degree p s 1 H R where
  b := Kummer.canonical E.fixes
  comp := Kummer.canonical_mem E.fixes
  row := Kummer.canonical_row E.fixes E.path E.scale
  source := Kummer.first E.finite E.fixes

/-- Assemble the degree data, obtaining the logarithmic part from the
elementary geometric rules. -/
def degree (upper : ∀ w, 1 < w → Degree p s w H R) : ∀ w, Degree p s w H R
  | 0 => Degree.empty (fun i => (weight_pos p s i.val).ne' i.property)
  | 1 => E.first
  | n + 2 => upper (n + 2) (by omega)

/-- The integral comparison over the whole finite list. -/
def assemble (upper : ∀ w, 1 < w → Degree p s w H R) : IntegralComparison p s H R where
  finite := E.finite
  b g c := (E.degree upper (weight p s c)).b ⟨c, rfl⟩ g
  comp g l c := (E.degree upper (weight p s c)).comp ⟨c, rfl⟩ g l
  tateRow := E.tateRow
  row c := (E.degree upper (weight p s c)).row ⟨c, rfl⟩
  source w := by
    have he : (fun i : Grade p s w =>
        (E.degree upper (weight p s i.val)).b ⟨i.val, rfl⟩) = (E.degree upper w).b := by
      funext i
      rcases i with ⟨c, rfl⟩
      rfl
    rw [he]
    exact (E.degree upper w).source

end Elementary

/-- Finite logarithmic lists need no comparison in positive degree above one. -/
theorem finite_first (E : Elementary p s H R) (hs : ∀ i ∈ s, i.j = 1) (test : R.FixedLine) :
    AlgebraicIndependent AlgNumbers (fun i : Option (p ⊕ s) =>
      tateValues (Option.map (Sum.map Subtype.val Subtype.val) i)) := by
  refine (E.assemble fun w hw => Degree.empty ?_).finite_result test
  rintro ⟨q | ⟨i, a⟩, hi⟩
  · exact hw.ne hi
  · exact hw.ne ((hs i.val i.property).symm.trans hi)

/-- The elementary data and individual higher-degree inputs for all tests. -/
structure ByDegree where
  /-- The common group at each finite test. -/
  group : Finset Nat.Primes → Finset Index → Subgroup Gamma
  /-- Presentation theory at that level. -/
  rows : ∀ p s, RowTheory (group p s) ℚ_[2]
  /-- The elementary geometry in every test. -/
  elementary : ∀ p s, Elementary p s (group p s) (rows p s)
  /-- Only degrees strictly above one require further comparisons. -/
  upper : ∀ p s w, 1 < w → Degree p s w (group p s) (rows p s)

/-- Forget the decomposition after constructing the logarithmic comparisons. -/
def ByDegree.integral (D : ByDegree) : IntegralSystems where
  group := D.group
  rows := D.rows
  data p s := (D.elementary p s).assemble (D.upper p s)

/-- The full simultaneous list with no arithmetic comparison assumed
at the logarithmic weight. -/
theorem joint_by_degree (D : ByDegree) (test : ∀ p s, (D.rows p s).FixedLine) :
    AlgebraicIndependent AlgNumbers values :=
  joint_integral D.integral test

end OddZeta.V3.Character

#lint+ docBlameThm

