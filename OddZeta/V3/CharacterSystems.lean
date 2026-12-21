module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterDiagram
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Simultaneous primitive Dirichlet values from marked cube data · v3.0.0

The group is the one fixing the actual common cyclotomic field. At
weight one only the split Tate and positive path presentations are
used. The higher data refer exclusively to nonsingular relative cubes
and to their motivic, Hodge and arithmetic realizations. The fixed-line
test is kept separate from all these geometric inputs.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character

open Finset

/-- Elementary geometric data for the logarithmic part alone. -/
structure BasicGeometry where
  /-- Geometric presentations over the specified common fields. -/
  rows : ∀ s : Finset Index, RowTheory (group s) ℚ_[2]
  /-- The split Tate system in the two marked bases. -/
  tateRow : ∀ s, (rows s).presented Bool (fun g => pairRow (tate g.val)) (pairRow tau)
  /-- Relative multiplicative group, path and positive loop. -/
  paths : ∀ s, Kummer.PathRule (rows s)
  /-- Rational diagonal changes of bases on marked pairs. -/
  scale : ∀ s, Kummer.ScaleRule (rows s)

/-- Elementary comparisons on the marked argument list are consequences
of the path rule and the calculation in the fixed field. -/
theorem BasicGeometry.elementary (D : BasicGeometry) (p : Finset Nat.Primes) (s : Finset Index) :
    Elementary p s (group s) (D.rows s) :=
  Character.elementary (D.tateRow s) (D.paths s) (D.scale s)

/-- The primitive weight-one indices. -/
abbrev First := {i : Index // i.j = 1}

/-- Natural inclusion of the first-weight list into the full list. -/
def includeFirst : Option (Nat.Primes ⊕ First) → Option (Nat.Primes ⊕ Index) :=
  Option.map (Sum.map id Subtype.val)

/-- Replacing the normalized Tate period by π preserves independence. -/
theorem replace_tate {I : Type} (u : I → ℂ)
    (h : AlgebraicIndependent AlgNumbers (fun i : Option I => i.elim tau u)) :
    AlgebraicIndependent AlgNumbers (fun i : Option I => i.elim (Real.pi : ℂ) u) := by
  let a : Option I → AlgNumbers := fun i => i.elim (2 * algI)⁻¹ (fun _ => 1)
  have ha : ∀ i, a i ≠ 0 := by
    rintro (_ | i)
    · exact inv_ne_zero (mul_ne_zero (by norm_num)
        (show algI ≠ 0 from fun e => Complex.I_ne_zero (congrArg Subtype.val e)))
    · exact one_ne_zero
  convert affine_powers h a (fun _ => 0) (fun _ => 1) ha (fun _ => one_ne_zero) using 1
  funext i
  rcases i with (_ | i)
  · simp only [a, Option.elim_none, map_zero, add_zero, map_inv₀, map_mul, map_ofNat,
      pow_one, tau]
    change (Real.pi : ℂ) = (2 * Complex.I)⁻¹ * _
    rw [show 2 * (Real.pi : ℂ) * Complex.I = 2 * Complex.I * Real.pi by ring,
      inv_mul_cancel_left₀ (mul_ne_zero (by norm_num) Complex.I_ne_zero)]
  · simp [a]

/-- All prime logarithms and all primitive nonprincipal even values at
one, jointly with π. There are no higher-weight or finite arithmetic
comparison hypotheses in this statement. -/
theorem joint_first (D : BasicGeometry) (test : ∀ s, (D.rows s).FixedLine) :
    AlgebraicIndependent AlgNumbers (values ∘ includeFirst) := by
  classical
  let f := fun i : Nat.Primes ⊕ First => values (includeFirst (some i))
  have hval : values ∘ includeFirst = fun i => i.elim (Real.pi : ℂ) f := by
    funext i
    cases i <;> rfl
  rw [hval]
  apply replace_tate
  apply algebraicIndependent_of_finite_type
  intro t ht
  let u := ht.toFinset.eraseNone
  let p := u.toLeft
  let s := u.toRight.image Subtype.val
  have hs : ∀ i ∈ s, i.j = 1 := by
    intro i hi
    obtain ⟨v, _, rfl⟩ := mem_image.mp hi
    exact v.property
  have cover (i : t) : ∃ a : Option (p ⊕ s),
      Option.map (Sum.map Subtype.val Subtype.val) a = includeFirst i.val := by
    rcases i with ⟨_ | (q | n), hi⟩
    · exact ⟨none, rfl⟩
    · have hm : q ∈ p := mem_toLeft.mpr (mem_eraseNone.mpr (ht.mem_toFinset.mpr hi))
      exact ⟨some (.inl ⟨q, hm⟩), rfl⟩
    · have hm : n ∈ u.toRight := mem_toRight.mpr (mem_eraseNone.mpr (ht.mem_toFinset.mpr hi))
      exact ⟨some (.inr ⟨n.val, mem_image_of_mem _ hm⟩), rfl⟩
  choose e he using cover
  have hin : Function.Injective includeFirst :=
    Option.map_injective (Function.injective_id.sumMap Subtype.val_injective)
  have hinj : Function.Injective e := by
    intro i j h
    exact Subtype.ext (hin ((he i).symm.trans ((congrArg (Option.map
      (Sum.map Subtype.val Subtype.val)) h).trans (he j))))
  convert (finite_first (D.elementary p s) hs (test s)).comp e hinj using 1
  funext i
  rw [Function.comp_apply, he]
  rcases i with ⟨_ | (q | n), _⟩ <;> rfl

/-- Geometric and comparison data for actual nonsingular relative cubes.
No data are required for an empty weight or the singular angle. -/
structure Geometry extends BasicGeometry where
  /-- Marked extensions and their integral Baer operations. -/
  extensions : ∀ s, Extensions (group s) (rows s)
  /-- Localization, marked forms and arithmetic realizations on the
  common cyclotomic field for each active degree above one. -/
  cubes : ∀ p s w, 1 < w → Nonempty (Grade p s w) →
    Cube.Weight p s w (group s) (rows s) (extensions s)

/-- Assembly of the marked degrees, including all sign and denominator
corrections even when conductor one occurs. -/
def Geometry.degrees (D : Geometry) : ByDegree where
  group _ := Character.group
  rows _ := D.rows
  elementary := D.toBasicGeometry.elementary
  upper p s w hw := by
    classical
    by_cases h : Nonempty (Grade p s w)
    · exact (D.cubes p s w hw h).degree hw (D.scale s)
    · exact Degree.empty fun i => h ⟨i⟩

/-- The simultaneous primitive Dirichlet theorem under the elementary
geometric presentation rules, the comparison data on the relative cubes
and the fixed-line test. The numerical family consists of π, log p and
the actual noncritical primitive L-values of all conductors and weights. -/
theorem joint_geometric (D : Geometry) (test : ∀ s, (D.rows s).FixedLine) :
    AlgebraicIndependent AlgNumbers values :=
  joint_by_degree D.degrees (fun _ s => test s)

/-- The result retains two separately indexed coordinates for a nonreal
character and its inverse and identifies their numerical conjugacy. -/
theorem conjugates_geometric (D : Geometry) (test : ∀ s, (D.rows s).FixedLine)
    (i : Index) (hi : i.χ ≠ i.χ⁻¹) :
    AlgebraicIndependent AlgNumbers (fun b : Bool =>
      if b then starRingEnd ℂ i.value else i.value) :=
  conjugate_pair D.degrees.integral (fun _ s => test s) i hi

end OddZeta.V3.Character

#lint+ docBlameThm

