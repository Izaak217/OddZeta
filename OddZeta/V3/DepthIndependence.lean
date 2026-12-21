module

import Batteries.Tactic.Lint
public import OddZeta.V3.DepthReach

import Mathlib.Algebra.MvPolynomial.Funext

/-! # Relative algebraic independence of the inverted path coordinates · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Binary


open MvPolynomial

variable {G K F : Type} [Group G] [Field K] [Field F] [Algebra F ℂ] {n : ℕ}

/-- One finite comparison for one polynomial, including the finite
selection of old coefficients used when clearing its denominators. The
ambient representations and endpoints can change with the polynomial. -/
structure Test (R : RowTheory G K) (z : Fin n → ℂ) (p : MvPolynomial (Fin n) F) where
  /-- The finite direct sum of restricted column spaces. -/
  V : Type
  /-- Additive structure on that space. -/
  [addV : AddCommGroup V]
  /-- Complex realization following scalar extension. -/
  [modV : Module ℂ V]
  /-- Complete word block. -/
  W : Type
  /-- Additive structure on the word block. -/
  [addW : AddCommGroup W]
  /-- Complex structure on the word block. -/
  [modW : Module ℂ W]
  /-- Sorted block. -/
  U : Type
  /-- Additive structure on the sorted block. -/
  [addU : AddCommGroup U]
  /-- Complex structure on the sorted block. -/
  [modU : Module ℂ U]
  /-- Points at which the Lyndon coordinates are selected. -/
  I : Type
  /-- Finitely many marked points per test. -/
  [finiteI : Fintype I]
  /-- Coefficient paths. -/
  O : Type
  /-- First Kummer functionals. -/
  T : Type
  /-- The ambient path representations with their first shifts. -/
  paths : Paths ℂ V W U I O T
  /-- Common truncation. -/
  N : ℕ
  /-- Reading the word columns. -/
  L : Truncation paths.F paths.Z N
  /-- No extraneous column summands after restriction. -/
  span : Paths.Spanning L
  /-- Observed de Rham columns in comparison coordinates. -/
  v : Fin n → V
  /-- Chosen branch of each period at the initial comparison. -/
  f : Module.Dual ℂ V
  /-- The distinguished columns have constant term one. -/
  unit : ∀ i, f (paths.target i (L.col [])) = 1
  /-- Numerical evaluation on the indicated columns. -/
  reads : ∀ j, f (v j) = z j
  /-- Ordered Lyndon cuts, with triangular comparison. -/
  selected : Paths.Selection L v
  /-- Independence of the exterior columns on pairs of functionals. -/
  exterior : paths.Separated
  /-- Arithmetic orbit in the same coordinates. -/
  orbit : Set (Module.Dual ℂ V)
  /-- The original row lies in the orbit. -/
  initial : f ∈ orbit
  /-- The orbit ideal is stable under the homogeneous first jumps. -/
  first : ∀ u, paths.move u ∈ TensorRow.stable orbit
  /-- The old coefficients cleared into the formal column polynomial. -/
  cleared : MvPolynomial V ℂ
  /-- Common numerical multiplier. -/
  scalar : ℂ
  /-- Denominators were nonzero at the original comparison. -/
  nz : scalar ≠ 0
  /-- Specialization requires only the old readings to remain fixed. -/
  specialize : ∀ g : Module.Dual ℂ V, (∀ w ∈ paths.fixedSpace, g w = f w) →
    aeval g cleared = scalar * aeval (fun j => g (v j)) p
  /-- One compatible quotient of the tensor test. -/
  Q : ReducedRow R
  /-- Cleared algebraic column. -/
  c : Q.ι → AlgNumbers
  /-- The same quotient at all translates. -/
  translated : Module.Dual ℂ V → Q.ι → ℂ
  /-- Evaluation through the tensor column at the comparison. -/
  value : (∑ i, algebraMap AlgNumbers ℂ (c i) * Q.v i) = aeval f cleared
  /-- Translation of the same column on the finite orbit. -/
  matrix : ∀ g ∈ orbit, (∑ i, algebraMap AlgNumbers ℂ (c i) * translated g i) =
    aeval g cleared

attribute [instance] Test.addV Test.modV Test.addW Test.modW Test.addU Test.modU Test.finiteI

/-- No nontrivial polynomial can vanish on the selected path values.
The arithmetic spanning on the reduced row and the movement of the
inverted words are derived separately. -/
theorem Test.vanish {R : RowTheory G K} {z : Fin n → ℂ} {p : MvPolynomial (Fin n) F}
    (A : Test R z p) (h : R.FixedLine) (hp : aeval z p = 0) (b : Fin n → ℂ) :
    aeval b p = 0 := by
  have he : aeval A.f A.cleared = 0 := by
    rw [A.specialize A.f (fun _ _ => rfl), funext A.reads, hp, mul_zero]
  have hc : A.c = 0 := A.Q.column h _ (A.value.trans he)
  have hv : TensorRow.Vanishes A.orbit A.cleared := by
    intro g hg
    rw [← A.matrix g hg, hc]
    simp
  obtain ⟨g,hg,hs,ho⟩ := A.selected.reach A.first A.exterior A.span A.initial A.unit b
  have hz := hg A.cleared hv
  rw [A.specialize g ho, funext hs] at hz
  exact (mul_eq_zero.mp hz).resolve_left A.nz

/-- The base field can be infinite. Only one finite marked comparison
is required for the coefficients of each polynomial separately. -/
theorem independent {z : Fin n → ℂ} (R : MvPolynomial (Fin n) F → RowTheory G K)
    (test : ∀ p, (R p).FixedLine)
    (data : ∀ p, Nonempty (Test (R p) z p)) :
    AlgebraicIndependent F z := by
  apply algebraicIndependent_iff.mpr
  intro p hp
  obtain ⟨A⟩ := data p
  apply MvPolynomial.map_injective (algebraMap F ℂ) (algebraMap F ℂ).injective
  apply MvPolynomial.funext
  intro b
  rw [MvPolynomial.eval_map, map_zero, map_zero]
  exact A.vanish (test p) hp b

end OddZeta.V3.Binary

#lint+ docBlameThm
