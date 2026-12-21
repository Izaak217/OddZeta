module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreScale
public import OddZeta.V3.LegendreActual
public import OddZeta.V3.EllipticPairing
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreTable · v3.0.0

Actual analytic entries for the compact and affine tables, with
the exact scalar transfer to the candidate theorem.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre

variable {p q l : ℕ}


open Forms Elliptic
open scoped Classical

variable {I : Type} {J : I → Type} [∀ i, LinearOrder (J i)]

/-- All path entries, grouped first by curve and then by endpoint.
There are two ordinary coordinates and one for each upper-triangle pole. -/
abbrev Slots {I : Type} (J : I → Type) [∀ i, LinearOrder (J i)] :=
  Σ i, Σ j : J i, Unit ⊕ Unit ⊕ Poles j

/-- Real algebraic input data for a family of curves. -/
structure Samples {I : Type} (J : I → Type) where
  /-- Real parameters. -/
  m : I → ℝ
  /-- Real marked abscissae. -/
  t : ∀ i, J i → ℝ
  /-- The bounded real components are nondegenerate. -/
  hm : ∀ i, m i ∈ Set.Ioo (0:ℝ) 1
  /-- All endpoints are interior. -/
  ht : ∀ i j, t i j ∈ Set.Ioo (0:ℝ) 1
  /-- Parameters are algebraic. -/
  algm : ∀ i, (m i:ℂ) ∈ algebraicClosure ℚ ℂ
  /-- Abscissae are algebraic. -/
  algt : ∀ i j, (t i j:ℂ) ∈ algebraicClosure ℚ ℂ

namespace Samples

variable (D : Samples J)

/-- The compact comparison matrices in column order ((X,Z),(Y,W)). -/
def M (i : I) : Mat ℂ := periodMatrix (D.m i)

/-- Actual path row with the unit column and the residue-normalized
third-kind integrals. -/
def row (i : I) (j : J i) : PathRow ℂ (Poles j) :=
  (1,((F (D.m i) (D.t i j):ℂ),G (D.m i) (D.t i j)),
    fun k => normalized (D.m i) (D.t i j) (D.t i k.val))

/-- Flatten the nonconstant entries of the path rows for the period table. -/
def x : Slots J → ℂ
  | ⟨i,j,.inl _⟩ => (D.row i j).2.1.1
  | ⟨i,j,.inr (.inl _)⟩ => (D.row i j).2.1.2
  | ⟨i,j,.inr (.inr k)⟩ => (D.row i j).2.2 k

/-- The unscaled entries in the theorem, with the upper triangle. -/
def paths : Slots J → ℂ
  | ⟨i,j,.inl _⟩ => F (D.m i) (D.t i j)
  | ⟨i,j,.inr (.inl _)⟩ => G (D.m i) (D.t i j)
  | ⟨i,j,.inr (.inr k)⟩ => P (D.m i) (D.t i j) (D.t i k.val)

/-- The actual numbers in the candidate theorem, in exactly the
label order of Period.retained. -/
def numbers : Period.Label I (Slots J) → ℂ :=
  Sum.elim (fun i => (K (D.m i):ℂ))
    (Sum.elim (fun i => (E (D.m i):ℂ)) (Sum.elim (fun i => (K (1-D.m i):ℂ)) D.paths))

omit [∀ i, LinearOrder (J i)] in
/-- Determinants in the Tate normalization. -/
theorem det_M (i : I) : det (D.M i) = (-1/4:ℂ) * (2*(Real.pi:ℂ)*Complex.I) :=
  determinant_tate (D.hm i)

/-- Path coordinates differ from their unscaled versions by explicit
nonzero algebraic scalars. -/
theorem path_scale (a : Slots J) :
    ∃ c : ℂ, c ∈ algebraicClosure ℚ ℂ ∧ c ≠ 0 ∧ D.x a = c * D.paths a := by
  rcases a with ⟨i,j,h|h|k⟩
  · exact ⟨1,one_mem _,one_ne_zero,(one_mul _).symm⟩
  · exact ⟨1,one_mem _,one_ne_zero,(one_mul _).symm⟩
  have hk := D.ht i k.val
  have hj := D.ht i j
  have ha := A_mem (D.hm i) hk (D.algm i) (D.algt i k.val)
  refine ⟨2*(A (D.m i) (D.t i k.val):ℂ),
    (algebraicClosure ℚ ℂ).mul_mem (by exact_mod_cast (algebraicClosure ℚ ℂ).natCast_mem 2) ha,
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (A_pos (D.hm i) hk).ne'),?_⟩
  rw [x,row,paths]
  dsimp only
  rw [(normalized_eq (D.hm i) ⟨hj.1.le,hj.2.le⟩ ⟨hk.1.le,hk.2.le⟩).2]
  push_cast
  rfl

/-- On the compact entries the only extra factor is i on K′.
On the affine entries it is 2A(t) on a pole coordinate. -/
theorem scale (a : Period.Label I (Slots J)) :
    ∃ c : ℂ, c ∈ algebraicClosure ℚ ℂ ∧ c ≠ 0 ∧
      Period.retained D.M D.x a = c * D.numbers a := by
  rcases a with i|i|i|a
  · exact ⟨1,one_mem _,one_ne_zero,(one_mul _).symm⟩
  · exact ⟨1,one_mem _,one_ne_zero,(one_mul _).symm⟩
  · refine ⟨Complex.I,I_mem,Complex.I_ne_zero,?_⟩
    change (periodMatrix (D.m i)).1.2 = Complex.I * (K (1-D.m i):ℂ)
    rw [periodMatrix_eq (D.hm i)]
  exact D.path_scale a

variable {B : IntermediateField ℚ ℂ}

/-- The final scalar transport from the actual fixed-line comparison
coordinates to the desired numbers. -/
theorem independent (hB : algebraicClosure ℚ ℂ ≤ B)
    (hi : AlgebraicIndependent B (Period.retained D.M D.x)) :
    AlgebraicIndependent B D.numbers := by
  apply unscale hi
  intro a
  obtain ⟨c,hc,hn,he⟩ := D.scale a
  exact ⟨c,hB hc,hn,he⟩

end Samples


end OddZeta.V3.Legendre

#lint+ docBlameThm
