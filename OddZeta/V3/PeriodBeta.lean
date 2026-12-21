module

import Batteries.Tactic.Lint
public import OddZeta.V3.PeriodBetaOrbit
public import OddZeta.V3.PeriodOldRow



/-! # Odd-level incomplete beta values on a joint marked row · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Period


open Beta Finset
open scoped Classical
variable {I : Type} {q : I → ℕ} {J : I → Type} [∀ i, LinearOrder (J i)]
    [Fintype I] [∀ i, Fintype (J i)] {t : ∀ i, J i → ℝ}
    {B : IntermediateField ℚ ℂ}

/-- Data for one relation in the odd-level array. Dyadic scalars
are allowed to split the rotation factors. The polynomial coefficients
are taken before passage to the algebraic closure of the old field. -/
structure BetaPacket (q : I → ℕ) (t : ∀ i, J i → ℝ) (N : ℕ)
    (c : Powers (Affine q J) N → B) where
  /-- Arithmetic group over the common field of definition. -/
  G : Type
  /-- Arithmetic group law. -/
  [group : Group G]
  /-- A coefficient field splitting the rotations. -/
  K : Type
  /-- Field structure. -/
  [field : Field K]
  /-- The dyadic coefficient embedding. -/
  [alg : Algebra ℚ_[2] K]
  /-- Characteristic of the coefficient field. -/
  [char : CharZero K]
  /-- Pure actions after fixing all endomorphisms. -/
  S : Type
  /-- The CM image is commutative. -/
  [comm : CommGroup S]
  /-- Finite coefficient comparison. -/
  T : RowTheory G K
  /-- One old row suffices for the whole list. -/
  old : OldRow T c
  /-- Pure image. -/
  π : G →* S
  /-- Tate action. -/
  τ : G →* Kˣ
  /-- The pure system includes the Tate line. -/
  multiplier : ∀ g ∈ π.ker, τ g = 1
  /-- Mixed Tate dimension. -/
  n : ℕ
  /-- Mixed Tate image. -/
  σ : G →* Matrix (Fin n) (Fin n) K
  /-- Filtration of the mixed system. -/
  layers : Triangular.Old σ τ
  /-- Matrix entries of the coefficient row. -/
  read : ReadOld π σ old.r
  /-- Polarizations of the compact curves. -/
  P : ∀ i, Polarization K (q i)
  /-- Compact path displacements. -/
  p : G → First K q J
  /-- Action on punctures. -/
  d : G → Dual K q J
  /-- Compact geometry and projections to the primitive factors. -/
  D : Arithmetic π τ P p
  /-- Point criterion modulo torsion, separately at each primitive factor. -/
  points : ∀ a, (D.A a).Independent
  /-- Residue paths in the same markings as compact displacements. -/
  poles : PoleMarkings D d
  /-- Full relative matrices. -/
  R : Relative D d
  /-- The analytic integral comparisons. -/
  V : Evaluation q t
  /-- A single comparison of the joined symmetric power. -/
  compared : T.presented (Powers (Affine q J) N)
    (fun g => moments N ((R.charts g).move 1 0)) (moments N (V.C.move 1 0))
  /-- Tensor closure of the comparison theory. -/
  pair : PairClosed T
  /-- The fixed line test. -/
  fixed : T.FixedLine

/-- Arithmetic density and the mixed coefficient presentation force
each coefficient to vanish, without a numerical independence premise. -/
theorem BetaPacket.detect {N : ℕ} {c : Powers (Affine q J) N → B} (D : BetaPacket q t N c)
    (hc : (∑ i, c i • moments N (readValues q t) i) = 0) : ∀ i, c i = 0 := by
  let := D.group
  let := D.field
  let := D.alg
  let := D.char
  let := D.comm
  have hp := D.compared
  simp only [Relative.readings,Evaluation.column] at hp
  exact D.old.affine D.fixed D.pair
    (v := fun g => readAffine (D.p g) (D.R.raw g)) hp
    (fun H hH => beta_fibre D.D D.points D.poles D.R D.layers D.multiplier D.read H hH N) hc

/-- Independence of all selected incomplete beta integrals over the
earlier field. Each finite coefficient list is tested separately. -/
theorem beta_independent (data : ∀ N (c : Powers (Affine q J) N → B),
    Nonempty (BetaPacket q t N c)) : AlgebraicIndependent B (readValues q t) := by
  let : Infinite B := Infinite.of_injective (algebraMap ℚ B) (algebraMap ℚ B).injective
  apply of_moments
  intro N
  rw [Fintype.linearIndependent_iff]
  intro c hc
  obtain ⟨D⟩ := data N c
  exact D.detect hc

end OddZeta.V3.Period

#lint+ docBlameThm
