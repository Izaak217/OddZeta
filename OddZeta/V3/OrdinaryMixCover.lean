module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixLoop
public import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixCover · v3.0.0

The explicitly punctured algebraic cover u^m = P(s), u ≠ 0, over
the algebraic numbers. It is standard étale over the affine line,
so smooth of rank one, and admits evaluation on each nonzero branch.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace Cover

open Polynomial KaehlerDifferential

/-- The affine parameter ring over the algebraic numbers. -/
abbrev R := (AlgNumbers)[X]

/-- A standard étale presentation of the curve, with precisely the
zero locus of the radical removed. -/
def cover {m : ℕ} (hm : 0 < m) (P : R) : StandardEtalePair R where
  f := X^m - C P
  monic_f := monic_X_pow_sub_C P hm.ne'
  g := X
  cond := by
    refine ⟨C (C (m:AlgNumbers)⁻¹),0,m-1,?_⟩
    rw [map_sub,derivative_X_pow,derivative_C,sub_zero,mul_zero,add_zero,mul_right_comm,
      ← map_mul,← C_eq_natCast,← map_mul,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'),
      map_one,map_one,one_mul]

variable (T : StandardEtalePair R)

/-- The usual presentation of this algebra by its own root. -/
def presentation : StandardEtalePresentation R T.Ring :=
  ⟨T,T.X,T.hasMap_X,by simpa [StandardEtalePair.lift_X_left] using Function.bijective_id⟩

/-- Regular functions become ordinary polynomials after multiplication
by a power of the inverted variable. -/
theorem clear (hg : T.g = X) (a : T.Ring) :
    ∃ q : R[X], ∃ k : ℕ, a * T.X ^ k = aeval T.X q := by
  obtain ⟨q,k,hq⟩ := (presentation T).exists_mul_aeval_x_g_pow_eq_aeval_x a
  change a * aeval T.X T.g ^ k = aeval T.X q at hq
  rw [hg,aeval_X] at hq
  exact ⟨q,k,hq⟩

/-- A regular inverse for the chosen variable in the punctured chart. -/
theorem inverse (hg : T.g = X) : ∃ a : T.Ring, T.X * a = 1 := by
  have hu := T.hasMap_X.2
  rw [hg,aeval_X] at hu
  exact hu.exists_right_inv

variable [Algebra AlgNumbers T.Ring] [IsScalarTower AlgNumbers R T.Ring]

/-- Standard étaleness over the polynomial ring gives smoothness
over the base field. -/
theorem smooth : Algebra.Smooth AlgNumbers T.Ring := by
  let : Algebra.Smooth AlgNumbers R := {}
  let : Algebra.Smooth R T.Ring := {}
  exact Algebra.Smooth.comp AlgNumbers R T.Ring

/-- All stalks have differential rank one, including on a disconnected cover. -/
theorem rank : Module.rankAtStalk (R := T.Ring) Ω[T.Ring⁄AlgNumbers] = 1 := by
  have h := isBaseChange_of_formallyEtale AlgNumbers R T.Ring
  have hp := (Module.rankAtStalk_eq_of_equiv
    (KaehlerDifferential.polynomialEquiv AlgNumbers)).trans Module.rankAtStalk_self
  funext p
  rw [Module.rankAtStalk_isBaseChange h p,hp]
  rfl

/-- Evaluation at an honest complex point, fixing all algebraic scalars. -/
theorem evaluation {m : ℕ} {P : R} (hf : T.f = X^m - C P) (hg : T.g = X)
    {s u : ℂ} (hu : u ≠ 0) (he : u^m = aeval s P) :
    ∃ c : T.Ring →ₐ[AlgNumbers] ℂ, c T.X = u ∧
      ∀ p : R, c (algebraMap R T.Ring p) = aeval s p := by
  let : Algebra R ℂ := (aeval (R := AlgNumbers) s).toRingHom.toAlgebra
  let : IsScalarTower AlgNumbers R ℂ := IsScalarTower.of_algebraMap_eq
    (fun a => ((aeval (R := AlgNumbers) s).commutes a).symm)
  have h : T.HasMap u := by
    constructor
    · rw [hf,map_sub,map_pow,aeval_X,aeval_C,sub_eq_zero]
      exact he
    · rw [hg,aeval_X]
      exact isUnit_iff_ne_zero.mpr hu
  exact ⟨(T.lift u h).restrictScalars AlgNumbers,T.lift_X u h,(T.lift u h).commutes⟩

end Cover

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
