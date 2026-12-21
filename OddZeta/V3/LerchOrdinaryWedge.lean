module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchOrdinaryFirst
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Testing every alternating coordinate of the ordinary dilogarithm matrix · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open Finset Boundary
open scoped Classical


namespace Ordinary

variable {V P W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {D : Places V P} {J : Finset Index}

/-- The elementary alternating test associated with two scalar functionals. -/
def wedge (L R : Module.Dual ℂ V) : V →ₗ[ℂ] V →ₗ[ℂ] ℂ :=
  L.smulRight R - R.smulRight L

/-- Its value is the usual two by two determinant. -/
theorem wedge_apply (L R : Module.Dual ℂ V) (u v : V) :
    wedge L R u v = L u * R v - L v * R u := by
  simp only [wedge, LinearMap.sub_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
    smul_eq_mul, mul_comm (R u)]

/-- The test vanishes on the diagonal. -/
theorem wedge_alternating (L R : Module.Dual ℂ V) (v : V) : wedge L R v v = 0 := by
  rw [wedge_apply, sub_self]

/-- The matrix with any alternating pairing is the corresponding sum of actual
single-argument symbols over the algebraic numbers. -/
theorem matrix_evaluate (D : Places V P) (B : V →ₗ[ℂ] V →ₗ[ℂ] W)
    (hb : ∀ x, B x x = 0) (i : lowPart J 2) :
    matrixTwo J D.v B i = i.val.evaluate 2 (fun x => B (D.left x) (D.v x)) := by
  have he : (fun x => B (D.left x) (D.v x)) =
      fun x => -B (D.v (1 - x)) (D.v x) := by
    funext x
    rw [Places.left, map_neg, LinearMap.neg_apply]
  rw [he, Index.evaluate_eq, endpointSymbol_two D.bracket B hb i.val.hp.one_lt]
  rfl

/-- The geometric pairing need only realize alternating forms on the actual
endpoint arguments. Their algebraic phase weights are preserved in this equality. -/
theorem matrix_test (E : D.Exterior W) (L R : Module.Dual ℂ V) :
    ∃ f : W →ₗ[AlgNumbers] ℂ, ∀ i : lowPart J 2,
      f (matrixTwo J D.v E.pair i) = matrixTwo J D.v (wedge L R) i := by
  obtain ⟨f, hf⟩ := E.test (L.restrictScalars AlgNumbers) (R.restrictScalars AlgNumbers)
  refine ⟨f, fun i => ?_⟩
  rw [matrix_evaluate D E.pair E.alternating, matrix_evaluate D _ (wedge_alternating L R),
    Index.evaluate, Index.evaluate, map_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [map_smul, hf _ (i.val.argument_mem b), wedge_apply]
  rfl

namespace Table

variable (H : Table J)

include H in
/-- The second matrix uses the invariant or anti-invariant complementary class
according to the shift, with exactly the original analytic normalization. -/
theorem matrix_two (D : Places V P) (L R : Module.Dual ℂ V) (i : lowPart J 2) :
    matrixTwo J D.v (wedge L R) i =
      coefficient i.val * wedge L R (D.v (i.val.prime.val : ℂ)) (raw D i.val) := by
  rw [matrixTwo, ordinary_class D _ (low i).1 (H.conductor i), coefficient,
    neg_mul, smul_eq_mul]
  rfl

include H in
/-- A relation in the geometric exterior matrix vanishes under every determinant
test after the common nonzero factors are absorbed into its coefficients. -/
theorem determinants (E : D.Exterior W) (c : lowPart J 2 → AlgNumbers)
    (hc : (∑ i, c i • matrixTwo J D.v E.pair i) = 0) (L R : Module.Dual ℂ V) :
    (∑ i, ((c i : ℂ) * coefficient i.val) *
      wedge L R (D.v (i.val.prime.val : ℂ)) (raw D i.val)) = 0 := by
  obtain ⟨f, hf⟩ := matrix_test (J := J) E L R
  have ht := congrArg f hc
  rw [map_sum, map_zero] at ht
  refine (sum_congr rfl fun i _ => ?_).trans ht
  rw [map_smul, hf, H.matrix_two, mul_assoc]
  rfl

end Table

end Ordinary

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
