module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchCanonicalOrdinary
public import OddZeta.V3.LerchCanonicalFinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Arithmetic rank of both ordinary matrices without period comparisons · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Canonical

open Finset
open scoped Classical

open Primitive Abelian Alternating


open Ordinary

variable {J : Finset Index}

/-- No upper-bound comparison enters the lower rank. Each elementary determinant
is an actual functional on the canonical tensor product. -/
theorem ordinary_tensor {V P : Type} [AddCommGroup V] [Module ℂ V] {D : Places V P}
    (U : Universal D.v) (Q : Ordinary.Quadratic D) (H : Ordinary.Table J) :
    LinearIndependent AlgNumbers (matrixTwo J D.v (pair U)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let d := fun j : lowPart J 2 ↦ (c j : ℂ) * Ordinary.coefficient j.val
  have ht : Ordinary.Relation D d := by
    intro L R
    obtain ⟨f, hf⟩ := test U (L.restrictScalars AlgNumbers) (R.restrictScalars AlgNumbers)
    have h := congrArg f hc
    rw [map_sum, map_zero] at h
    refine (sum_congr rfl fun j _ ↦ ?_).trans h
    have he : f (matrixTwo J D.v (pair U) j) = matrixTwo J D.v (Ordinary.wedge L R) j := by
      rw [matrix_evaluate D (pair U) (fun x ↦ by rw [pair_apply,sub_self]),
        matrix_evaluate D _ (wedge_alternating L R),Index.evaluate,Index.evaluate,map_sum]
      refine sum_congr rfl fun b _ ↦ ?_
      rw [map_smul,hf _ (j.val.argument_mem b),wedge_apply]
      rfl
    rw [map_smul, he, H.matrix_two]
    dsimp [d]
    rw [mul_assoc]
    rfl
  have hz := H.relation_zero Q ht i
  exact Subtype.ext ((mul_eq_zero.mp hz).resolve_right (Ordinary.coefficient_ne i.val))

/-- The two ordinary matrices have independent columns on every retained table
as an unconditional statement about brackets and finite valuations. -/
theorem ordinary_arithmetic (H : Ordinary.Table J) :
    LinearIndependent AlgNumbers (first J) ∧ LinearIndependent AlgNumbers (second J) :=
  ⟨H.rank_one quadratic,ordinary_tensor bracketTensor_universal quadratic H⟩

/-- The finite algebraic tests are likewise always of full column rank. -/
theorem ordinary_finite (H : Ordinary.Table J) :
    LinearIndependent AlgNumbers (valuations J).matrix ∧
      LinearIndependent AlgNumbers (exteriorReadings J).matrix :=
  ⟨(valuations J).independent.mp (ordinary_arithmetic H).1,
    (exteriorReadings J).independent.mp (ordinary_arithmetic H).2⟩


end OddZeta.V3.Lerch.Canonical
end

#lint+ docBlameThm
