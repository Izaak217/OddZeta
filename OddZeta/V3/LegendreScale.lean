module

import Batteries.Tactic.Lint
public import OddZeta.V3.PeriodBounds
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreScale · v3.0.0

Transport algebraic independence through a family of nonzero
coefficient-field scalars using explicit inverse substitutions.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre

variable {p q l : ℕ}


open MvPolynomial

variable {A K L : Type} [Field K] [Field L] [Algebra K L]

/-- Coordinatewise multiplication is injective on the polynomial ring
when each coefficient is nonzero. -/
theorem diagonal_injective (c : A → K) (hc : ∀ i, c i ≠ 0) :
    Function.Injective (aeval (fun i => C (c i) * (X i : MvPolynomial A K)) :
      MvPolynomial A K →ₐ[K] MvPolynomial A K) := by
  let T (d : A → K) := (aeval (fun i => C (d i) * (X i : MvPolynomial A K)) :
    MvPolynomial A K →ₐ[K] MvPolynomial A K)
  have he : (T (fun i => (c i)⁻¹)).comp (T c) = AlgHom.id K _ := by
    ext i : 1
    unfold T
    rw [AlgHom.comp_apply,aeval_X,map_mul,aeval_C,aeval_X,AlgHom.id_apply,
      algebraMap_eq,← mul_assoc,← map_mul,mul_inv_cancel₀ (hc i),map_one,one_mul]
  exact Function.LeftInverse.injective (f := T c) (g := T (fun i => (c i)⁻¹))
    (fun p => DFunLike.congr_fun he p)

/-- Nonzero scaling of the coordinates preserves algebraic independence. -/
theorem scaled {x y : A → L} (hx : AlgebraicIndependent K x)
    (hc : ∀ i, ∃ c : K, c ≠ 0 ∧ y i = algebraMap K L c * x i) :
    AlgebraicIndependent K y := by
  choose d hd he using hc
  let T := (aeval (fun i => C (d i) * (X i : MvPolynomial A K)) :
    MvPolynomial A K →ₐ[K] MvPolynomial A K)
  have h : aeval y = (aeval x).comp T := by
    ext i
    simp [T,he]
  rw [algebraicIndependent_iff_injective_aeval,h]
  exact (algebraicIndependent_iff_injective_aeval.mp hx).comp (diagonal_injective d hd)

/-- The criterion in the convenient direction when the supplied
comparison entries are the scaled values. -/
theorem unscale [CharZero L] {B : IntermediateField ℚ L} {x y : A → L}
    (hx : AlgebraicIndependent B x) (hc : ∀ i, ∃ c : L, c ∈ B ∧ c ≠ 0 ∧ x i = c * y i) :
    AlgebraicIndependent B y := by
  apply scaled hx
  intro i
  obtain ⟨c,hc,hn,he⟩ := hc i
  let b : B := ⟨c,hc⟩
  have hb : b ≠ 0 := fun h => hn (congrArg Subtype.val h)
  refine ⟨b⁻¹,inv_ne_zero hb,?_⟩
  rw [he,map_inv₀]
  exact (inv_mul_cancel_left₀ hn _).symm


end OddZeta.V3.Legendre

#lint+ docBlameThm
