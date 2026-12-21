module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchExteriorBaer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The simultaneous quadratic equations and the common rational shear · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Alternating

open Finset
open scoped Classical

open Primitive Symbols
open scoped TensorProduct

open Character.Distribution

variable {V P I K : Type} [AddCommGroup V] [Module ℂ V] [Fintype I]
    {D : Places V P} {x : I → ℂ} [Field K] [CharZero K]

/-- A rational relation is symmetric after evaluating by any two
logarithmic rows in any characteristic-zero field. -/
theorem cross_zero (w : relations D x) (l b : V →ₗ[ℚ] K) :
    ∑ i, (w.val i : K) * (l (D.left (x i)) * b (D.v (x i)) -
      l (D.v (x i)) * b (D.left (x i))) = 0 := by
  let T := (LinearMap.mul' ℚ K).comp (TensorProduct.map l b)
  have ht := congrArg T (relation_eq w)
  rw [map_zero,map_sum] at ht
  simpa only [_root_.map_smul,T,LinearMap.comp_apply,wedge,map_sub,
    TensorProduct.map_tmul,LinearMap.mul'_apply,Rat.smul_def] using ht

/-- Upper corner of the Baer difference for a row over the current field. -/
def central (w : relations D x) (l : V →ₗ[ℚ] K) (q : I → K) : K :=
  ∑ i, (w.val i : K) * (q i - l (D.left (x i)) * l (D.v (x i)) / 2)

/-- The second upper corner after right multiplication of the triangular blocks. -/
def move (D : Places V P) (x : I → ℂ) (t : K) (b : V →ₗ[ℚ] K)
    (c : I → K) (l : V →ₗ[ℚ] K) (q : I → K) (i : I) : K :=
  c i + t * b (D.v (x i)) * l (D.left (x i)) + t^2 * q i

/-- The cross term cancels simultaneously on the entire kernel. -/
theorem central_move (w : relations D x) (t : K) (b : V →ₗ[ℚ] K)
    (c : I → K) (l : V →ₗ[ℚ] K) (q : I → K) :
    central w (b + t • l) (move D x t b c l q) =
      central w b c + t^2 * central w l q := by
  have he := cross_zero w l b
  rw [← add_zero (central w b c + t^2 * central w l q),← mul_zero (t/2),← he]
  simp only [central,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [move,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  ring

namespace Mixed

variable (S : Mixed D x)

/-- One and the same rational row correction can be chosen on all
arguments by extending the shift from the rational kernel. -/
theorem shear_exists :
    ∃ r : I → ℚ, ∀ w : relations D x, ∑ i, w.val i * r i = S.shift w := by
  obtain ⟨L,hL⟩ := S.shift.exists_extend
  refine ⟨fun i ↦ L (Pi.single i 1),fun w ↦ ?_⟩
  have he : (∑ i, w.val i • (Pi.single i 1 : I → ℚ)) = w.val := by
    funext j
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply]
  rw [← hL,LinearMap.comp_apply,Submodule.subtype_apply]
  have h := congrArg L he
  simpa only [map_sum,_root_.map_smul,smul_eq_mul] using h

/-- The common correction in both markings. -/
def shear (i : I) : ℚ := S.shear_exists.choose i

/-- The shear is extended to the individual columns before Fourier synthesis. -/
def corrected (q : I → K) (y : K) (i : I) : K := q i - (S.shear i : K) * y

/-- Subtracting the shear on the whole vector of columns corrects the
kernel equation by exactly the projected rational offset. -/
theorem central_corrected (w : relations D x) (l : V →ₗ[ℚ] K) (q : I → K) (y : K) :
    central w l (S.corrected q y) = central w l q - (S.shift w : K) * y := by
  have he : (∑ i, w.val i * S.shear i) = S.shift w := S.shear_exists.choose_spec w
  rw [← he,Rat.cast_sum,Finset.sum_mul,central,central,← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [corrected,Rat.cast_mul]
  ring
end Mixed

end OddZeta.V3.Lerch.Alternating
end

#lint+ docBlameThm
