module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchExteriorGraph
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Compatibility of the arithmetic and numerical weight-two graph · v3.0.0 -/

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

namespace Mixed

variable (S : Mixed D x)

/-- Residual of the weight-two graph equation on a kernel vector. -/
def residual (w : relations D x) (l : V →ₗ[ℚ] K) (q : I → K) (d : Half S.old.m → K) : K :=
  central w l q - ∑ a, (S.coefficient (some a) w : K) * d a

/-- The whole system of equations on a marked reading, with a common
choice of the shears. No assumption is made on the kernel's periods. -/
theorem equation (w : relations D x) (L : S.E →ₗ[ℚ] K)
    (l : V →ₗ[ℚ] K) (q : I → K) (d : Half S.old.m → K) (y : K)
    (hq : ∀ i, L (S.cube i) = q i)
    (hs : ∀ i, L (S.symmetric i) = l (D.left (x i)) * l (D.v (x i)))
    (hy : L S.old.shear.val = y)
    (hd : ∀ a, L (S.old.root a).val = (S.root_period a).choose • y + d a) :
    S.residual w l (S.corrected q y) d = 0 := by
  have he := S.read_adjusted (L.comp (LinearMap.ker S.image).subtype) w y d hy hd
  change L (∑ i, w.val i • (S.cube i - (2 : ℚ)⁻¹ • S.symmetric i)) = _ at he
  rw [map_sum] at he
  simp only [_root_.map_smul,map_sub,hq,hs,Rat.smul_def,Rat.cast_inv,Rat.cast_ofNat] at he
  have hu : central w l q = (S.shift w : K) * y +
      ∑ a, (S.coefficient (some a) w : K) * d a := by
    rw [← he,central]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [residual,S.central_corrected,hu,add_sub_cancel_left,sub_self]

/-- The analytic entries after the logarithm branch correction. -/
def marked (D : Places V P) (x : I → ℂ) (i : I) : ℂ :=
  li (x i) 2 - (li (x i) 1 - D.log (D.left (x i))) * D.log (D.v (x i))

/-- Equation (6) for the actual second-order periods after the Betti
correction. The primitive rows carry the explicit Gauss and Euler factors. -/
theorem numerical (w : relations D x) :
    S.residual w (D.log.restrictScalars ℚ)
      (S.corrected (marked D x) (tau ^ 2)) (fun a ↦ oldValue (circularRow (rep a))) = 0 := by
  apply S.equation w S.period
  · exact fun i ↦ eq_sub_of_add_eq (S.cube_period i)
  · exact S.symmetric_period
  · exact S.marking.shear_period
  · exact fun a ↦ (S.root_period a).choose_spec

/-- The transformed residual is homogeneous of weight two. This calculation
does not require that the starting row satisfy any equation. -/
theorem right (w : relations D x) (t : K) (b : V →ₗ[ℚ] K)
    (c : I → K) (e : Half S.old.m → K) (h : S.residual w b c e = 0)
    (l : V →ₗ[ℚ] K) (q : I → K) (d : Half S.old.m → K) :
    S.residual w (b+t • l) (move D x t b c l q) (fun a ↦ e a + t^2*d a) =
      t^2 * S.residual w l q d := by
  rw [residual,sub_eq_zero] at h
  rw [residual,residual,central_move,h]
  simp only [mul_add,sum_add_distrib]
  rw [mul_sub,mul_sum]
  simp_rw [mul_left_comm (S.coefficient _ _ : K) (t^2)]
  ring

/-- The arithmetic correction uses the same rational shear times
the square of the multiplier minus one. Consequently multiplication
by a marked arithmetic row preserves the entire graph in both directions. -/
theorem arithmetic (L : S.E →ₗ[ℚ] K) (t : K) (ht : t ≠ 0)
    (b : V →ₗ[ℚ] K) (c : I → K) (e : Half S.old.m → K)
    (hc : ∀ i, L (S.cube i) = c i)
    (hs : ∀ i, L (S.symmetric i) = b (D.left (x i)) * b (D.v (x i)))
    (hy : L S.old.shear.val = t^2-1)
    (he : ∀ a, L (S.old.root a).val = (S.root_period a).choose • (t^2-1) + e a)
    (l : V →ₗ[ℚ] K) (q : I → K) (d : Half S.old.m → K) :
    (∀ w, S.residual w (b+t • l) (move D x t b (S.corrected c (t^2-1)) l q)
      (fun a ↦ e a + t^2*d a) = 0) ↔ ∀ w, S.residual w l q d = 0 := by
  refine forall_congr' fun w ↦ ?_
  rw [S.right _ _ _ _ _ (S.equation w L b c e _ hc hs hy he),
    mul_eq_zero,or_iff_right (pow_ne_zero 2 ht)]
end Mixed

end OddZeta.V3.Lerch.Alternating
end

#lint+ docBlameThm
