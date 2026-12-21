module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientRow
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientDual · v3.0.0

Perfectness of the top-coefficient pairing. In particular, the first
beta selector has a polynomial representative independent of b and h.
Its two node values will determine the profile in the finiteness test.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Obstruction

open Polynomial Finset

variable {F : Type*} [Field F]

variable {D : F[X]} {s m : ℕ}

/-- Evaluate the top pairing against all monomials below the modulus degree. -/
def pairingMap (D : F[X]) :
    degreeLT F D.natDegree →ₗ[F] (Fin D.natDegree → F) :=
  LinearMap.pi fun i => (topLinear D).comp
    ((LinearMap.mulLeft F (X ^ i.val)).comp (degreeLT F D.natDegree).subtype)

/-- Every list of dual values has a unique reduced polynomial representative. -/
theorem pairing_bijective (hD : D.Monic) (hd : 0 < D.natDegree) :
    Function.Bijective (pairingMap D) := by
  have hinj : Function.Injective (pairingMap D) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro P hp
    apply Subtype.ext
    change P.val = 0
    by_contra hn
    have hsmall := (natDegree_lt_iff_degree_lt hn).mpr (mem_degreeLT.mp P.property)
    obtain ⟨k, hk, he⟩ := top_separates hD hd
      (show ¬D ∣ P.val from fun hdiv => hsmall.not_ge (natDegree_le_of_dvd hdiv hn))
    exact he (congrFun hp ⟨k, hk⟩)
  refine ⟨hinj, fun y => ?_⟩
  let e := (degreeLTEquiv F D.natDegree).symm
  have hsur : Function.Surjective ((pairingMap D).comp e.toLinearMap) :=
    LinearMap.surjective_of_injective (hinj.comp e.injective)
  obtain ⟨x, hx⟩ := hsur y
  exact ⟨e x, hx⟩

/-- Any linear functional annihilating the modulus ideal is represented
by multiplication followed by the top coefficient. -/
theorem dual_exists (hD : D.Monic) (hd : 0 < D.natDegree) (L : F[X] →ₗ[F] F)
    (hL : ∀ P : F[X], D ∣ P → L P = 0) :
    ∃ A : F[X], ∀ P : F[X], top D (A * P) = L P := by
  obtain ⟨A, ha⟩ := (pairing_bijective hD hd).2 (fun i => L (X ^ i.val))
  refine ⟨A.val, fun P => ?_⟩
  have hne : D ≠ 1 := by intro he; rw [he, natDegree_one] at hd; omega
  let R := P %ₘ D
  have hdR : R.natDegree < D.natDegree := natDegree_modByMonic_lt P hD hne
  have hp : L P = L R := by
    rw [← sub_eq_zero, ← map_sub]
    apply hL
    unfold R
    rw [modByMonic_eq_sub_mul_div, sub_sub_cancel]
    exact dvd_mul_right _ _
  have ht : top D (A.val * P) = top D (A.val * R) := by
    rw [top, top]
    exact congrArg (fun Q : F[X] => Q.coeff (D.natDegree - 1)) (reduce_right hD A.val P)
  rw [hp, ht]
  change topLinear D _ = _
  rw [R.as_sum_range_C_mul_X_pow' hdR, mul_sum, map_sum, map_sum]
  apply sum_congr rfl
  intro i hi
  rw [mul_left_comm A.val, C_mul', C_mul', map_smul, map_smul, mul_comm A.val]
  exact congrArg (R.coeff i • ·) (congrFun ha ⟨i, mem_range.mp hi⟩)

/-- Multiplication by the previous circle power transports the order-one
top coefficient to the top of the entire circle modulus. -/
theorem top_layer (m : ℕ) (P : F[X]) :
    top (circle F (m + 1)) (circle F m * P) = top (circle F 1) P := by
  let R := P %ₘ circle F 1
  have hsmall : R.natDegree < 2 := by
    have hne : circle F 1 ≠ 1 := by
      intro h
      have hd := circle_degree (F := F) 1
      rw [h, natDegree_one] at hd
      omega
    simpa [circle_degree] using natDegree_modByMonic_lt P (circle_monic 1) hne
  have hdiv : circle F (m+1) ∣ circle F m * P - circle F m * R := by
    rw [← mul_sub, show circle F (m+1) = circle F m * circle F 1 by
      rw [circle, pow_succ, circle, circle, pow_one]]
    apply mul_dvd_mul_left
    unfold R
    rw [modByMonic_eq_sub_mul_div, sub_sub_cancel]
    exact dvd_mul_right _ _
  have hm := (natDegree_mul_le (p := circle F m) (q := R))
  rw [circle_degree] at hm
  rw [top, top, modByMonic_eq_of_dvd_sub (circle_monic _) hdiv,
    (modByMonic_eq_self_iff (circle_monic _)).mpr (degree_lt_degree (by
      rw [circle_degree]; omega)), circle_degree, circle_degree,
    show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * 1 - 1 = 1 by omega]
  change _ = R.coeff _
  by_cases hr : R.natDegree = 1
  · rw [← circle_degree (F := F) m, ← hr, coeff_mul_degree_add_degree, coeff_natDegree,
      (circle_monic m).leadingCoeff, one_mul]
  rw [coeff_eq_zero_of_natDegree_lt (by omega : (circle F m * R).natDegree < 2 * m + 1),
    coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < 1)]

/-- Order zero on the odd exponents is the top coefficient modulo X²+1. -/
theorem eta_zero (P : F[X]) : moment 2 1 0 (-1) P = top (circle F 1) P := by
  let R := P %ₘ circle F 1
  have hne : circle F 1 ≠ 1 := by
    intro h
    have hd := circle_degree (F := F) 1
    rw [h, natDegree_one] at hd
    omega
  have hR : R.natDegree < 2 := by
    simpa [circle_degree] using natDegree_modByMonic_lt P (circle_monic 1) hne
  have hdiv : circle F 1 ∣ P - R := by
    unfold R
    rw [modByMonic_eq_sub_mul_div, sub_sub_cancel]
    exact dvd_mul_right _ _
  rw [moment_congr (by decide : 0 < 2) (by decide : 0 < 1) hdiv, moment,
    LinearMap.comp_apply, pow_zero, one_apply_eq_self, select_low (by decide : 1 < 2) _ hR,
    top, circle_degree]

end OddZeta.V3.Quotient.Obstruction

#lint+ docBlameThm
