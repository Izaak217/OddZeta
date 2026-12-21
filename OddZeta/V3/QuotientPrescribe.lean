module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientTurn
public import OddZeta.V3.QuotientDual
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientPrescribe · v3.0.0

Tailored sampling. Any rational linear form on the circle data can
be prescribed as the first filtered row. Every later row is obtained by
applying the same form to the translated circle coordinates.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window

open Polynomial Finset

variable {F : Type*} [Field F]

open Obstruction

variable {s b h : ℕ} {W : F[X]} {ι : Type*} {S : Finset ι} {r d : ι → ℕ} {x : ι → F}

/-- A prescribed circle form has a representative in the top pairing. -/
theorem form_dual [CharZero F] (hs : 0 < s) (L : (Coord s → F) →ₗ[F] F) :
    ∃ A : F[X], ∀ P : F[X], top (circle F s) (A * P) = L (orbitVector 2 s (-1) P) := by
  apply dual_exists (circle_monic _) (by rw [circle_degree]; omega)
    (L.comp (orbitVector 2 s (-1)))
  intro P hp
  rw [LinearMap.comp_apply, (orbit_vector_zero (by decide : 0 < 2)
    (neg_ne_zero.mpr one_ne_zero) s P).mpr hp, map_zero]

/-- Noncollision with the circle makes the full filter a unit there. -/
theorem filter_coprime (hs : ∀ i ∈ S, (x i ^ h) ^ 2 ≠ (-1 : F) ^ (h * r i))
    (s : ℕ) (d : ι → ℕ) :
    IsCoprime (circle F s) ((gridWeights S r d x h).comp (X ^ h)) := by
  rw [gridWeights, grid, Polynomial.prod_comp]
  apply IsCoprime.prod_right
  intro i hi
  rw [pow_comp, sub_comp, C_comp, X_pow_comp, ← pow_mul]
  exact (orbit_coprime (hs i hi)).pow

/-- A representative may be reduced modulo the circle divisor without
altering the equality of the prescribed functionals. -/
theorem reduced_form {G A : F[X]} (hs : 0 < s) (hg : IsCoprime (circle F s) G) :
    ∃ U : F[X], U.natDegree < 2 * s ∧ circle F s ∣ G * U - A := by
  obtain ⟨T, V, hv⟩ := hg
  let P := V * A
  let U := P %ₘ circle F s
  have hne : circle F s ≠ 1 := by
    intro he
    have hd := circle_degree (F := F) s
    rw [he, natDegree_one] at hd
    omega
  refine ⟨U, ?_, ?_⟩
  · simpa [circle_degree] using natDegree_modByMonic_lt P (circle_monic s) hne
  have hp : circle F s ∣ P - U := by
    unfold U
    rw [modByMonic_eq_sub_mul_div, sub_sub_cancel]
    exact dvd_mul_right _ _
  have hmain : circle F s ∣ G * P - A := by
    refine ⟨-(T * A), ?_⟩
    unfold P
    calc
      _ = G * (V * A) - (T * circle F s + V * G) * A := by rw [hv, one_mul]
      _ = _ := by ring
  have hd := dvd_sub hmain (dvd_mul_of_dvd_right hp G)
  rwa [mul_sub, sub_sub_sub_cancel_left] at hd

/-- Every negative power can be taken via a fixed inverse polynomial. -/
theorem inverse_power {J T : F[X]} (ht : J ∣ X * T - 1) (P : F[X]) (k : ℕ) :
    J ∣ X ^ k * (T ^ k * P) - P := by
  have hd := ht.trans (sub_dvd_pow_sub_pow (X * T) 1 k)
  rw [mul_pow, one_pow] at hd
  rw [← mul_assoc, ← sub_one_mul]
  exact dvd_mul_of_dvd_left hd _

/-- For any allowed filter, origin and step, a prescribed first linear
form is realized by an actual circle multiplier. This controls every
translated row simultaneously and works over the original field. -/
theorem prescribe [CharZero F] (hs : 0 < s) (b h : ℕ)
    (hw : IsCoprime (circle F s) (W.comp (X ^ h)))
    (L : (Coord s → F) →ₗ[F] F) :
    ∃ U : F[X], U.natDegree < 2 * s ∧
      ∀ (P : F[X]) (j : ℕ), window W (residual (circle F s) (U * P)) (b + j*h) h =
        L (move s (j*h) (orbitVector 2 s (-1) P)) := by
  obtain ⟨T, ht⟩ := exists_inverse_X (circle_zero (F := F) s)
  obtain ⟨A, ha⟩ := form_dual hs L
  have ht' : IsCoprime (circle F s) T := by
    obtain ⟨R, hr⟩ := ht
    refine ⟨-R, X, ?_⟩
    rw [neg_mul, mul_comm R, ← hr]
    ring
  let N := b + W.natDegree * h + 1
  let G := T ^ N * W.comp (X ^ h)
  have hg : IsCoprime (circle F s) G := ht'.pow_right.mul_right hw
  obtain ⟨U, hu, hd⟩ := reduced_form (A := A) hs hg
  have hj : 0 < (circle F s).natDegree := by rw [circle_degree]; omega
  refine ⟨U, hu, fun P j => ?_⟩
  rw [window_residual (circle_monic _) (circle_zero _) hj,
    residual_top (circle_monic _) (circle_zero _) hj ht,
    show b + j*h + W.natDegree * h + 1 = N + j*h by unfold N; omega, pow_add,
    show T ^ N * T ^ (j*h) * (W.comp (X ^ h) * (U * P)) =
      G * U * (T ^ (j*h) * P) by unfold G; ring,
    (top_duality (circle_monic _) hj).mpr hd, ha, move_class (inverse_power ht P (j*h))]

/-- Turning a prescribed circle form into the original numerator leaves
the interior multiplier identically one and respects the proper degree. -/
theorem numerator_bound {H U : F[X]} (hH : H ≠ 0)
    (hd : 0 < H.natDegree) (hu : U.natDegree < 2 * s) :
    (H * U + circle F s).natDegree < (circle F s * H).natDegree := by
  apply natDegree_add_le _ _ |>.trans_lt
  rw [natDegree_mul (circle_monic s).ne_zero hH, circle_degree]
  have hmul : (H * U).natDegree ≤ H.natDegree + U.natDegree := natDegree_mul_le
  omega

/-- Realization of the entire prescribed filtered window on the long-division
quotients, with the known prefix removed but the harmonic term retained. -/
theorem prescribed_samples [CharZero F] (hs : 0 < s)
    (hr : ∀ i ∈ S, 0 < r i) (hx : ∀ i ∈ S, x i ≠ 0)
    (hd : 0 < ∑ i ∈ S, r i * d i)
    (hc : ∀ i ∈ S, (x i ^ h) ^ 2 ≠ (-1 : F) ^ (h * r i)) (b : ℕ) (K : F[X])
    (L : (Coord s → F) →ₗ[F] F) :
    let J := circle F s
    let H := grid S r d x
    let W := gridWeights S r d x h
    ∃ U : F[X], U.natDegree < 2 * s ∧ (H * U + J).natDegree < (J * H).natDegree ∧
      ∀ j M, b + j*h + W.natDegree * h ≤ M →
        window W (corrected (J * H) K (H * U + J) s M) (b + j*h) h =
          W.eval 1 * (K.eval 1 * harmonic F s M) +
            L (move s (j*h) (orbitVector 2 s (-1) (input F s M))) := by
  intro J H W
  have hh : 0 < H.natDegree := by unfold H; rwa [grid_degree hr]
  obtain ⟨U, hu, hp⟩ := prescribe hs b h (filter_coprime hc s d) L
  refine ⟨U, hu, numerator_bound (grid_monic hr d x).ne_zero hh hu, ?_⟩
  intro j M hm
  have he : H * U + J = H * U + J * 1 := by rw [mul_one]
  rw [filtered (circle_monic s) (grid_monic hr d x) (circle_zero s)
    (grid_nonzero hr hx d) hh he (grid_divides S r d x h) K s M (b + j*h) hm, hp]

end OddZeta.V3.Quotient.Window

#lint+ docBlameThm
