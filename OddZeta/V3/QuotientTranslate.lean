module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientSweep
public import OddZeta.V3.QuotientPrescribe
public import OddZeta.V3.QuotientResolve
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientTranslate · v3.0.0

Implement the single large origin offset using a single rational multiplier,
reduced modulo the circle. The harmonic term and interior readout are unchanged.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window.Arch

open Polynomial Finset

open Obstruction

variable {s : ℕ}

/-- Any shift can be carried by the multiplier alone. In the power pairing
the observation index already contributes one unit of shift. -/
theorem shift_form (hs : 0 < s) (L : ℕ) (f : (Coord s → ℚ) →ₗ[ℚ] ℚ) :
    ∃ U : ℚ[X], U.natDegree < 2*s ∧
      ∀ (P : ℚ[X]) (n : ℕ), residual (circle ℚ s) (U * P) n =
        f (move s (L+1+n) (orbitVector 2 s (-1) P)) := by
  obtain ⟨T, ht⟩ := exists_inverse_X (circle_zero (F := ℚ) s)
  obtain ⟨A, ha⟩ := form_dual hs f
  obtain ⟨U, hu, hd⟩ := reduced_form (G := 1) (A := A * T^L) hs isCoprime_one_right
  rw [one_mul] at hd
  have hj : 0 < (circle ℚ s).natDegree := by rw [circle_degree]; omega
  refine ⟨U, hu, fun P n => ?_⟩
  rw [residual_top (circle_monic _) (circle_zero _) hj ht, mul_left_comm,
    (top_duality (circle_monic _) hj).mpr hd,
    show A*T^L * (T^(n+1) * P) = A * (T^(L+1+n)*P) by
      rw [show L+1+n = L+(n+1) by omega, pow_add]; ring,
    ha, move_class (inverse_power ht P (L+1+n))]

variable {ι : Type*} {S : Finset ι} {r d : ι → ℕ} {x : ι → ℚ}

/-- Realize the translated leading direction on the original quotient
at every progression at once. No choice depends on b, h, j or M. -/
theorem sweep_samples (hs : 0 < s) (hr : ∀ i ∈ S, 0 < r i) (hx : ∀ i ∈ S, x i ≠ 0)
    (hd : 0 < ∑ i ∈ S, r i * d i) (q : ℚ) (L : ℕ) (K : ℚ[X]) :
    let H := grid S r d x
    let J := circle ℚ s
    let W := gridWeights S r d x
    let n := (∑ i ∈ S, r i * d i)+1
    ∃ U : ℚ[X], (H*U+J).natDegree < (J*H).natDegree ∧
      ∀ b h j M, b+j*h + (W h).natDegree*h ≤ M →
        window (W h) (corrected (J*H) K (H*U+J) s M) (b+j*h) h =
          (W h).eval 1 * (K.eval 1 * harmonic ℚ s M) +
          sweep hs q (fun k => (W k).reverse) n (L+1+b) h j (slots s M) := by
  intro H J W n
  obtain ⟨U, hu, hp⟩ := shift_form hs L (direction hs q)
  have hh : 0 < H.natDegree := by unfold H; rwa [grid_degree hr]
  refine ⟨U, numerator_bound (grid_monic hr d x).ne_zero hh hu, ?_⟩
  intro b h j M hm
  have he : H * U + J = H * U + J * 1 := by rw [mul_one]
  rw [filtered (circle_monic s) (grid_monic hr d x) (circle_zero s)
    (grid_nonzero hr hx d) hh he (grid_divides S r d x h) K s M (b+j*h) hm,
    window_forward, sweep, LinearMap.sum_apply, add_right_inj,
    show (W h).natDegree+1 = n by unfold W n; rw [grid_order hr]]
  apply sum_congr rfl
  intro i _
  rw [hp, LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply,
    show L+1+(b+j*h+i*h) = L+1+b+(j+i)*h by ring]
  rfl


end OddZeta.V3.Quotient.Window.Arch

#lint+ docBlameThm
