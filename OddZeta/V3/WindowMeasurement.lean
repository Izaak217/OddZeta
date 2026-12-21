module

import Batteries.Tactic.Lint
public import OddZeta.V3.WindowTransport
public import OddZeta.V3.WindowPacket
import Mathlib.Tactic.Ring

/-! # Minimal windows of genuine quotient coefficients · v3.0.0

The same row is used at every finite numerator and in the analytic
limit. In particular the row used in the rank argument has coefficients
in the original field.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.EulerWindow

open Polynomial Finset Filter Topology

variable {K ι : Type} [Field K] (φ : K →+* ℂ)
  {S : Finset ι} {r d : ι → ℕ} {x : ι → K} {s : ℕ}

/-- The actual grid, considered as a complex grid. -/
theorem map_grid (S : Finset ι) (r d : ι → ℕ) (x : ι → K) :
    (grid S r d x).map φ = grid S r d (φ ∘ x) := by
  simp [grid, Polynomial.map_prod]

/-- Polynomial transport of the circular denominator. -/
theorem map_circle (s : ℕ) : (circle K s).map φ = circle ℂ s := by
  simp [circle]

/-- Scalar extension respects the complete truncated numerator. -/
theorem map_input (s n : ℕ) : (input K s n).map φ = input ℂ s n := by
  simp [input, Polynomial.map_sum]

/-- The entire prefix lies in the coefficient field. -/
theorem map_prefix {D : K[X]} (h : D.coeff 0 ≠ 0) (A B : K[X]) (s n : ℕ) :
    φ (knownPrefix D A B s n) =
      knownPrefix (D.map φ) (A.map φ) (B.map φ) s n := by
  have h1 : ((X - C 1 : K[X]).coeff 0) ≠ 0 := by simp
  rw [knownPrefix, map_add, origin_map φ h1, origin_map φ h]
  simp only [knownPrefix, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one, map_one,
    Polynomial.map_mul, map_input]

/-- Actual interior columns with every residue and every moment represented. -/
abbrev Interior (S : Finset ι) (r d : ι → ℕ) := Σ i : S, Fin (r i) × Fin (d i)

/-- Count of independent interior slots before adjoining the circular block. -/
theorem interior_card (S : Finset ι) (r d : ι → ℕ) :
    Fintype.card (Interior S r d) = ∑ i ∈ S, r i * d i := by
  simp only [Interior, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  exact Finset.sum_attach S (fun i => r i * d i)

variable [CharZero K] [Algebra K ℂ]

local notation "φ₀" => algebraMap K ℂ

/-- Finite circular row over the given coefficient field, applied to any
complex numerator. -/
theorem finite_circle (s n : ℕ) (U : K[X]) :
    ∃ L : Slots s → K, ∀ P : ℂ[X],
      residual (circle ℂ s) (U.map φ₀ * P) n = pair L (orbitVector 2 s (-1) P) := by
  have h := transport φ₀ (circle_monic s) (circle_zero s)
    (orbitVector 2 s (-1 : K)) (orbitVector 2 s (-1 : ℂ))
    (orbit_vector_zero (by decide : 0 < 2) (by simp : (-1 : K) ≠ 0) s)
    (fun m i => by
      have he := moment_embed φ₀ 2 i.1.val i.2.val (-1) m
      rw [map_neg, map_one] at he
      exact he) U n
  rw [map_circle] at h
  exact h

/-- Finite interior row over the same coefficient field. -/
theorem finite_grid (hr : ∀ i ∈ S, 0 < r i) (hx : ∀ i ∈ S, x i ≠ 0)
    (hsep : Separated S r x 1) (d : ι → ℕ) (n : ℕ) (T : K[X]) :
    ∃ R : Interior S r d → K, ∀ P : ℂ[X],
      residual (grid S r d (φ₀ ∘ x)) (T.map φ₀ * P) n =
        pair R (gridVector S r d (φ₀ ∘ x) P) := by
  have h := transport φ₀ (grid_monic hr d x) (grid_nonzero hr hx d)
    (gridVector S r d x) (gridVector S r d (φ₀ ∘ x))
    (grid_vector_zero hr hx hsep d)
    (fun m i => moment_embed φ₀ (r i.1) i.2.1.val i.2.2.val (x i.1) m) T n
  rw [map_grid] at h
  exact h


omit [CharZero K] in
/-- Limit of a row measured in the original coefficient field. -/
theorem pair_limit {I : Type} [Fintype I] (a : I → K) {v : ℕ → I → ℂ} {u : I → ℂ}
    (h : Tendsto v atTop (𝓝 u)) :
    Tendsto (fun n => pair a (v n)) atTop (𝓝 (pair a u)) := by
  unfold pair
  exact tendsto_finsetSum _ fun i _ =>
    (tendsto_pi_nhds.mp h i).const_mul _

/-- The polynomial decomposition, viewed at complex points. -/
theorem prefix_measure (hr : ∀ i ∈ S, 0 < r i) (hx : ∀ i ∈ S, x i ≠ 0)
    (hsep : Separated S r x 1) (hd : ∀ i ∈ S, d i ≤ s)
    (hdisk : ∀ i ∈ S, ‖φ₀ (x i)‖ < 1) (hs : 1 < s)
    {B U T : K[X]} (he : B = grid S r d x * U + circle K s * T)
    (A : K[X]) (n : ℕ) :
    let c := φ₀ ∘ x
    let D := circle ℂ s * grid S r d c
    ∃ L : Slots s → K, ∃ R : Interior S r d → K,
      (∀ P, residual (circle ℂ s) (U.map φ₀ * P) n = pair L (orbitVector 2 s (-1) P)) ∧
      (∀ P, residual (grid S r d c) (T.map φ₀ * P) n = pair R (gridVector S r d c P)) ∧
      Tendsto (fun M => (samplePolynomial D (A.map φ₀) (B.map φ₀) s M).coeff n) atTop
        (𝓝 (φ₀ (knownPrefix (circle K s * grid S r d x) A B s n) +
          (φ₀ (A.eval 1) * riemannZeta s +
            (pair L (circleLimit s) + pair R (gridLimit S r d c s))))) := by
  intro c D
  have hc (i) (hi : i ∈ S) : c i ≠ 0 :=
    (map_ne_zero_iff φ₀ (algebraMap K ℂ).injective).mpr (hx i hi)
  have he' : B.map φ₀ = grid S r d c * U.map φ₀ + circle ℂ s * T.map φ₀ := by
    rw [he, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
      map_grid, map_circle]
  have hD : (circle K s * grid S r d x).coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, eval_mul, ← coeff_zero_eq_eval_zero,
      ← coeff_zero_eq_eval_zero]
    exact mul_ne_zero (circle_zero _) (grid_nonzero hr hx _)
  obtain ⟨L, hL⟩ := finite_circle s n U
  obtain ⟨R, hR⟩ := finite_grid hr hx hsep d n T
  refine ⟨L,R,hL,hR,?_⟩
  rw [map_prefix φ₀ hD, Polynomial.map_mul, map_circle, map_grid,
    ← eval_map_apply, map_one]
  have ht := (pair_limit L (circleVector_tendsto s)).add
    (pair_limit R (gridVector_tendsto (c:=c) hd hdisk r))
  apply (((harmonic_tendsto hs).const_mul ((A.map φ₀).eval 1) |>.add ht).const_add
    (knownPrefix D (A.map φ₀) (B.map φ₀) s n)).congr'
  filter_upwards [eventually_ge_atTop n] with M hm
  have hE := channels (circle_monic s) (grid_monic hr d c) (circle_zero s)
    (grid_nonzero hr hc d) he' (A.map φ₀) s M n hm
  rw [hL] at hE
  dsimp only [D, c] at hE ⊢
  rw [hR] at hE
  rw [← hE, corrected]
  ring


end OddZeta.V3.Quotient.EulerWindow

#lint+ docBlameThm
