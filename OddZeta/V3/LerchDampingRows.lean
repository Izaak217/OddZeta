module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDampingReduced
public import OddZeta.V3.LerchDampingFrequencyDen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Active Fourier rows in a finite relation of shifted brackets · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Damping

open Finset
open scoped Classical

open ZMod

variable {N M Q : ℕ} [NeZero N] [NeZero Q]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {I : Type*} [Fintype I]

/-- The algebraic row on the full group, supported on the fiber ηᴺ = λ. -/
def phaseWeight (N h : ℕ) (μ : ℂ) (b : ZMod Q) : ℂ :=
  if label N b = μ then (stdAddChar b ^ h)⁻¹ else 0

/-- The first class L at shift h/N, expressed on a full phase group of order Q. -/
def phaseRow (Q N h : ℕ) [NeZero Q] (μ t : ℂ) (v : ℂ → V) : V :=
  ∑ b : ZMod Q, phaseWeight N h μ b • v (1 - t * stdAddChar b)

/-- All coefficients of a finite combination of rows. -/
def weights (N : ℕ) (c : I → ℂ) (h : I → ℕ) (μ : I → ℂ) (b : ZMod Q) : ℂ :=
  ∑ i, c i * phaseWeight N (h i) (μ i) b

omit [NeZero N] in
/-- The row combination is a relation of individual complementary classes. -/
theorem sum_weights (Q N : ℕ) [NeZero Q] (c : I → ℂ) (h : I → ℕ) (μ : I → ℂ)
    (t : ℂ) (v : ℂ → V) :
    (∑ b : ZMod Q, weights N c h μ b • v (1 - t * stdAddChar b)) =
      ∑ i, c i • phaseRow Q N (h i) (μ i) t v := by
  simp only [weights, phaseRow, sum_smul, mul_smul, Finset.smul_sum]
  rw [sum_comm]

/-- On each orbit the phase weight transforms by the character of the shift. -/
theorem phaseWeight_orbit (hQ : Q = N * M) (h : ℕ) (μ : ℂ) (b : ZMod Q) (j : ZMod N) :
    phaseWeight N h μ (orbitPoint M b j) =
      (stdAddChar j ^ h)⁻¹ * phaseWeight N h μ b := by
  have hl : label N (orbitPoint M b j) = label N b := (same_label hQ b _).mpr ⟨j, rfl⟩
  rw [phaseWeight, phaseWeight, hl, orbit_phase hQ, mul_pow]
  split_ifs
  · rw [mul_inv_rev]
  · rw [mul_zero]

/-- Exact projection of an individual phase row, including the last shift h = N. -/
theorem component_row (hQ : Q = N * M) (h : ℕ) (μ : ℂ) (s : ZMod N) (b : ZMod Q) :
    component M (phaseWeight N h μ) s b =
      (if s = (h : ZMod N) then (N : ℂ) else 0) * phaseWeight N h μ b := by
  have he := phase_filter N h s.val
  rw [natCast_zmod_val] at he
  rw [component, ← he, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [phaseWeight_orbit hQ, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  simp only [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, natCast_zmod_val]
  rw [mul_comm s j]
  ring

/-- Projection of a finite combination commutes with the scalar coefficients. -/
theorem component_weights (hQ : Q = N * M) (c : I → ℂ) (h : I → ℕ) (μ : I → ℂ)
    (s : ZMod N) (b : ZMod Q) :
    component M (weights N c h μ) s b =
      ∑ i, c i * ((if s = (h i : ZMod N) then (N : ℂ) else 0) * phaseWeight N (h i) (μ i) b) := by
  simp_rw [← component_row hQ]
  simp only [component, weights, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

/-- A nonzero scalar in the row relation is detected at its shift frequency
and any one lift of its phase. This is the exact support statement. -/
theorem active_row (hQ : Q = N * M) (c : I → ℂ) (h : I → ℕ) (μ : I → ℂ)
    (hh : ∀ i, 0 < h i) (hhN : ∀ i, h i ≤ N)
    (hinj : Function.Injective (fun i => (h i, μ i)))
    (i : I) (hi : c i ≠ 0) (b : ZMod Q) (hb : label N b = μ i) :
    component M (weights N c h μ) (h i : ZMod N) b ≠ 0 := by
  rw [component_weights hQ, sum_eq_single i]
  · rw [ite_eq_left rfl, phaseWeight, ite_eq_left hb]
    exact mul_ne_zero hi (mul_ne_zero (NeZero.ne _)
      (inv_ne_zero (pow_ne_zero _ (phase_nonzero b))))
  · intro j _ hj
    by_cases hu : (h i : ZMod N) = h j
    · have hn : label N b ≠ μ j := by
        intro he
        exact hj (hinj (Prod.ext (shift_character_injective (hh j) (hh i) (hhN j) (hhN i)
          (congrArg stdAddChar hu.symm)) (he.symm.trans hb)))
      rw [phaseWeight, ite_eq_right hn, mul_zero, mul_zero]
    · rw [ite_eq_right hu, zero_mul, mul_zero]
  · simp

/-- Any active row of a relation modulo U gives a faithful reduced relation
whose exact rotation order is the reduced shift denominator and whose support
still includes the exact phase order. -/
theorem reduce_row (hQ : Q = N * M) {v : ℂ → V} (hv : IsBracket v)
    {t : ℂ} (ht : Radical t) (ha : t ∈ algebraicClosure ℚ ℂ)
    (c : I → ℂ) (h : I → ℕ) (μ : I → ℂ)
    (hh : ∀ i, 0 < h i) (hhN : ∀ i, h i ≤ N)
    (hinj : Function.Injective (fun i => (h i, μ i))) (hμ : ∀ i, μ i ^ M = 1)
    (U : Submodule ℂ V) (hU : (∑ i, c i • phaseRow Q N (h i) (μ i) t v) ∈ U)
    (ρ : V →ₗ[ℂ] V) (hρ : ∀ y ∈ U, ρ y = y)
    (hx : ∀ b : ZMod Q, ρ (v (1 - t * stdAddChar b)) =
      v (1 - t * stdAddChar (b + (M : ZMod Q))))
    (i : I) (hi : c i ≠ 0) :
    Nonempty (Reduced N ((h i : ℚ) / N).den (orderOf (μ i)) v t U) := by
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq (μ i) (NeZero.pos N)
  have he : η ^ Q = 1 := by rw [hQ, pow_mul, hη, hμ]
  obtain ⟨b, hb, _⟩ := phase_unique he
  have hl : label N b = μ i := by rw [label, hb, hη]
  have hs := active_row hQ c h μ hh hhN hinj i hi b hl
  rw [← sum_weights Q N] at hU
  have hr := reduce_component hQ hv ht ha (weights N c h μ) U hU ρ hρ hx _ _ hs
  rwa [frequency_den, labelOrder, hl] at hr


end OddZeta.V3.Lerch.Damping
end

#lint+ docBlameThm
