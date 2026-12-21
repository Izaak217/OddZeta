module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDampingRowRank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Distribution, change of branch and recovery of individual brackets · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Damping

open Finset
open scoped Classical

open ZMod

variable {Q T e N : ℕ} [NeZero Q] [NeZero T] [NeZero e] [NeZero N]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {v : ℂ → V} {t η : ℂ}

/-- Exact invariance of the phase row under multiplying the denominator by e.
The change in the size of a fiber is accounted for by a product, so no scalar
normalization is needed. -/
theorem phaseRow_raise (hT : T = e * Q) (N h : ℕ) (μ : ℂ)
    (hv : IsBracket v) (ht : Radical t) (ha : t ∈ algebraicClosure ℚ ℂ) :
    phaseRow T (e * N) (e * h) μ t v = phaseRow Q N h μ (t ^ e) v := by
  have hw (j : ZMod Q) (k : ZMod e) :
      phaseWeight (e * N) (e * h) μ (fiberPoint T j k) = phaseWeight N h μ j := by
    rw [phaseWeight, phaseWeight, label, label, pow_mul, pow_mul, fiber_phase hT]
  rw [phaseRow, phaseRow, fiber_sum hT]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [hw, ← Finset.smul_sum, fiber_bracket hT hv ht ha]

/-- A different representative of the same phase fiber yields the same row. -/
theorem row_representative (h : ℕ) (ζ η t : ℂ) (v : ℂ → V)
    (hη : η ≠ 0) (he : ζ ^ N = η ^ N) : row N h ζ t v = row N h η t v := by
  have hp : (ζ / η) ^ N = 1 := by rw [div_pow, he, div_self (pow_ne_zero _ hη)]
  obtain ⟨i, hi, _⟩ := phase_unique hp
  have hi' : ζ = η * stdAddChar i := by rw [hi, mul_div_cancel₀ _ hη]
  rw [row, row, hi', ← Equiv.sum_comp (Equiv.addLeft i)
    (fun j => ((η * stdAddChar j) ^ h)⁻¹ • v (1 - t * (η * stdAddChar j)))]
  refine sum_congr rfl fun j _ => ?_
  rw [Equiv.coe_addLeft, AddChar.map_add_eq_mul, mul_assoc η]

/-- Rotating the base radical by a root of unity multiplies the row by its
h-th power, keeping the same support and all ranks. -/
theorem row_rotate (h : ℕ) (η t : ℂ) (v : ℂ → V) (i : ZMod N) :
    row N h η (t * stdAddChar i) v = stdAddChar i ^ h • row N h η t v := by
  rw [row, row, Finset.smul_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addLeft i)
    (fun j => stdAddChar i ^ h • ((η * stdAddChar j) ^ h)⁻¹ • v (1 - t * (η * stdAddChar j)))]
  refine sum_congr rfl fun j _ => ?_
  have he : η * stdAddChar (i + j) = stdAddChar i * (η * stdAddChar j) := by
    rw [AddChar.map_add_eq_mul, mul_left_comm]
  rw [Equiv.coe_addLeft, he, mul_pow (stdAddChar i), mul_inv, smul_smul,
    mul_inv_cancel_left₀ (pow_ne_zero _ (phase_nonzero i)), mul_assoc t]

/-- The nonconstant Fourier sums, with one through N as exponent indices. -/
theorem negative_geometric (j : ZMod N) (hj : j ≠ 0) :
    (∑ h ∈ range N, (stdAddChar j ^ (h + 1))⁻¹) = 0 := by
  have hn : (stdAddChar j)⁻¹ ≠ 1 := by rw [Ne, inv_eq_one]; exact phase_ne_one hj
  simp_rw [← inv_pow, pow_succ, ← sum_mul]
  rw [geom_sum_eq hn, inv_pow, phase_pow_period, inv_one, sub_self, zero_div, zero_mul]

/-- The unnormalized Fourier inverse recovers an individual complementary
class from all shifts of a fixed phase, including the last shift one. -/
theorem row_inverse (N : ℕ) [NeZero N] (hη : η ≠ 0) (t : ℂ) (v : ℂ → V) :
    (∑ h ∈ range N, η ^ (h + 1) • row N (h + 1) η t v) =
      (N : ℂ) • v (1 - t * η) := by
  simp only [row, Finset.smul_sum, smul_smul, mul_pow η, mul_inv,
    ← mul_assoc (η ^ _), mul_inv_cancel₀ (pow_ne_zero _ hη), one_mul]
  rw [sum_comm, sum_eq_single (0 : ZMod N)]
  · simp only [AddChar.map_zero_eq_one, one_pow, inv_one, one_smul, mul_one, sum_const,
      card_range, Nat.cast_smul_eq_nsmul]
  · intro j _ hj
    rw [← sum_smul, negative_geometric j hj, zero_smul]
  · simp

/-- If every shift in an exceptional fiber is old, each individual first
class in that fiber is already in the same old span. -/
theorem individual_mem (N : ℕ) [NeZero N] (hη : η ≠ 0) (t : ℂ) (v : ℂ → V)
    (U : Submodule ℂ V) (h : ∀ i, 0 < i → i ≤ N → row N i η t v ∈ U) :
    v (1 - t * η) ∈ U := by
  have hs : (∑ k ∈ range N, η ^ (k + 1) • row N (k + 1) η t v) ∈ U := by
    exact Submodule.sum_mem U fun k hk =>
      U.smul_mem _ (h _ (Nat.succ_pos _) (mem_range.mp hk))
  rw [row_inverse N hη] at hs
  exact (U.smul_mem_iff (NeZero.ne (N : ℂ))).mp hs


end OddZeta.V3.Lerch.Damping
end

#lint+ docBlameThm
