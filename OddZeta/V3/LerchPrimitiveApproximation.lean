module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveArch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite algebraic enclosures for complementary absolute logarithms · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


open Filter
open scoped Topology ComplexConjugate

variable {Q e : ℕ} [NeZero Q] [NeZero e]
  {V P : Type} [AddCommGroup V] [Module ℂ V] {D : Places V P}

/-- A finite polynomial expression approximating twice the real logarithm. -/
def approximation (z : ℂ) (n : ℕ) : ℂ := partialLog z n + conj (partialLog z n)

/-- Geometric tail bound after n terms, including n = 0. -/
def error (r : ℝ) (n : ℕ) : ℝ := 2 * ((1 - r)⁻¹ * r ^ n)

/-- Explicit error bound on the entire open disk. -/
theorem approximation_error (z : ℂ) (hz : ‖z‖ < 1) (n : ℕ) :
    ‖2 * Ordinary.logValue z - approximation z n‖ ≤ error ‖z‖ n := by
  let f := fun k : ℕ => z ^ k / (k : ℂ)
  have hf (k : ℕ) : ‖f k‖ ≤ ‖z‖ ^ k := by
    by_cases h : k = 0
    · simp [f, h]
    unfold f
    rw [norm_div, norm_pow, Complex.norm_natCast]
    exact div_le_self (by positivity) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
  have hs := (geometric_bound (norm_nonneg z) hz f
    (K := 1) (fun k => by rw [mul_one]; exact hf k)).1
  have he := (geometric_bound (norm_nonneg z) hz (fun k => f (k + n))
    (K := ‖z‖ ^ n) (fun k => by rw [← pow_add]; exact hf _)).2
  have ht := hs.hasSum.tendsto_sum_nat
  have hne : z ≠ 1 := fun h => hz.ne (by rw [h, norm_one])
  have hv' := ht.add ((continuous_star.tendsto _).comp ht)
  change Tendsto (fun m => partialLog z m + conj (partialLog z m)) atTop
    (𝓝 ((∑' k, f k) + conj (∑' k, f k))) at hv'
  have hv := tendsto_nhds_unique (real_log_limit hz.le hne) hv'
  rw [hv, ← hs.sum_add_tsum_nat_add n, map_add, approximation]
  change ‖((partialLog z n + _) + (conj (partialLog z n) + _)) - _‖ ≤ _
  rw [add_add_add_comm, add_sub_cancel_left]
  exact (norm_add_le _ _).trans (by rw [Complex.norm_conj, error, two_mul]; exact add_le_add he he)

/-- The actual conjugated point in an arbitrary cyclotomic embedding. -/
def point (q : Nat.Primes) (e : ℕ) [NeZero e] (g : Gamma) (b : ZMod Q) : ℂ :=
  g (Ordinary.rad q.val (2 * e) * Ordinary.ph b)

/-- The phase and the embedding do not change the root radius. -/
theorem point_norm (q : Nat.Primes) (g : Gamma) (b : ZMod Q) :
    ‖point q e g b‖ = ‖radial q.val (2 * e)‖ := by
  let a := Ordinary.rad q.val (2 * e)
  have ha : a ^ (2 * e) = (q.val : AlgNumbers)⁻¹ := Subtype.ext (radial_pow _ _)
  have ht : g a ^ (2 * e) = (q.val : AlgNumbers)⁻¹ := by
    rw [← map_pow, ha, map_inv₀, map_natCast]
  have ht' : (g a : ℂ) ^ (2 * e) = (q.val : ℂ)⁻¹ := congrArg Subtype.val ht
  have hb : g (Ordinary.ph b) ^ Q = 1 := by rw [← map_pow, Ordinary.ph_pow, map_one]
  obtain ⟨j, hj⟩ := Ordinary.ph_exists hb
  rw [point, map_mul, ← hj]
  change ‖(g a : ℂ) * stdAddChar j‖ = _
  rw [norm_mul, phase_norm, mul_one]
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (NeZero.ne (2 * e))).mp
  rw [← norm_pow, ht', ← norm_pow, radial_pow]

/-- Every logarithmic embedding supplies a scalar test of the actual
complementary classes. -/
theorem point_test (H : Ordinary.Archimedean D) (q : Nat.Primes) (e Q : ℕ)
    [NeZero e] [NeZero Q] (g : Gamma) :
    ∃ L : Module.Dual ℂ V, ∀ b : ZMod Q,
      L (D.v (1 - radial q.val (2 * e) * stdAddChar b)) =
        Ordinary.logValue (point q e g b) := by
  obtain ⟨L, hL⟩ := H g
  refine ⟨-L, fun b => ?_⟩
  have hn : 1 - Ordinary.rad q.val (2 * e) * Ordinary.ph b ≠ 0 := by
    intro he
    have hv : 1 - radial q.val (2 * e) * stdAddChar b = 0 := congrArg Subtype.val he
    have hu := congrArg norm (sub_eq_zero.mp hv)
    rw [norm_one, norm_mul, phase_norm, mul_one] at hu
    exact (radial_norm_lt_one q.property.one_lt _).ne' hu
  have hv := hL _ hn
  rw [map_sub, map_one] at hv
  exact congrArg Neg.neg hv


end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
