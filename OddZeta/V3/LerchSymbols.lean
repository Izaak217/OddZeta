module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchEndpoints
public import OddZeta.V3.LerchAlgebraic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two normalized endpoint columns in the logarithmic and exterior tests · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open Finset

variable {N : ℕ} [NeZero N]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {a : ℝ}

/-- Brackets turn multiplication of nonzero algebraic arguments into addition. Values off
that domain never enter the calculation. The scalar extension here is to the complex numbers. -/
def IsBracket (v : ℂ → V) : Prop :=
  ∀ {x y : ℂ}, x ∈ algebraicClosure ℚ ℂ → y ∈ algebraicClosure ℚ ℂ →
    x ≠ 0 → y ≠ 0 → v (x * y) = v x + v y

variable {v : ℂ → V}

omit [Module ℂ V] in
/-- The unit has zero bracket. -/
theorem IsBracket.one (hv : IsBracket v) : v 1 = 0 := by
  have he := hv (one_mem _) (one_mem _) one_ne_zero one_ne_zero
  rw [one_mul] at he
  exact add_left_cancel (show v 1 + v 1 = v 1 + 0 by rw [← he, add_zero])

/-- Brackets replace powers by scalar multiples. -/
theorem IsBracket.pow (hv : IsBracket v) {x : ℂ}
    (hx : x ∈ algebraicClosure ℚ ℂ) (hx0 : x ≠ 0) (n : ℕ) :
    v (x ^ n) = (n : ℂ) • v x := by
  induction n with
  | zero => rw [pow_zero, hv.one, Nat.cast_zero, zero_smul]
  | succ n ih =>
    rw [pow_succ, hv (pow_mem hx n) hx (pow_ne_zero n hx0) hx0, ih,
      Nat.cast_add_one, add_smul, one_smul]

/-- All phases in both signs disappear in a bracket. -/
theorem IsBracket.phase (hv : IsBracket v) (j : ZMod N) (i : ZMod 2) :
    v (phaseRoot j i) = 0 := by
  have h0 : phaseRoot j i ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [phaseRoot_norm]; exact one_ne_zero)
  have he := hv.pow (phaseRoot_mem j i) h0 (2 * N)
  rw [pow_mul, phaseRoot_pow, phase_pow_period, hv.one] at he
  have hN : ((2 * N : ℕ) : ℂ) ≠ 0 := NeZero.ne _
  exact (smul_eq_zero.mp he.symm).resolve_left hN

/-- The unscaled class Z used simultaneously at the two endpoint weights. -/
def endpointClass (v : ℂ → V) (p h : ℕ) (c : ZMod N → ℂ) : V :=
  ∑ j : ZMod N, ∑ i : ZMod 2, (coefficients N c j * (phaseRoot j i ^ h)⁻¹) •
    v ((Real.sqrt p : ℂ) - phaseRoot j i)

/-- Apply exactly the scalar factors from (5) to any single-argument symbol. -/
def endpointSymbol (f : ℂ → V) (p k h : ℕ) (c : ZMod N → ℂ) : V :=
  ((2 : ℂ) ^ (k - 1) * (Real.sqrt p : ℂ) ^ h) •
    ∑ j : ZMod N, ∑ i : ZMod 2, (coefficients N c j * (phaseRoot j i ^ h)⁻¹) •
      f (radial p 2 * phaseRoot j i)

/-- The coefficient array gives the actual analytic transform on the polylogarithm. -/
theorem endpointSymbol_li (c : ZMod N → ℂ) {p h k : ℕ} (hp : 1 < p)
    (hh : 0 < h) (hh2 : h ≤ 2) (hk : 0 < k) :
    endpointSymbol (fun x => li x k) p k h c =
      twist c (p : ℂ)⁻¹ k ((h : ℝ) / 2) := by
  have he := twist_eq_li_sum 2 c (radial_norm_lt_one hp 2) (radial_ne_zero hp 2) hh hh2 hk
  rw [radial_pow, Nat.cast_ofNat, Nat.cast_ofNat] at he
  rw [he]
  simp only [endpointSymbol, radial_two, inv_pow, inv_inv, smul_eq_mul]

/-- In both signs the square root represents one half of the rational prime class. -/
theorem IsBracket.sqrt (hv : IsBracket v) {p : ℕ} (hp : 1 < p) :
    v (p : ℂ) = (2 : ℂ) • v (Real.sqrt p : ℂ) := by
  have hm := inv_mem (radial_mem p 2)
  rw [radial_two, inv_inv] at hm
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hn : (Real.sqrt p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp0).ne'
  have he := hv.pow hm hn 2
  rw [← Complex.ofReal_pow, Real.sq_sqrt hp0.le, Complex.ofReal_natCast,
    Nat.cast_ofNat] at he
  exact he

/-- Compute both bracket entries of an endpoint argument before taking projections. -/
theorem IsBracket.endpoint (hv : IsBracket v) {p : ℕ} (hp : 1 < p)
    (j : ZMod N) (i : ZMod 2) :
    v (radial p 2 * phaseRoot j i) = -v (Real.sqrt p : ℂ) ∧
    v ((Real.sqrt p : ℂ) - phaseRoot j i) =
      v (Real.sqrt p : ℂ) + v (1 - radial p 2 * phaseRoot j i) := by
  have hm := inv_mem (radial_mem p 2)
  rw [radial_two, inv_inv] at hm
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hn : (Real.sqrt p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp0).ne'
  have hx := mul_mem (radial_mem p 2) (phaseRoot_mem j i)
  have hx0 : radial p 2 * phaseRoot j i ≠ 0 :=
    mul_ne_zero (radial_ne_zero hp 2)
      (norm_ne_zero_iff.mp (by rw [phaseRoot_norm]; exact one_ne_zero))
  have h1 : 1 - radial p 2 * phaseRoot j i ≠ 0 := by
    intro he
    have hc := radial_phase_norm_lt_one hp j i
    rw [← sub_eq_zero.mp he, norm_one] at hc
    exact lt_irrefl _ hc
  have he : (Real.sqrt p : ℂ) * (radial p 2 * phaseRoot j i) = phaseRoot j i := by
    rw [radial_two, mul_inv_cancel_left₀ hn]
  constructor
  · have ht := hv hm hx hn hx0
    rw [he, hv.phase] at ht
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans ht.symm)
  · rw [← hv hm (sub_mem (one_mem _) hx) hn h1, mul_sub, mul_one, he]

/-- At weight one, a normalized valuation difference kills the rational prime.
Its column is exactly the negative scaled Z, with no omitted correction. -/
theorem endpointSymbol_one (hv : IsBracket v) {p : ℕ} (hp : 1 < p)
    (hvp : v (p : ℂ) = 0) (h : ℕ) (c : ZMod N → ℂ) :
    endpointSymbol (fun x => -v (1 - x)) p 1 h c =
      -((Real.sqrt p : ℂ) ^ h • endpointClass v p h c) := by
  rw [hv.sqrt hp] at hvp
  have hs := (smul_eq_zero.mp hvp).resolve_left (by norm_num)
  have he (j : ZMod N) (i : ZMod 2) :
      v ((Real.sqrt p : ℂ) - phaseRoot j i) = v (1 - radial p 2 * phaseRoot j i) := by
    rw [(hv.endpoint hp j i).2, hs, zero_add]
  simp only [endpointSymbol, endpointClass, Nat.sub_self, pow_zero, one_mul, he,
    smul_neg, sum_neg_distrib]

/-- A bilinear alternating pairing is skew-symmetric. -/
theorem skew_of_alternating (B : V →ₗ[ℂ] V →ₗ[ℂ] W) (hB : ∀ x, B x x = 0) (x y : V) :
    B x y = -B y x := by
  have ht := hB (x + y)
  simp only [map_add, LinearMap.add_apply, hB, zero_add, add_zero] at ht
  exact eq_neg_iff_add_eq_zero.mpr ((add_comm _ _).trans ht)

/-- The factor two in (5) cancels the half step in the dilogarithm symbol.
This pointwise calculation works for every alternating bilinear pairing. -/
theorem symbol_two_point (hv : IsBracket v) (B : V →ₗ[ℂ] V →ₗ[ℂ] W)
    (hB : ∀ x, B x x = 0) {p : ℕ} (hp : 1 < p) (j : ZMod N) (i : ZMod 2) :
    (2 : ℂ) • (-B (v (1 - radial p 2 * phaseRoot j i)) (v (radial p 2 * phaseRoot j i))) =
      -B (v (p : ℂ)) (v ((Real.sqrt p : ℂ) - phaseRoot j i)) := by
  rw [(hv.endpoint hp j i).1, (hv.endpoint hp j i).2, hv.sqrt hp, map_neg, neg_neg,
    map_smul, LinearMap.smul_apply, map_add, hB, zero_add,
    skew_of_alternating B hB (v (Real.sqrt p : ℂ)), smul_neg, neg_neg]

/-- Weight two, synthesis (4). Applying the alternating symbol with the very same
coefficients that realize the analytic sum yields the normalized exterior column.
No implication from a vanishing symbol to a numerical relation is made here. -/
theorem endpointSymbol_two (hv : IsBracket v) (B : V →ₗ[ℂ] V →ₗ[ℂ] W)
    (hB : ∀ x, B x x = 0) {p : ℕ} (hp : 1 < p) (h : ℕ) (c : ZMod N → ℂ) :
    endpointSymbol (fun x => -B (v (1 - x)) (v x)) p 2 h c =
      -((Real.sqrt p : ℂ) ^ h • B (v (p : ℂ)) (endpointClass v p h c)) := by
  have he (j : ZMod N) (i : ZMod 2) (r : ℂ) :
      (2 : ℂ) • (r • (-B (v (1 - radial p 2 * phaseRoot j i)) (v (radial p 2 * phaseRoot j i)))) =
        -(r • B (v (p : ℂ)) (v ((Real.sqrt p : ℂ) - phaseRoot j i))) := by
    rw [smul_comm, symbol_two_point hv B hB hp j i, smul_neg]
  rw [endpointSymbol, show (2 : ℕ) - 1 = 1 by rfl, pow_one, mul_comm, mul_smul]
  simp only [Finset.smul_sum, he]
  simp only [endpointClass, map_sum, map_smul, Finset.smul_sum, sum_neg_distrib, smul_neg]

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
