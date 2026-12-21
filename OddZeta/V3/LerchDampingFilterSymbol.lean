module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDampingFilterValue
public import OddZeta.V3.SymbolRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact cancellation of denominator powers in the symbol of a shifted value · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Damping

open Finset
open scoped Classical

open Symbols ZMod

variable {N m r : ℕ} [NeZero N] {t η β : ℂ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {v : ℂ → V}

/-- The point symbol of weight r + 2, including the conventional minus sign
in the complementary class. -/
def pointSymbol (v : ℂ → V) (z : ℂ) (T : Test V ℂ r) : ℂ :=
  symbol (-v (1 - z)) (v z) T

/-- Apply the very same filter coefficients as for the numerical value. -/
def filteredSymbol (N h : ℕ) [NeZero N] (η t : ℂ) (v : ℂ → V) (T : Test V ℂ r) : ℂ :=
  ∑ j : ZMod N, filterCoeff h (r + 2) t η j * pointSymbol v (t * (η * stdAddChar j)) T

/-- Linear evaluation of the complementary class in a symbol with fixed step. -/
def firstEval (z : V) (T : Test V ℂ r) : V →ₗ[ℂ] ℂ where
  toFun y := symbol y z T
  map_add' x y := by simp only [symbol, map_add]; ring
  map_smul' a x := by simp only [symbol, _root_.map_smul, smul_eq_mul, RingHom.id_apply]; ring

/-- Scaling the common step scales all r + 1 of its occurrences. -/
theorem symbol_step_scale (y z : V) (c : ℂ) (T : Test V ℂ r) :
    symbol y (c • z) T = c ^ (r + 1) * symbol y z T := by
  have he : (T.ls.map (fun f => f (c • z))).prod =
      c ^ r * (T.ls.map (fun f => f z)).prod := by
    simp only [_root_.map_smul, smul_eq_mul]
    rw [List.prod_map_mul, List.map_const', List.prod_replicate, T.size]
  rw [symbol, symbol, he, _root_.map_smul, _root_.map_smul, smul_eq_mul, smul_eq_mul, pow_succ]
  ring

/-- The filtered symbol of weight r + 2 is, up to a nonzero algebraic row
scalar, the symbol of the first Fourier class and the unscaled base bracket.
In particular no power of N remains. -/
theorem filtered_symbol (hv : IsBracket v) (ha : t ∈ algebraicClosure ℚ ℂ) (ht : t ≠ 0)
    (hβ : t ^ N = β⁻¹) (hm : 0 < m) (hη : η ^ m = 1)
    (h : ℕ) (T : Test V ℂ r) :
    filteredSymbol N h η t v T =
      (-1 : ℂ) ^ (r + 2) * (t ^ h)⁻¹ * symbol (row N h η t v) (v β) T := by
  change _ = _ * firstEval (v β) T (row N h η t v)
  rw [filteredSymbol, row, map_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [filterCoeff, pointSymbol, argument_step hv ha ht hβ hm hη, symbol_step_scale,
    _root_.map_smul, smul_eq_mul]
  have he (x : V) : symbol (-x) (v β) T = -firstEval (v β) T x :=
    (firstEval (v β) T).map_neg x
  have hs : (N : ℂ) ^ (r + 1) * (-(N : ℂ)⁻¹) ^ (r + 1) = (-1 : ℂ) ^ (r + 1) := by
    rw [← mul_pow, mul_neg, mul_inv_cancel₀ (NeZero.ne (N : ℂ))]
  rw [he, show r + 2 - 1 = r + 1 by omega, pow_succ (-1 : ℂ) (r + 1), ← hs]
  ring

/-- The row scalar surviving the cancellation is never zero. -/
theorem filter_scale_ne (r h : ℕ) (ht : t ≠ 0) :
    (-1 : ℂ) ^ (r + 2) * (t ^ h)⁻¹ ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (inv_ne_zero (pow_ne_zero _ ht))

/-- Independence modulo the old rows survives any nonzero individual row scalings. -/
theorem free_scale {J O T : Type} [Fintype J] [Fintype O]
    {X : J → T → ℂ} {B : O → T → ℂ} (h : FreeMod X B)
    (c : J → ℂ) (hc : ∀ i, c i ≠ 0) : FreeMod (fun i t => c i * X i t) B := by
  intro a b he i
  have hh := h (fun j => a j * c j) b (by
    intro t
    simpa only [mul_assoc] using he t) i
  exact (mul_eq_zero.mp hh).resolve_right (hc i)


end OddZeta.V3.Lerch.Damping
end

#lint+ docBlameThm
