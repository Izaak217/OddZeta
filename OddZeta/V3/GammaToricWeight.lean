module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightTate

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # A simultaneous translation of Fermat labels · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GammaToric


open Finset GammaWeight
open scoped Classical
variable {N : ℕ} [NeZero N] {I : Type}

/-- The valuation at a conjugate split prime. The last beta slot is
allowed for convenience: it contributes a constant Tate power. -/
def valuation (d : Num N → ℤ) (u : (ZMod N)ˣ) : ℤ :=
  ∑ j, d j * b j u

/-- Passing to the odd part cancels any common Tate twist. -/
def symbol (d : Num N → ℤ) (u : (ZMod N)ˣ) : ℤ :=
  valuation d u - valuation d (-u)

/-- The weight of the product of the entire chain. -/
theorem chain (h : 2 ≤ N) (u : (ZMod N)ˣ) :
    symbol (fun _ => 1) u = (N : ℤ) - 2 * (u : ZMod N).val := by
  have hn : (u : ZMod N) ≠ 0 := by
    let _ : Fact (1 < N) := ⟨h⟩
    exact u.ne_zero
  have : NeZero (u : ZMod N) := ⟨hn⟩
  simp only [symbol, valuation, one_mul, sum_b h, Units.val_neg, ZMod.val_neg_of_ne_zero]
  have := ZMod.val_lt (u : ZMod N)
  omega

/-- Adding the same integer to every exponent adds a multiple of
the separating coordinate even at imprimitive numerators. -/
theorem shift (h : 2 ≤ N) (d : Num N → ℤ) (M : ℤ) (u : (ZMod N)ˣ) :
    symbol (fun j => M + d j) u =
      M * ((N : ℤ) - 2 * (u : ZMod N).val) + symbol d u := by
  rw [← chain h]
  simp only [symbol, valuation, add_mul, sum_add_distrib, one_mul, mul_sub, mul_sum]
  ring

/-- Odd parts of the Gamma Laurent expressions give twice the
integral symbols. -/
theorem exponent_symbol (a : Num N) (u : (ZMod N)ˣ) :
    symbol (exponent a) u = 2 * H a u := by
  have h := H_neg a u
  rw [H_eq, H_eq a u] at h
  unfold symbol valuation
  rw [H_eq]
  linarith

/-- Distinct conjugates of the common shift are already separated at 1. -/
theorem base_injective :
    Function.Injective (fun u : (ZMod N)ˣ => (N : ℤ) - 2 * (u : ZMod N).val) := by
  intro u v h
  apply Units.ext
  apply ZMod.val_injective
  dsimp at h
  omega

end OddZeta.V3.GammaToric

#lint+ docBlameThm
