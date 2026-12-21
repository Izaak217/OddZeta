module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightFamily
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The inverse beta step at the level of values and all conjugate weights · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


variable {N : ℕ}

/-- Initial Gamma slot, defined whenever there is an interior numerator. -/
def initial (j : Num N) : Num N :=
  ⟨1,mem_Ico.mpr ⟨le_rfl,lt_of_le_of_lt (pos j) (lt j)⟩⟩

/-- The second Gamma argument in the denominator of a nonterminal beta step. -/
def following (j : Num N) (h : j.val + 1 < N) : Num N :=
  ⟨j.val + 1,mem_Ico.mpr ⟨Nat.succ_pos _,h⟩⟩

/-- Exact inverse of the normalized Laurent change on nonterminal beta slots.
No algebraic scalar is needed in this direction. -/
theorem beta_inverse (j : Num N) (h : j.val + 1 < N) :
    beta j ^ (2 * N) / tau ^ N = Y (initial j) * Y j / Y (following j h) := by
  have he : beta j = gamma (initial j) * gamma j / gamma (following j h) := by
    change term N j.val = _
    rw [term_eq ((pos j).trans (lt j)) (pos j),gamma,gamma,gamma]
    simp only [initial,following,Nat.cast_one]
  rw [he,div_pow,mul_pow,Y,Y,Y]
  have hz := gamma_ne_zero (following j h)
  have ht := tau_ne
  field_simp

variable [NeZero N]

/-- Exactly the same inverse step holds for every integral conjugate weight. -/
theorem b_inverse (j : Num N) (h : j.val + 1 < N) (u : (ZMod N)ˣ) :
    2 * (N : ℤ) * b j u - N =
      H (initial j) u + H j u - H (following j h) u := by
  have he := recurrence u (pos j) h
  change (N : ℤ) * b j u = _ at he
  simp only [H,initial,following,Nat.cast_one,mul_one]
  linarith

/-- Ordinary beta steps have complementary Hodge indicators under complex
conjugation, whereas the terminal slot is Tate at both embeddings. -/
theorem b_conjugate (j : Num N) (u : (ZMod N)ˣ) :
    b j u + b j (-u) = if j.val + 1 = N then 2 else 1 := by
  split_ifs with h
  · have hN : 2 ≤ N := by have := pos j; omega
    have hj : j = last hN := Subtype.ext (show j.val = N-1 by omega)
    rw [hj,b_last,b_last]
    norm_num
  · have hj : j.val+1 < N := by have := lt j; omega
    have he := b_inverse j hj u
    have he' := b_inverse j hj (-u)
    rw [H_neg,H_neg,H_neg] at he'
    have hn : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
    apply mul_left_cancel₀ hn
    rw [mul_add]
    linarith


end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
