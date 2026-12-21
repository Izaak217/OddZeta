module

import Batteries.Tactic.Lint
public import OddZeta.V3.IncompleteBetaLogarithms
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integer, complementary and Fermat cases at a fixed rational level · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.IncompleteBeta

open Real Set MeasureTheory Beta.Euler
open scoped Classical


variable {q m n : ℕ} {t : ℝ} {B : IntermediateField ℚ ℂ}

/-- The nonterminal, noncomplementary pairs indexing the Fermat columns. -/
def Interior (q m n : ℕ) : Prop :=
  0 < m ∧ m < q ∧ 0 < n ∧ n < q ∧ m+n ≠ q

/-- The representative box includes q itself. Its boundary consists of
the two integral terminal slots and the complementary logarithmic diagonal. -/
theorem boundary_slots (hB : algebraicClosure ℚ ℂ ≤ B)
    (hlog : ∀ z : ℂ, z ∈ algebraicClosure ℚ ℂ → z ≠ 0 → Complex.log z ∈ B)
    (hq : 0 < q) (hm : 0 < m) (hm' : m ≤ q) (hn : 0 < n) (hn' : n ≤ q)
    (he : ¬Interior q m n) (ht : t ∈ Ioo (0 : ℝ) 1)
    (ht' : (t : ℂ) ∈ algebraicClosure ℚ ℂ) :
    entry ((m : ℚ)/q) ((n : ℚ)/q) t ∈ B := by
  by_cases hmq : m = q
  · rw [hmq,div_self (Nat.cast_ne_zero.mpr hq.ne')]
    exact hB (terminal_left (by positivity) ht ht')
  by_cases hnq : n = q
  · rw [hnq,div_self (Nat.cast_ne_zero.mpr hq.ne')]
    exact hB (terminal_right (by positivity) ht ht')
  exact complementary_mem hB hlog hq hm (by unfold Interior at he; omega) ht ht'

/-- Rational translation of either kind of terminal slot stays inside
the coefficient field. -/
theorem old_case (hB : algebraicClosure ℚ ℂ ≤ B)
    (hlog : ∀ z : ℂ, z ∈ algebraicClosure ℚ ℂ → z ≠ 0 → Complex.log z ∈ B)
    (hm : 0 < m) (hn : 0 < n) (hq : 0 < q)
    (he : ¬Interior q (residue q m) (residue q n)) (ht : t ∈ Ioo (0 : ℝ) 1)
    (ht' : (t : ℂ) ∈ algebraicClosure ℚ ℂ) :
    entry ((m : ℚ)/q) ((n : ℚ)/q) t ∈ B := by
  have h := residue_entry hm hn hq ht ht'
  exact (h.mem_iff hB).mpr (boundary_slots hB hlog hq (residue_bounds hq m).1
    (residue_bounds hq m).2 (residue_bounds hq n).1 (residue_bounds hq n).2 he ht ht')

/-- The original entry and its reduced Fermat integral at the positive
radical differ only by a nonzero rational scale and an algebraic constant.
This holds even before classifying the terminal slots. -/
theorem to_fermat (hm : 0 < m) (hn : 0 < n) (hq : 0 < q)
    (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : (t : ℂ) ∈ algebraicClosure ℚ ℂ) :
    Affine (entry ((m : ℚ)/q) ((n : ℚ)/q) t)
      (fermat q (residue q m) (residue q n) (radical q t) : ℂ) := by
  rw [← entry_fermat hq (residue_bounds hq m).1 _ ht]
  exact residue_entry hm hn hq ht ht'

end OddZeta.V3.IncompleteBeta
end

#lint+ docBlameThm
