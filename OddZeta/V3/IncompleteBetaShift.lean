module

import Batteries.Tactic.Lint
public import OddZeta.V3.IncompleteBetaStep
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # All integer shifts and algebraic termination · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.IncompleteBeta

open Real Set MeasureTheory Beta.Euler
open scoped Classical


variable {a b : ℚ} {t : ℝ}

/-- Simultaneous integer raises at a fixed algebraic endpoint. -/
theorem raise (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Ioo (0 : ℝ) 1)
    (ht' : (t : ℂ) ∈ algebraicClosure ℚ ℂ) (m n : ℕ) :
    Affine (entry (a+m) (b+n) t) (entry a b t) := by
  induction m with
  | zero =>
    rw [Nat.cast_zero,add_zero]
    induction n with
    | zero => rw [Nat.cast_zero,add_zero]; exact .refl _
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc]
      exact (step_right ha (by positivity) ht ht').trans ih
  | succ m ih =>
    rw [Nat.cast_succ,← add_assoc]
    exact (step_left (by positivity) (by positivity) ht ht').trans ih

/-- Integer translations in either direction work as long as both
parameter pairs are strictly positive. -/
theorem shift (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Ioo (0 : ℝ) 1)
    (ht' : (t : ℂ) ∈ algebraicClosure ℚ ℂ) (m n : ℤ)
    (ha' : 0 < a+m) (hb' : 0 < b+n) :
    Affine (entry (a+m) (b+n) t) (entry a b t) := by
  have hh (x : ℚ) (k : ℤ) : x+k+(-k).toNat = x+k.toNat := by
    have h : k + ((-k).toNat : ℤ) = (k.toNat : ℤ) := by omega
    rw [add_assoc,← Int.cast_natCast,← Int.cast_add,h,Int.cast_natCast]
  have g := (raise ha' hb' ht ht' (-m).toNat (-n).toNat).symm
  rw [hh,hh] at g
  exact g.trans (raise ha hb ht ht' _ _)

/-- An arbitrary positive integer in the first slot is algebraic at an
algebraic endpoint, independently of the second positive rational parameter. -/
theorem integer_left (m : ℕ) (hm : 0 < m) (hb : 0 < b)
    (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : (t : ℂ) ∈ algebraicClosure ℚ ℂ) :
    entry m b t ∈ algebraicClosure ℚ ℂ := by
  have h := raise (by norm_num : (0 : ℚ) < 1) hb ht ht' (m-1) 0
  rw [Nat.cast_zero,add_zero,Nat.cast_sub hm,Nat.cast_one,
    show (1 : ℚ)+(m-1)=m by ring] at h
  exact (h.mem_iff le_rfl).mpr (terminal_left hb ht ht')

/-- Algebraic termination in the second slot. -/
theorem integer_right (ha : 0 < a) (n : ℕ) (hn : 0 < n)
    (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : (t : ℂ) ∈ algebraicClosure ℚ ℂ) :
    entry a n t ∈ algebraicClosure ℚ ℂ := by
  have h := raise ha (by norm_num : (0 : ℚ) < 1) ht ht' 0 (n-1)
  rw [Nat.cast_zero,add_zero,Nat.cast_sub hn,Nat.cast_one,
    show (1 : ℚ)+(n-1)=n by ring] at h
  exact (h.mem_iff le_rfl).mpr (terminal_right ha ht ht')

end OddZeta.V3.IncompleteBeta
end

#lint+ docBlameThm
