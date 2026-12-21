module

import Batteries.Tactic.Lint
public import OddZeta.V3.IncompleteBetaShift
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Common-level residues and original rational arguments · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.IncompleteBeta

open Real Set MeasureTheory Beta.Euler
open scoped Classical


variable {a b : ℚ} {m n q : ℕ} {t : ℝ}

/-- Representatives from 1 through q, with multiples of q ending at q. -/
def residue (q m : ℕ) : ℕ := (m-1) % q + 1

/-- The positive representatives remain in the closed unit interval
after division by q. -/
theorem residue_bounds (hq : 0 < q) (m : ℕ) : 0 < residue q m ∧ residue q m ≤ q :=
  ⟨Nat.succ_pos _,Nat.mod_lt _ hq⟩

/-- The omitted part is an actual nonnegative integer. -/
theorem residue_fraction (hm : 0 < m) (hq : 0 < q) :
    (m : ℚ)/q = (residue q m : ℚ)/q + ((m-1)/q : ℕ) := by
  have hs : m = residue q m + q * ((m-1)/q) := by
    have := Nat.mod_add_div (m-1) q
    unfold residue
    omega
  have hh := congrArg (Nat.cast : ℕ → ℚ) hs
  rw [Nat.cast_add,Nat.cast_mul] at hh
  have hq' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  apply (div_eq_iff hq').mpr
  rw [add_mul,div_mul_cancel₀ _ hq',mul_comm _ (q : ℚ)]
  exact hh

/-- Reduction to the box 1 through q at the same level, with nonzero
rational scale and an algebraic boundary contribution. -/
theorem residue_entry (hm : 0 < m) (hn : 0 < n) (hq : 0 < q)
    (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : (t : ℂ) ∈ algebraicClosure ℚ ℂ) :
    Affine (entry ((m : ℚ)/q) ((n : ℚ)/q) t)
      (entry ((residue q m : ℚ)/q) ((residue q n : ℚ)/q) t) := by
  have hm' := (residue_bounds hq m).1
  have hn' := (residue_bounds hq n).1
  rw [residue_fraction hm hq,residue_fraction hn hq]
  exact raise (by positivity) (by positivity) ht ht' _ _

/-- Two arbitrary positive rational arguments always admit positive
numerators at the same positive level. -/
theorem common (ha : 0 < a) (hb : 0 < b) :
    ∃ m n q : ℕ, 0 < m ∧ 0 < n ∧ 0 < q ∧ a = (m : ℚ)/q ∧ b = (n : ℚ)/q := by
  have ha' := Rat.num_pos.mpr ha
  have hb' := Rat.num_pos.mpr hb
  have ha0 := Nat.pos_of_ne_zero a.den_ne_zero
  have hb0 := Nat.pos_of_ne_zero b.den_ne_zero
  refine ⟨a.num.toNat*b.den,b.num.toNat*a.den,a.den*b.den,
    Nat.mul_pos (by omega) hb0,Nat.mul_pos (by omega) ha0,Nat.mul_pos ha0 hb0,?_,?_⟩
  · rw [Nat.cast_mul,Nat.cast_mul,mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr b.den_ne_zero),
      ← Int.cast_natCast,Int.toNat_of_nonneg ha'.le,Rat.num_div_den]
  · rw [Nat.cast_mul,Nat.cast_mul,mul_comm (a.den : ℚ),
      mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr a.den_ne_zero),
      ← Int.cast_natCast,Int.toNat_of_nonneg hb'.le,Rat.num_div_den]

end OddZeta.V3.IncompleteBeta
end

#lint+ docBlameThm
