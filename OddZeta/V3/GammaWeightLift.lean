module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightPrimitive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Transfer of odd primitive Fourier weights to any common level · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical

open Character Character.Distribution DirichletCharacter

variable {N d : ℕ} [NeZero N] [NeZero d]

/-- Clearing denominators on an imprimitive fraction. -/
def inflate (h : d ∣ N) (x : Num d) : Num N :=
  ⟨N/d * x.val, mem_Ico.mpr (by
    have hl : 0 < N/d := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) h) (NeZero.pos d)
    exact ⟨Nat.mul_pos hl (pos x),
      (Nat.mul_lt_mul_of_pos_left (lt x) hl).trans_eq (Nat.div_mul_cancel h)⟩)⟩

/-- The reduction of the conjugating unit commutes with clearing the denominator. -/
theorem inflate_val (h : d ∣ N) (x : Num d) (u : (ZMod N)ˣ) :
    ((u : ZMod N) * (inflate h x).val).val =
      N/d * ((ZMod.unitsMap h u).val * x.val).val := by
  have hc : (ZMod.unitsMap h u).val = (u.val.val : ZMod d) := by
    change ZMod.castHom h (ZMod d) u.val = _
    rw [← map_natCast (ZMod.castHom h (ZMod d)),ZMod.natCast_zmod_val]
  have hv : (u : ZMod N) * (inflate h x).val =
      ((N/d * (u.val.val * x.val) : ℕ) : ZMod N) := by
    change (u : ZMod N) * ((N/d * x.val : ℕ) : ZMod N) = _
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,ZMod.natCast_zmod_val,mul_left_comm]
  rw [hc,hv,← Nat.cast_mul,ZMod.val_natCast,ZMod.val_natCast]
  exact (congrArg (fun v ↦ (N/d * (u.val.val * x.val)) % v) (Nat.div_mul_cancel h).symm).trans
    (Nat.mul_mod_mul_left _ _ _)

/-- The integral Hodge column scales by the ratio of the levels. -/
theorem inflate_H (h : d ∣ N) (x : Num d) (u : (ZMod N)ˣ) :
    H (inflate h x) u = ((N/d : ℕ) : ℤ) * H x (ZMod.unitsMap h u) := by
  have hm : ((N/d : ℕ) : ℤ) * d = N := by
    rw [← Nat.cast_mul,Nat.div_mul_cancel h]
  rw [H,H,inflate_val,Nat.cast_mul,mul_sub,hm]
  ring

/-- A unit regarded as the corresponding strictly interior numerator. -/
def numerator [Nontrivial (ZMod d)] (x : (ZMod d)ˣ) : Num d :=
  ⟨x.val.val,mem_Ico.mpr
    ⟨Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr x.isUnit.ne_zero),ZMod.val_lt _⟩⟩

/-- Complex extension of the rational column. -/
def column (a : Num N) (u : (ZMod N)ˣ) : ℂ := weight a u

/-- The normalized scaled column agrees with the primitive Fourier input
at the exact real numerator, without an Euler factor or a conjugate scalar. -/
theorem normalized [Nontrivial (ZMod d)] (h : d ∣ N) (x : (ZMod d)ˣ) (u : (ZMod N)ˣ) :
    tau / (2 * (N : ℂ)) * column (inflate h (numerator x)) u =
      tau * ((d : ℂ) - 2 * ((ZMod.unitsMap h u).val * x.val).val) / (2 * (d : ℂ)) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hm : ((N/d : ℕ) : ℂ) * d = N := by
    rw [← Nat.cast_mul,Nat.div_mul_cancel h]
  rw [column,weight,inflate_H,H]
  simp only [numerator,ZMod.natCast_zmod_val]
  simp only [Int.cast_mul,Int.cast_sub,Int.cast_ofNat,Int.cast_natCast,Rat.cast_mul,
    Rat.cast_sub,Rat.cast_ofNat,Rat.cast_natCast]
  field_simp
  rw [← hm]
  ring

end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
