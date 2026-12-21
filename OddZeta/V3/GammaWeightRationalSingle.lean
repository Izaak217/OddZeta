module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightRationalValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Individual Gamma periods over a field containing pi · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


namespace Arguments


variable {N : ℕ} [NeZero N] {x : ℚ} {B : IntermediateField ℚ ℂ}

/-- An argument of reduced denominator at least three gives a nonzero
column already at the identity embedding of any common level. -/
theorem symbol_one_ne (hn : 2 ≤ N) (hd : 3 ≤ x.den) (h : x.den ∣ N) :
    symbol hn x h 1 ≠ 0 := by
  have h1 : x.den ≠ 1 := by omega
  intro hz
  rw [symbol,ite_eq_right h1,weight,H,Units.val_one,one_mul,
    ZMod.val_natCast_of_lt (lt (label hn x h)),Int.cast_eq_zero] at hz
  have hf : Int.fract x = 1 / 2 := by
    rw [← label_fraction hn h1 h]
    apply (div_eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne N)) two_ne_zero).mpr
    rw [one_mul]
    exact_mod_cast (show (label hn x h).val * 2 = N by omega)
  have he := Rat.den_intFract x
  have hh : (1 / 2 : ℚ).den = 2 := by
    simp
  rw [hf,hh] at he
  omega

/-- Integers and half-integers have algebraic Gamma values over any field
containing pi, with no comparison input. -/
theorem small_algebraic (hp : (Real.pi : ℂ) ∈ B) (hx : Nonpole x) (hd : x.den ≤ 2) :
    IsAlgebraic B (Complex.Gamma (x : ℂ)) := by
  have h0 := x.den_ne_zero
  by_cases h : x.den = 1
  · obtain ⟨c,_,he⟩ := integer hx h
    rw [he]
    exact isAlgebraic_algebraMap (A := ℂ) (⟨_,SubfieldClass.ratCast_mem B c⟩ : B)
  obtain ⟨c,_,he⟩ := half_integer hx (by omega)
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  rw [he]
  exact isAlgebraic_algebraMap (A := ℂ) (⟨_,B.mul_mem (SubfieldClass.ratCast_mem B c) hp⟩ : B)

/-- For a rational nonpole, under the common-level comparison hypothesis,
the only algebraic cases over the old field are denominators one and two. -/
theorem algebraic_iff (hn : 2 ≤ N) (hp : (Real.pi : ℂ) ∈ B) (ha : GammaToric.Available B N)
    (hx : Nonpole x) (h : x.den ∣ N) :
    IsAlgebraic B (Complex.Gamma (x : ℂ)) ↔ x.den ≤ 2 := by
  refine ⟨fun he ↦ ?_,small_algebraic hp hx⟩
  by_contra! hd
  have hi := (values_iff hn hp ha (fun _ : Unit ↦ x) (fun _ ↦ hx) (fun _ ↦ h)).mpr
    (linearIndependent_unique_iff.mpr (fun hh ↦ symbol_one_ne hn hd h (congrFun hh 1)))
  exact hi.transcendental () he

end Arguments

end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
