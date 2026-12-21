module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveQuadratic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Independent sign actions away from a cyclotomic conductor · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


open Ordinary

variable {m N d : ℕ} [NeZero m] [NeZero N] {σ : Gamma}

/-- An automorphism fixes the entire group of m-th roots of unity. -/
def Fixes (σ : Gamma) (m : ℕ) : Prop := ∀ z : AlgNumbers, z ^ m = 1 → σ z = z

omit [NeZero m] [NeZero N] in
/-- Fixing a group of roots of unity fixes each smaller group. -/
theorem Fixes.of_dvd (h : Fixes σ m) (hd : N ∣ m) : Fixes σ N := by
  intro z hz
  obtain ⟨k,rfl⟩ := hd
  exact h z (by rw [pow_mul,hz,one_pow])

/-- A multiplier congruent to one fixes all roots at that level. -/
theorem Multiplier.fixes (h : Multiplier σ m d) (hd : (d : ZMod m) = 1) : Fixes σ m := by
  intro z hz
  obtain ⟨i,rfl⟩ := ph_exists hz
  rw [h i,hd,mul_one]

/-- At relatively prime moduli we can realize an arbitrary power action
on one group of roots while fixing the other pointwise. -/
theorem common_action (hc : m.Coprime N) (a : (ZMod N)ˣ) :
    ∃ (σ : Gamma) (d : ℕ), Fixes σ m ∧ Multiplier σ N d ∧ (d : ZMod N) = a.val := by
  let C := ZMod.chineseRemainder hc
  let d := (C.symm (1, a.val)).val
  have ht : C (d : ZMod (m * N)) = (1, a.val) := by
    unfold d
    rw [natCast_zmod_val, RingEquiv.apply_symm_apply]
  rw [map_natCast] at ht
  have hm : (d : ZMod m) = 1 := congrArg Prod.fst ht
  have hn : (d : ZMod N) = a.val := congrArg Prod.snd ht
  have hd : d.Coprime (m * N) := by
    rw [Nat.coprime_mul_iff_right, ← ZMod.isUnit_iff_coprime, ← ZMod.isUnit_iff_coprime, hm,hn]
    exact ⟨isUnit_one,a.isUnit⟩
  obtain ⟨σ,hσ⟩ := exists_multiplier hd
  exact ⟨σ,d,(hσ m (dvd_mul_right _ _)).fixes hm,hσ N (dvd_mul_left _ _), hn⟩

/-- Once one square root is negated, the other has the same sign law. -/
theorem transfer_neg {x y : AlgNumbers} (hx : σ x = -x) (hy : y ^ 2 = x ^ 2) : σ y = -y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with rfl | hy
  · exact hx
  · rw [hy,map_neg,hx]

/-- The fourth root of unity giving the sign correction for odd primes. -/
def imaginary : AlgNumbers := ph (1 : ZMod 4)

/-- The chosen phase is a square root of minus one. -/
theorem imaginary_sq : imaginary ^ 2 = -1 := by
  rw [imaginary, sq, ← ph_add]
  exact ph_half (2 : ZMod 4) (by decide) (by decide)

/-- For odd m, one can negate the fourth root while fixing every
m-th root of unity. -/
theorem negate_imaginary (hm : Odd m) : ∃ σ : Gamma, Fixes σ m ∧ σ imaginary = -imaginary := by
  have hc : m.Coprime 4 := by
    rw [show 4 = 2 ^ 2 by decide]
    exact (Nat.coprime_two_right.mpr hm).pow_right _
  obtain ⟨σ,d,hf,hσ,hd⟩ := common_action hc (-1)
  refine ⟨σ,hf,?_⟩
  rw [imaginary,hσ 1,hd,one_mul]
  exact ph_sign (2 : ZMod 4) (by decide) (by decide) 1

/-- The square root of two can always be negated over an odd order. -/
theorem negate_two (hm : Odd m) :
    ∃ σ : Gamma, Fixes σ m ∧ ∀ y : AlgNumbers, y ^ 2 = 2 → σ y = -y := by
  have hc : m.Coprime 8 := by
    rw [show 8 = 2 ^ 3 by decide]
    exact (Nat.coprime_two_right.mpr hm).pow_right _
  let a := ((ZMod.isUnit_iff_coprime 3 8).mpr (by decide)).unit
  obtain ⟨σ,d,hf,hσ,hd⟩ := common_action hc a
  have hd' : (d : ZMod 8) = 3 := hd
  refine ⟨σ,hf,fun y hy => transfer_neg (x := y₂) ?_ (hy.trans sq_two.symm)⟩
  have ha : ph (3 : ZMod 8) = -ph (7 : ZMod 8) := ph_sign (4 : ZMod 8) (by decide) (by decide) 7
  have hb : ph (5 : ZMod 8) = -ph (1 : ZMod 8) := ph_sign (4 : ZMod 8) (by decide) (by decide) 1
  rw [y₂,map_add,hσ 1,hσ 7,hd', one_mul, show (7 : ZMod 8) * 3 = 5 by decide,ha,hb]
  ring

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
