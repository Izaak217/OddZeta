module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchRotationDoubled
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Descending simultaneous rotations from the common radical level · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Rotation

open Finset
open scoped Classical

open ZMod Ordinary


variable {d N n : ℕ} [NeZero N] [NeZero n] {q : Nat.Primes}

/-- The power on a larger circle agrees with the designated positive branch. -/
theorem rad_level (q : Nat.Primes) (h : d * n = N) :
    rad q.val N ^ d = rad q.val n := by
  apply Subtype.ext
  change radial q.val N ^ d = radial q.val n
  have he : (radial q.val N ^ d) ^ n = radial q.val n ^ n := by
    rw [← pow_mul,h,radial_pow,radial_pow]
  unfold radial at he ⊢
  rw [← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_pow] at he
  rw [← Complex.ofReal_pow]
  exact congrArg Complex.ofReal ((pow_left_inj₀ (by positivity) (by positivity)
    (NeZero.ne n)).mp (Complex.ofReal_injective he))

/-- The same compatibility for the phase adding two in the last coordinate. -/
theorem turn_level (h : d * n = N) : ph (2 : ZMod N) ^ d = ph (2 : ZMod n) := by
  apply Subtype.ext
  change stdAddChar (2 : ZMod N) ^ d = stdAddChar (2 : ZMod n)
  rw [show (2 : ZMod N) = ((2 : ℤ) : ZMod N) by norm_num,
    show (2 : ZMod n) = ((2 : ℤ) : ZMod n) by norm_num, stdAddChar_coe, stdAddChar_coe,
    ← Complex.exp_nat_mul]
  congr 1
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  field_simp
  rw [← h,Nat.cast_mul]

/-- Fixing the prime and applying the doubled generator at a common
level gives the correct action on every dividing level. -/
theorem descend (g : Gamma) (q r : Nat.Primes) (hd : n ∣ N)
    (hg : g (rad r.val N) = ph (if r = q then (2 : ZMod N) else 0) * rad r.val N) :
    g (rad r.val n) = ph (if r = q then (2 : ZMod n) else 0) * rad r.val n := by
  obtain ⟨d,h⟩ := hd
  have he : d * n = N := (Nat.mul_comm _ _).trans h.symm
  rw [← rad_level r he,map_pow,hg,mul_pow]
  split
  · rw [turn_level he]
  · rw [phase_zero,one_pow,phase_zero]

/-- Simultaneous prime-specific rotations at all levels occurring in a finite list,
acting trivially on the abelian part. -/
theorem simultaneous (J : Finset Index) (q : Nat.Primes) :
    ∃ g : Gamma, FixAbelian g ∧ ∀ i ∈ J, g (rad i.p i.level) =
      ph (if i.prime = q then (2 : ZMod i.level) else 0) * rad i.p i.level := by
  let N := ∏ i ∈ J, i.level
  let : NeZero N := ⟨prod_ne_zero_iff.mpr (fun i _ ↦ NeZero.ne i.level)⟩
  let S := J.image Index.prime
  let x (i : S) : ZMod N := if i.val = q then 1 else 0
  obtain ⟨g,hg,hx⟩ := independent (p := fun i : S ↦ i.val) Subtype.val_injective x
  refine ⟨g,hg,fun i hi ↦ ?_⟩
  have hd : i.level ∣ N := dvd_prod_of_mem _ hi
  let r : S := ⟨i.prime,mem_image_of_mem _ hi⟩
  apply descend g q i.prime hd
  have hr := hx r
  rw [Pi.add_apply] at hr
  have h : x r + x r = if i.prime = q then (2 : ZMod N) else 0 := by
    change (if i.prime = q then (1 : ZMod N) else 0) + (if i.prime = q then 1 else 0) = _
    split <;> norm_num
  rw [h] at hr
  exact hr

end OddZeta.V3.Lerch.Rotation
end

#lint+ docBlameThm
