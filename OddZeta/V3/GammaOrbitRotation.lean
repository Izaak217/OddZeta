module

import Batteries.Tactic.Lint
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

import Mathlib.Tactic.Convert

/-! # Rational cyclic averages and primitive characters · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GammaToric

open Finset ZMod
open scoped Classical

namespace Orbit

variable {N : ℕ} [NeZero N] {Ω : Type} {A : Subalgebra ℚ (Ω → ℂ)}

/-- All powers of the given rotation belong to the rational
algebra of geometric operators, read on a diagonal basis. -/
def Rotation (A : Subalgebra ℚ (Ω → ℂ)) (r : Ω → ZMod N) : Prop :=
  ∀ t : ZMod N, (fun w => stdAddChar (t * r w)) ∈ A

variable {r s : Ω → ZMod N}

/-- A multiple of a label uses the same cyclic rotations. -/
theorem Rotation.scale (hr : Rotation A r) (c : ZMod N) :
    Rotation A (fun w => c * r w) := by
  intro t
  simp_rw [← mul_assoc]
  exact hr _

/-- Comparing two labels uses the inverse of the second rotation. -/
theorem Rotation.diff (hr : Rotation A r) (hs : Rotation A s) :
    Rotation A (fun w => r w - s w) := by
  intro t
  have h := A.mul_mem (hr t) (hs (-t))
  convert h using 1
  funext w
  simp only [Pi.mul_apply,neg_mul,← AddChar.map_add_eq_mul,sub_eq_add_neg,mul_add,mul_neg]

/-- The zero eigenspace uses an average with rational coefficients. -/
theorem Rotation.zero (hr : Rotation A r) :
    (fun w => if r w = 0 then (1 : ℂ) else 0) ∈ A := by
  have h : (∑ t : ZMod N, fun w => stdAddChar (t * r w)) ∈ A :=
    A.sum_mem (fun t _ => hr t)
  have k := A.smul_mem h (N : ℚ)⁻¹
  convert k using 1
  funext w
  rw [Pi.smul_apply,Finset.sum_apply,AddChar.sum_mulShift _ (isPrimitive_stdAddChar _),ZMod.card]
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp only [Rat.smul_def,Rat.cast_inv,Rat.cast_natCast]
  split <;> simp [hn]

/-- The complementary idempotent is also rational. -/
theorem Rotation.nonzero (hr : Rotation A r) :
    (fun w => if r w ≠ 0 then (1 : ℂ) else 0) ∈ A := by
  have h := A.sub_mem A.one_mem hr.zero
  convert h using 1
  funext w
  simp only [Pi.sub_apply,Pi.one_apply]
  split <;> simp_all only [ne_eq,ite_true,not_not,sub_zero,sub_self]

/-- Exact order N is detected without choosing a prime factorization. -/
theorem unit_iff (x : ZMod N) :
    IsUnit x ↔ ∀ c : {c : ZMod N // c ≠ 0}, c.val * x ≠ 0 := by
  constructor
  · intro h c hc
    exact c.property (h.mul_right_cancel (hc.trans (zero_mul x).symm))
  · intro h
    rw [IsUnit.isUnit_iff_mulRight_bijective]
    apply Finite.injective_iff_bijective.mp
    intro a b e
    change a*x = b*x at e
    by_contra hn
    exact h ⟨a-b,sub_ne_zero.mpr hn⟩ (by change (a-b)*x = 0; rw [sub_mul,e,sub_self])

/-- A rational projection onto the primitive labels. -/
theorem Rotation.units (hr : Rotation A r) :
    (fun w => if IsUnit (r w) then (1 : ℂ) else 0) ∈ A := by
  let U := {c : ZMod N // c ≠ 0}
  have h : (∏ c : U, fun w => if c.val * r w ≠ 0 then (1 : ℂ) else 0) ∈ A :=
    A.prod_mem fun c _ => (hr.scale c.val).nonzero
  convert h using 1
  funext w
  rw [Finset.prod_apply,Fintype.prod_ite_zero,prod_const_one]
  exact ite_congr (propext (unit_iff (r w))) (fun _ => rfl) (fun _ => rfl)

end Orbit

end OddZeta.V3.GammaToric

#lint+ docBlameThm
