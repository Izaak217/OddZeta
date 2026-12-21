module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDampingProjectionWeights
public import OddZeta.V3.LerchDampingFibers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Collapsing the kernel while preserving each nonzero label · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Damping

open Finset
open scoped Classical

open ZMod

variable {N e M Q T h : ℕ} [NeZero N] [NeZero e] [NeZero Q] [NeZero T] [NeZero h]
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The exact character order of an additive frequency. -/
def frequencyOrder (s : ZMod N) : ℕ := orderOf (stdAddChar s)

/-- The exact order divides the original rotation level. -/
theorem frequency_dvd (s : ZMod N) : frequencyOrder s ∣ N :=
  orderOf_dvd_of_pow_eq_one (phase_pow_period s)

/-- The exact order is positive, including frequency zero where it is one. -/
theorem frequency_pos (s : ZMod N) : 0 < frequencyOrder s :=
  Nat.pos_of_dvd_of_pos (frequency_dvd s) (NeZero.pos N)

/-- At the exact order the character becomes faithful. -/
theorem faithful_character (s : ZMod N) (he : e = frequencyOrder s) :
    ∃ χ : AddChar (ZMod e) ℂ, Function.Injective χ ∧ χ 1 = stdAddChar s := by
  have hp : IsPrimitiveRoot (stdAddChar s) e := by rw [he]; exact IsPrimitiveRoot.orderOf _
  refine ⟨AddChar.zmodChar e hp.pow_eq_one, ?_, ?_⟩
  · intro i j hij
    exact ZMod.val_injective e (hp.pow_inj i.val_lt j.val_lt hij)
  · simpa only [Nat.cast_one, pow_one] using AddChar.zmodChar_apply' hp.pow_eq_one 1

omit [NeZero Q] [NeZero T] [NeZero e] in
/-- The step T = eM belongs to the kernel of the rotation character. -/
theorem kernel_period (hT : T = e * M) (s : ZMod N) (he : e = frequencyOrder s)
    (w : ZMod Q → ℂ) (hc : ∀ b, w (b + (M : ZMod Q)) = (stdAddChar s)⁻¹ * w b)
    (b : ZMod Q) : w (b + T) = w b := by
  have ht (n : ℕ) : w (b + (n : ZMod Q) * M) = ((stdAddChar s)⁻¹) ^ n * w b := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hc, ih, pow_succ', mul_assoc]
  rw [hT, Nat.cast_mul, ht, inv_pow, he, frequencyOrder, pow_orderOf_eq_one, inv_one, one_mul]

omit [NeZero Q] [NeZero T] [NeZero h] in
/-- A kernel-invariant array takes the same value at every lift over j. -/
theorem fiber_weight (w : ZMod Q → ℂ) (hp : ∀ b, w (b + (T : ZMod Q)) = w b)
    (j : ZMod T) (k : ZMod h) : w (fiberPoint Q j k) = w (j.val : ZMod Q) := by
  have ht (n : ℕ) : w ((j.val : ZMod Q) + (T : ZMod Q) * n) = w (j.val : ZMod Q) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, hp, ih]
  exact ht k.val

/-- The compressed weight array. -/
def compress (T : ℕ) (w : ZMod Q → ℂ) (j : ZMod T) : ℂ := w (j.val : ZMod Q)

/-- Any chosen lift may be used to evaluate the compressed coefficient. -/
theorem compress_eq (hQ : Q = h * T) (w : ZMod Q → ℂ)
    (hp : ∀ b, w (b + (T : ZMod Q)) = w b)
    (j : ZMod T) (b : ZMod Q) (hb : stdAddChar b ^ h = stdAddChar j) :
    compress T w j = w b := by
  have hl : label h b = label h (j.val : ZMod Q) :=
    hb.trans (phase_section hQ j).symm
  obtain ⟨k, rfl⟩ := (same_label hQ _ _).mp hl
  exact (fiber_weight w hp j k).symm

omit [NeZero e] in
/-- The eigenarray relation passes to the smaller group, with the same
eigenvalue and now a faithful character. -/
theorem compress_shift (hQ : Q = h * T) (hT : T = e * M) (s : ZMod N)
    (he : e = frequencyOrder s) (w : ZMod Q → ℂ)
    (hc : ∀ b, w (b + (M : ZMod Q)) = (stdAddChar s)⁻¹ * w b) (j : ZMod T) :
    compress T w (j + M) = (stdAddChar s)⁻¹ * compress T w j := by
  have hp := kernel_period hT s he w hc
  have hm : stdAddChar (M : ZMod Q) ^ h = stdAddChar (M : ZMod T) := by
    have hq := hQ.trans (Nat.mul_comm _ _)
    subst hq
    exact Character.Distribution.phase_raise T h M
  rw [compress_eq hQ w hp _ ((j.val : ZMod Q) + M) (by
    rw [AddChar.map_add_eq_mul, mul_pow, phase_section hQ, hm,
      AddChar.map_add_eq_mul]), hc, compress]

omit [NeZero e] [NeZero N] in
/-- Summing on the fibers gives exactly the compressed bracket relation with
the h-th power of the original radical. -/
theorem compress_relation (hQ : Q = h * T) {v : ℂ → V} (hv : IsBracket v)
    {t : ℂ} (ht : Radical t) (ha : t ∈ algebraicClosure ℚ ℂ) (w : ZMod Q → ℂ)
    (hp : ∀ b, w (b + (T : ZMod Q)) = w b) :
    (∑ b, w b • v (1 - t * stdAddChar b)) =
      ∑ j : ZMod T, compress T w j • v (1 - t ^ h * stdAddChar j) := by
  rw [fiber_sum hQ]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [fiber_weight w hp, ← Finset.smul_sum, fiber_bracket hQ hv ht ha, compress]

omit [NeZero N] [NeZero e] [NeZero h] in
/-- Label order is unchanged by the collapse of a kernel of order h. -/
theorem compress_order (hN : N = e * h) (b : ZMod Q) (j : ZMod T)
    (hb : stdAddChar b ^ h = stdAddChar j) : labelOrder e j = labelOrder N b := by
  rw [labelOrder, labelOrder, label, label, ← hb, ← pow_mul, Nat.mul_comm h, ← hN]


end OddZeta.V3.Lerch.Damping
end

#lint+ docBlameThm
