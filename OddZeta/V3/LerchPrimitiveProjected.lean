module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveOriginal
public import OddZeta.V3.LerchPrimitiveBand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Prime conductor coefficient equations and the missing constant term · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {N M Q m : ℕ} [NeZero N] [NeZero Q] [NeZero m] {I : Type} [Fintype I]

/-- Projection to a shift at an individual unit records exactly the
corresponding column of primitive Fourier coefficients. -/
theorem projected (hQ : Q = N * M) (x : I → Index) (c : I → ℂ)
    (hl : ∀ i, (x i).level = N) (h : ℕ) (hh : 0 < h) (hhN : h ≤ N)
    (b : ZMod Q) (j : ZMod m) (hj : IsUnit j) (hb' : label N b = stdAddChar j) :
    (N : ℂ) * (∑ i : {i // (x i).f = m ∧ (x i).h = h},
      c i.val * coefficients m ((x i.val).atLevel i.property.1) j) =
      component M (total N x c) (h : ZMod N) b * stdAddChar b ^ h := by
  have ht := component_total hQ x c (h : ZMod N) b
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => (x i).f = m ∧ (x i).h = h)] at ht
  have hzero : (∑ i : {i // ¬((x i).f = m ∧ (x i).h = h)},
      c i.val * ((if (h : ZMod N) = (x i.val).h then (N : ℂ) else 0) *
        weight N (x i.val) b)) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    split
    · rename_i he
      have he' := shift_character_injective hh (x i.val).h_pos hhN
        ((x i.val).h_le.trans_eq (hl i.val)) (congrArg stdAddChar he)
      have hf : orderOf (label N b) ≠ (x i.val).f := by
        rw [hb', order_phase _ hj]
        exact fun h' => i.property ⟨h'.symm, he'.symm⟩
      rw [weight, packet_support _ _ hf, zero_mul, mul_zero, mul_zero]
    · rw [zero_mul, mul_zero]
  rw [hzero, add_zero] at ht
  rw [ht, mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp only [weight, hb', packet_phase _ i.property.1, i.property.2, ↓reduceIte]
  field_simp [phase_nonzero]

/-- Every primitive Fourier column of prime conductor has total zero.
The multiplicative character vanishes at zero. -/
theorem coeff_sum [Fact m.Prime] (χ : DirichletCharacter ℂ m) :
    (∑ j, coefficients m χ j) = 0 := by
  have ht := coefficients_eval (N := m) χ 0
  simp only [Nat.cast_zero, pow_zero, mul_one] at ht
  rw [← ht]
  exact χ.map_nonunit (by simp)

/-- Omitting the zero angle from the full additive sum yields a nonzero
answer at every frequency. -/
theorem erase_phase [Fact m.Prime] (k : ℕ) :
    (∑ j ∈ (univ : Finset (ZMod m)).erase 0, stdAddChar j ^ k) ≠ 0 := by
  have h := phase_filter m 0 k
  simp only [pow_zero, inv_one, one_mul, Nat.cast_zero] at h
  rw [← add_sum_erase _ _ (mem_univ 0), AddChar.map_zero_eq_one, one_pow] at h
  intro he
  rw [he, add_zero] at h
  split at h
  · have ht : 1 = m := by exact_mod_cast h
    exact (Fact.out : m.Prime).ne_one ht.symm
  · exact one_ne_zero h

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
