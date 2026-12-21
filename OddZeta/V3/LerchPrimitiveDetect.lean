module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitivePacket
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Detecting every shift and conductor in the common phase expansion · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {m N M Q : ℕ} [NeZero m] [NeZero N] [NeZero Q] {I : Type} [Fintype I]

omit [NeZero m] in
/-- The integer shift, transported character and fixed prime, weight and level
determine the entire index. -/
theorem index_ext (i j : Index) (hp : i.prime = j.prime) (hk : i.k = j.k)
    (hl : i.level = j.level) (hh : i.h = j.h) (hu : i.f = m) (hv : j.f = m)
    (he : i.atLevel hu = j.atLevel hv) : i = j := by
  have ha : i.a = j.a := by
    apply (Rat.cast_inj (α := ℝ)).mp
    rw [i.shift_eq, j.shift_eq, hh, hl]
  have hn : i.p = j.p := congrArg Subtype.val hp
  clear hp hl hh
  rcases i with ⟨pi, ki, ai, fi, χi, _, _, _, _, _, _⟩
  rcases j with ⟨pj, kj, aj, fj, χj, _, _, _, _, _, _⟩
  change pi = pj at hn
  change ki = kj at hk
  change ai = aj at ha
  change fi = m at hu
  change fj = m at hv
  subst pj kj aj fi fj
  change χi = χj at he
  subst χj
  rfl

/-- Fourier projection recovers the individual shift coefficient exactly. -/
theorem component_weight (hQ : Q = N * M) (i : Index) (s : ZMod N) (b : ZMod Q) :
    component M (weight N i) s b =
      (if s = (i.h : ZMod N) then (N : ℂ) else 0) * weight N i b := by
  conv_rhs => rw [weight_sum, mul_sum]
  have he (j : ZMod i.f) :
      (if s = (i.h : ZMod N) then (N : ℂ) else 0) *
        (coefficients i.f i.χ j * phaseWeight N i.h (stdAddChar j) b) =
      coefficients i.f i.χ j * component M (phaseWeight N i.h (stdAddChar j)) s b := by
    rw [component_row hQ, mul_left_comm]
  simp_rw [he]
  simp only [component, weight_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  ring

/-- Projection commutes with the original coefficients. -/
theorem component_total (hQ : Q = N * M) (x : I → Index) (c : I → ℂ)
    (s : ZMod N) (b : ZMod Q) :
    component M (total N x c) s b = ∑ i, c i *
      ((if s = ((x i).h : ZMod N) then (N : ℂ) else 0) * weight N (x i) b) := by
  simp_rw [← component_weight hQ]
  simp only [component, total, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

/-- Restricting to a shift and conductor and summing the corresponding
fiber recovers a Fourier equation on that exact group of units. -/
theorem recover (hQ : Q = N * M) (x : I → Index) (c : I → ℂ)
    (hl : ∀ i, (x i).level = N) (h : ℕ) (hh : 0 < h) (hhN : h ≤ N)
    (hm : m ∣ M) (hz : ∀ b : ZMod Q, labelOrder N b = m → total N x c b = 0)
    (j : ZMod m) (hj : IsUnit j) :
    (∑ i : {i // (x i).f = m ∧ (x i).h = h},
      c i.val * coefficients m ((x i.val).atLevel i.property.1) j) = 0 := by
  have hc : liftPhase N j ^ Q = 1 := by
    rw [hQ, pow_mul, liftPhase_pow]
    exact orderOf_dvd_iff_pow_eq_one.mp ((order_phase j hj).symm ▸ hm)
  obtain ⟨b, hb, _⟩ := phase_unique hc
  have hb' : label N b = stdAddChar j := by rw [label, hb, liftPhase_pow]
  have ht := component_total hQ x c (h : ZMod N) b
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => (x i).f = m ∧ (x i).h = h)] at ht
  let A : ℂ := (N : ℂ) * (stdAddChar b ^ h)⁻¹
  have hA : A ≠ 0 := mul_ne_zero (NeZero.ne _)
    (inv_ne_zero (pow_ne_zero _ (phase_nonzero b)))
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
  refine (mul_eq_zero.mp ?_).resolve_left hA
  rw [mul_sum]
  refine Eq.trans ?_ (ht.symm.trans ?_)
  · refine sum_congr rfl fun i _ => ?_
    simp only [weight, hb', packet_phase _ i.property.1, i.property.2, ↓reduceIte]
    unfold A
    ring
  · rw [component]
    refine sum_eq_zero fun u _ => ?_
    have hu : label N (orbitPoint M b u) = label N b := (same_label hQ _ _).mpr ⟨u, rfl⟩
    rw [hz _ (by rw [labelOrder, hu, hb', order_phase _ hj]), mul_zero]

/-- Vanishing on all lifts of one conductor forces its complete character
block to vanish, for all shifts in the displayed interval. -/
theorem detect (hQ : Q = N * M) (x : I → Index) (c : I → ℂ)
    (hx : Function.Injective x) (hl : ∀ i, (x i).level = N) (hf : ∀ i, (x i).f ∣ M)
    {q : Nat.Primes} {k : ℕ} (hp : ∀ i, (x i).prime = q) (hk : ∀ i, (x i).k = k)
    (i : I) (hz : ∀ b : ZMod Q, labelOrder N b = (x i).f → total N x c b = 0) : c i = 0 := by
  let S := {j // (x j).f = (x i).f ∧ (x j).h = (x i).h}
  let u : S → DirichletCharacter ℂ (x i).f := fun j => (x j.val).atLevel j.property.1
  have hu : Function.Injective u := by
    intro j l he
    apply Subtype.ext
    exact hx (index_ext _ _ ((hp _).trans (hp _).symm) ((hk _).trans (hk _).symm)
      ((hl _).trans (hl _).symm) (j.property.2.trans l.property.2.symm)
      j.property.1 l.property.1 he)
  exact Boundary.primitive_detect u hu (fun j => (x j.val).primitive_level j.property.1)
    (fun j => c j.val) (recover hQ x c hl (x i).h (x i).h_pos
      ((x i).h_le.trans_eq (hl i)) (hf i) hz) ⟨i, rfl, rfl⟩


/-- Every active phase comes from a nonzero coefficient of exactly its
conductor. -/
theorem active_index (N : ℕ) (x : I → Index) (c : I → ℂ) (b : ZMod Q)
    (hb : total N x c b ≠ 0) : ∃ i, c i ≠ 0 ∧ (x i).f = labelOrder N b := by
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero hb
  refine ⟨i, left_ne_zero_of_mul hi, ?_⟩
  by_contra h
  apply hi
  rw [weight, packet_support _ _ (Ne.symm h), zero_mul, mul_zero]

/-- The exact set of supported phase orders is the set of active conductors. -/
theorem supported (hQ : Q = N * M) (x : I → Index) (c : I → ℂ)
    (hx : Function.Injective x) (hl : ∀ i, (x i).level = N) (hf : ∀ i, (x i).f ∣ M)
    {q : Nat.Primes} {k : ℕ} (hp : ∀ i, (x i).prime = q) (hk : ∀ i, (x i).k = k) :
    orders N (total N x c : ZMod Q → ℂ) =
      (univ.filter (fun i => c i ≠ 0)).image (fun i => (x i).f) := by
  ext m
  rw [mem_orders, mem_image]
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨i, hi, he⟩ := active_index N x c b hb
    exact ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩, he⟩
  · rintro ⟨i, hi, rfl⟩
    by_contra! hn
    exact (mem_filter.mp hi).2 (detect hQ x c hx hl hf hp hk i fun b he =>
      by_contra fun hb => hn b hb he)


end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
