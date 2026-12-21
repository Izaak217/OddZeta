module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDampingOrbitPlace
public import OddZeta.V3.LerchSymbols
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Distribution over the kernel of a rotation character · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Damping

open Finset
open scoped Classical

open ZMod

variable {Q T h : ℕ} [NeZero Q] [NeZero T] [NeZero h]
variable {V : Type*} [AddCommGroup V]

/-- The h lifts over the j-th phase of the reduced level T. -/
def fiberPoint (Q : ℕ) (j : ZMod T) (k : ZMod h) : ZMod Q :=
  orbitPoint T (j.val : ZMod Q) k

/-- The lift with phase index j.val has prescribed h-th power. -/
theorem phase_section (hQ : Q = h * T) (j : ZMod T) :
    stdAddChar (j.val : ZMod Q) ^ h = stdAddChar j := by
  rw [Nat.mul_comm] at hQ
  subst Q
  rw [Character.Distribution.phase_raise, ZMod.natCast_zmod_val]

/-- All lifts over a phase have the prescribed h-th power. -/
theorem fiber_phase (hQ : Q = h * T) (j : ZMod T) (k : ZMod h) :
    stdAddChar (fiberPoint Q j k) ^ h = stdAddChar j := by
  rw [fiberPoint, orbit_phase hQ, mul_pow, phase_pow_period, mul_one, phase_section hQ]

/-- These fibers exhaust the original phase group without repetitions. -/
theorem fiber_bijective (hQ : Q = h * T) :
    Function.Bijective (fun p : ZMod T × ZMod h => fiberPoint Q p.1 p.2) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, hQ, Nat.mul_comm]⟩
  rintro ⟨i, j⟩ ⟨i', j'⟩ he
  have he' : fiberPoint Q i j = fiberPoint Q i' j' := he
  have hi : i = i' := by
    apply injective_stdAddChar
    rw [← fiber_phase hQ i j, he', fiber_phase hQ]
  subst i'
  exact Prod.ext rfl (orbit_injective hQ (i.val : ZMod Q) he')

/-- Write a sum over all old labels as a sum over the smaller phase group
and the h lifts at each label. -/
theorem fiber_sum (hQ : Q = h * T) (f : ZMod Q → V) :
    (∑ b, f b) = ∑ j : ZMod T, ∑ k : ZMod h, f (fiberPoint Q j k) := by
  rw [← Fintype.sum_bijective _ (fiber_bijective hQ)
    (fun p : ZMod T × ZMod h => f (fiberPoint Q p.1 p.2)) f (fun _ => rfl),
    Fintype.sum_prod_type]

/-- The bracket of a product of nonzero algebraic numbers is their sum. -/
theorem bracket_prod {v : ℂ → V} (hv : IsBracket v) {I : Type*}
    (s : Finset I) (f : I → ℂ)
    (ha : ∀ i ∈ s, f i ∈ algebraicClosure ℚ ℂ) (hn : ∀ i ∈ s, f i ≠ 0) :
    v (∏ i ∈ s, f i) = ∑ i ∈ s, v (f i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, sum_empty, hv.one]
  | @insert i s hi ih =>
    have ha' (j) (hj : j ∈ s) := ha j (mem_insert_of_mem hj)
    have hn' (j) (hj : j ∈ s) := hn j (mem_insert_of_mem hj)
    rw [prod_insert hi, sum_insert hi,
      hv (ha i (mem_insert_self _ _)) (prod_mem ha') (hn i (mem_insert_self _ _))
        (prod_ne_zero_iff.mpr hn'), ih ha' hn']

/-- Summation of the brackets on one fiber is precisely the bracket of
the collapsed complementary argument. -/
theorem fiber_bracket (hQ : Q = h * T) {v : ℂ → V} (hv : IsBracket v) {t : ℂ}
    (ht : Radical t) (ha : t ∈ algebraicClosure ℚ ℂ) (j : ZMod T) :
    (∑ k : ZMod h, v (1 - t * stdAddChar (fiberPoint Q j k))) =
      v (1 - t ^ h * stdAddChar j) := by
  have he (k : ZMod h) : t * stdAddChar (fiberPoint Q j k) =
      (t * stdAddChar (j.val : ZMod Q)) * stdAddChar k := by
    rw [fiberPoint, orbit_phase hQ, mul_assoc]
  rw [← bracket_prod hv univ (fun k : ZMod h => 1 - t * stdAddChar (fiberPoint Q j k))
    (fun k _ => sub_mem (one_mem _) (mul_mem ha (phase_mem _)))
    (fun k _ => sub_ne_zero.mpr (ht.mul_ne (NeZero.pos Q) (phase_pow_period _)).symm)]
  simp_rw [he]
  rw [Character.Distribution.complement_prod h (mul_ne_zero ht.1 (phase_nonzero _)),
    mul_pow, phase_section hQ]


end OddZeta.V3.Lerch.Damping
end

#lint+ docBlameThm
