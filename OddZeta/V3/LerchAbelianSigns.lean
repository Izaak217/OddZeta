module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchAbelianActual
public import OddZeta.V3.LerchRotationDoubled
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Independent sign changes of prime square roots on finite lists · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Abelian

open Finset
open scoped Classical

open Primitive


open Rotation Ordinary

variable {I : Type} {p : I → Nat.Primes}

/-- Both order-two phases are rational, so every Galois action fixes them. -/
theorem fix_phase (σ : Gamma) (j : ZMod 2) : σ (ph j) = ph j := by
  rcases sq_eq_one_iff.mp (ph_pow j) with h|h
  · rw [h,map_one]
  · rw [h,map_neg,map_one]

/-- The undoubled subgroup at exponent two. Its elements need not fix the
cyclotomic field. -/
def signs (p : I → Nat.Primes) : AddSubgroup (I → ZMod 2) where
  carrier := {x | ∃ σ : Gamma, Translate p σ x}
  zero_mem' := by
    refine ⟨1,fun i ↦ ?_⟩
    rw [Pi.zero_apply,phase_zero,one_mul]
    rfl
  add_mem' := by
    rintro x y ⟨σ,hx⟩ ⟨τ,hy⟩
    refine ⟨τ*σ,fun i ↦ ?_⟩
    rw [AlgEquiv.mul_apply,hx i,map_mul,fix_phase,hy i,
      ← mul_assoc,← phase_add,Pi.add_apply]
  neg_mem' := by
    rintro x ⟨σ,hx⟩
    refine ⟨σ.symm,fun i ↦ ?_⟩
    apply σ.symm_apply_eq.mpr
    rw [map_mul,fix_phase,hx i,← mul_assoc,← phase_add,Pi.neg_apply,neg_add_cancel,
      phase_zero,one_mul]

/-- Arbitrary signs on any finite family of pairwise distinct primes. -/
theorem signs_full [Fintype I] (hp : Function.Injective p) (x : I → ZMod 2) :
    ∃ σ : Gamma, Translate p σ x := by
  have htop : signs p = ⊤ := by
    apply subgroup_full
    intro a ha
    exact separates hp a (fun σ y hy ↦ ha y ⟨σ,hy⟩)
  change x ∈ signs p
  rw [htop]
  trivial

/-- The single negative sign at a requested prime, on any given finite set. -/
theorem finite_sign (s : Finset Nat.Primes) (q : Nat.Primes) :
    ∃ σ : Gamma, ∀ p ∈ s, σ (rad p.val 2) =
      if p = q then -rad p.val 2 else rad p.val 2 := by
  let x (p : s) : ZMod 2 := if p.val = q then 1 else 0
  obtain ⟨σ,hσ⟩ := signs_full (p := fun p : s ↦ p.val) Subtype.val_injective x
  refine ⟨σ,fun p hp ↦ ?_⟩
  have ht := hσ ⟨p,hp⟩
  change σ (rad p.val 2) = ph (if p = q then (1 : ZMod 2) else 0) * rad p.val 2 at ht
  rw [ht]
  split
  · rw [show ph (1 : ZMod 2) = -1 from Subtype.ext phase_two,neg_one_mul]
  · rw [phase_zero,one_mul]

end OddZeta.V3.Lerch.Abelian
end

#lint+ docBlameThm
