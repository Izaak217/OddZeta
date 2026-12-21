module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchRotationAbelian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Independent doubled rotations over the full abelian part · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Rotation

open Finset
open scoped Classical

open ZMod Ordinary


variable {I : Type} {p : I → Nat.Primes} {N : ℕ} [NeZero N] {x y : I → ZMod N}
    {σ τ : Gamma}

/-- The algebraic phases respect addition. -/
theorem phase_add (a b : ZMod N) : ph (a + b) = ph a * ph b :=
  Subtype.ext (AddChar.map_add_eq_mul _ _ _)

/-- The zero algebraic phase. -/
theorem phase_zero (N : ℕ) [NeZero N] : ph (0 : ZMod N) = 1 :=
  Subtype.ext (AddChar.map_zero_eq_one _)

/-- Complex conjugation negates a phase index. -/
theorem phase_conjugate (a : ZMod N) : conjugation (ph a) = ph (-a) := by
  apply Subtype.ext
  change starRingEnd ℂ (stdAddChar a) = stdAddChar (-a)
  rw [AddChar.map_neg_eq_inv,Complex.inv_eq_conj (phase_norm a)]

/-- A positive real radical is fixed by complex conjugation. -/
theorem radial_conjugate (q : Nat.Primes) (N : ℕ) [NeZero N] :
    conjugation (rad q.val N) = rad q.val N :=
  Subtype.ext (Complex.conj_ofReal _)

/-- A commutator doubles every phase in the original Galois translate,
without disturbing the abelian part. -/
theorem Translate.doubled (h : Translate p σ x) :
    ∃ τ : Gamma, FixAbelian τ ∧ Translate p τ (x + x) := by
  let τ := σ * conjugation * (conjugation * σ)⁻¹
  have ht : FixAbelian τ := fun _ ha ↦ ha σ conjugation
  have he : τ * (conjugation * σ) = σ * conjugation := inv_mul_cancel_right _ _
  refine ⟨τ,ht,fun i ↦ ?_⟩
  have hu := congrArg (fun g : Gamma ↦ g (rad (p i).val N)) he
  simp only [AlgEquiv.mul_apply,h i,map_mul,phase_conjugate,radial_conjugate,
    ht _ (abelian_root (ph_pow _))] at hu
  calc
    _ = ph (x i) * (ph (-x i) * τ (rad (p i).val N)) := by
      rw [← mul_assoc,← phase_add,add_neg_cancel,phase_zero,one_mul]
    _ = _ := by rw [hu,← mul_assoc,← phase_add,Pi.add_apply]

/-- The phase vectors which can be doubled over the abelian part form a subgroup. -/
def rotations (p : I → Nat.Primes) (N : ℕ) [NeZero N] : AddSubgroup (I → ZMod N) where
  carrier := {x | ∃ σ : Gamma, FixAbelian σ ∧ Translate p σ (x + x)}
  zero_mem' := by
    refine ⟨1, fun _ _ ↦ rfl, fun i ↦ ?_⟩
    rw [zero_add,Pi.zero_apply,phase_zero,one_mul]
    rfl
  add_mem' := by
    rintro x y ⟨σ,hσ,hx⟩ ⟨τ,hτ,hy⟩
    refine ⟨τ * σ,fun z hz ↦ by rw [AlgEquiv.mul_apply,hσ z hz,hτ z hz],fun i ↦ ?_⟩
    rw [AlgEquiv.mul_apply,hx i,map_mul,hτ _ (abelian_root (ph_pow _)),hy i,
      ← mul_assoc,← phase_add,add_add_add_comm x y x y,Pi.add_apply (x + x)]
  neg_mem' := by
    rintro x ⟨σ,hσ,hx⟩
    refine ⟨σ.symm,fun z hz ↦ σ.symm_apply_eq.mpr (hσ z hz).symm,fun i ↦ ?_⟩
    apply σ.symm_apply_eq.mpr
    rw [map_mul,hσ _ (abelian_root (ph_pow _)),hx i,← mul_assoc,← phase_add,
      ← neg_add,Pi.neg_apply,neg_add_cancel,phase_zero,one_mul]

/-- All doubled rotation patterns are realized simultaneously for any
finite list of distinct ordinary primes. -/
theorem independent [Fintype I] (hp : Function.Injective p) (x : I → ZMod N) :
    ∃ σ : Gamma, FixAbelian σ ∧ Translate p σ (x + x) := by
  have htop : rotations p N = ⊤ := by
    apply subgroup_full
    intro a ha
    exact separates hp a (fun _ y hy ↦ ha y hy.doubled)
  change x ∈ rotations p N
  rw [htop]
  trivial

end OddZeta.V3.Lerch.Rotation
end

#lint+ docBlameThm
