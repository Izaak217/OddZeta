module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchAbelianSigns
public import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Simultaneous quadratic signs in the absolute Galois group · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Abelian

open Finset
open scoped Classical

open Primitive


open Rotation Ordinary

/-- Stabilizers of single algebraic numbers are closed for the Krull topology. -/
theorem fixes_closed (x : AlgNumbers) : IsClosed {σ : Gamma | σ x = x} := by
  let K := IntermediateField.adjoin ℚ {x}
  have he : {σ : Gamma | σ x = x} = (K.fixingSubgroup : Set Gamma) := by
    ext σ
    rw [Set.mem_ofPred_eq,SetLike.mem_coe,IntermediateField.mem_fixingSubgroup_iff]
    refine ⟨fun hs y hy ↦ ?_,fun hs ↦ hs x (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))⟩
    induction hy using IntermediateField.adjoin_induction with
    | mem z hz => rw [Set.mem_singleton_iff.mp hz,hs]
    | algebraMap z => exact σ.commutes z
    | add y z _ _ hy hz => rw [map_add,hy,hz]
    | inv y _ hy => rw [map_inv₀,hy]
    | mul y z _ _ hy hz => rw [map_mul,hy,hz]
  rw [he]
  exact InfiniteGalois.fixingSubgroup_isClosed K

/-- Each prescribed value of an automorphism on an algebraic number
defines a closed set. -/
theorem image_closed (x y : AlgNumbers) : IsClosed {σ : Gamma | σ x = y} := by
  rcases Set.eq_empty_or_nonempty {σ : Gamma | σ x = y} with h|⟨τ,hτ⟩
  · rw [h]
    exact isClosed_empty
  have he : {σ : Gamma | σ x = y} =
      (fun σ : Gamma ↦ τ.symm * σ) ⁻¹' {σ : Gamma | σ x = x} := by
    ext σ
    simp only [Set.mem_ofPred_eq,Set.mem_preimage,AlgEquiv.mul_apply,AlgEquiv.symm_apply_eq,
      show τ x = y from hτ]
  rw [he]
  exact (fixes_closed x).preimage (continuous_const.mul continuous_id)

/-- One automorphism changes the desired sign while fixing all other
prime square roots, simultaneously for the entire countable set. -/
theorem global_sign (q : Nat.Primes) :
    ∃ σ : Gamma, ∀ p : Nat.Primes, σ (rad p.val 2) =
      if p = q then -rad p.val 2 else rad p.val 2 := by
  let T (s : Finset Nat.Primes) := {σ : Gamma | ∀ p ∈ s, σ (rad p.val 2) =
    if p = q then -rad p.val 2 else rad p.val 2}
  have hc (s : Finset Nat.Primes) : IsClosed (T s) := by
    unfold T
    simp only [Set.ofPred_forall]
    exact isClosed_iInter (fun _ ↦ isClosed_iInter (fun _ ↦ image_closed _ _))
  have hd : Directed (· ⊇ ·) T := by
    intro s t
    exact ⟨s ∪ t,fun _ h p hp ↦ h p (mem_union_left _ hp),
      fun _ h p hp ↦ h p (mem_union_right _ hp)⟩
  obtain ⟨σ,hσ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed T hd
    (fun s ↦ finite_sign s q) (fun s ↦ (hc s).isCompact) hc
  exact ⟨σ,fun p ↦ Set.mem_iInter.mp hσ {p} p (mem_singleton_self p)⟩

end OddZeta.V3.Lerch.Abelian
end

#lint+ docBlameThm
