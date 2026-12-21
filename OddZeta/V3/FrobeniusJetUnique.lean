module

import Batteries.Tactic.Lint
public import OddZeta.V3.FrobeniusJetCalculus
public import Mathlib.LinearAlgebra.DFinsupp

/-! # Uniqueness of the polynomial reading · v3.0.0

Distinct geometric ratios lie in independent generalized eigenspaces.
Terms with the same ratio are collected before applying this fact.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

namespace Frobenius

open Polynomial

variable {K : Type} [Field K]

namespace Jet

variable {x : ℕ → K} {p : K[X]}

/-- Combine coincident eigenvalues in a finite-support expansion. -/
theorem collect (h : Jet x p) :
    ∃ u : Kˣ →₀ K[X], x = u.sum packet ∧ p = u.sum (fun _ q => q) := by
  induction h with
  | wave a p =>
    exact ⟨Finsupp.single a p,(Finsupp.sum_single_index (packet_zero a)).symm,
      by rw [Finsupp.sum_single_index rfl]⟩
  | add _ _ ih ik =>
    obtain ⟨u,hu,he⟩ := ih
    obtain ⟨v,hv,hf⟩ := ik
    refine ⟨u+v,?_,?_⟩
    · rw [hu,hv,Finsupp.sum_add_index' packet_zero packet_add]
    · rw [he,hf,Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]

/-- A vanishing trajectory has zero polynomial reading. -/
theorem zero [CharZero K] (h : Jet x p) (hz : ∀ n, x n = 0) : p = 0 := by
  obtain ⟨u,hu,he⟩ := h.collect
  have hi : iSupIndep (fun a : Kˣ => waves (a:K)) :=
    (shift K).independent_maxGenEigenspace.comp Units.val_injective
  have hr := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hi u.support
    (fun a => packet a (u a)) (fun a _ => packet_wave a (u a)) (hu.symm.trans (funext hz))
  rw [he]
  exact Finset.sum_eq_zero (fun a ha => packet_eq_zero (hr a ha))

end Jet

end Frobenius

end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
