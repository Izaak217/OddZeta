module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreQuinticFrobenius
public import Mathlib.FieldTheory.AbelRuffini
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.RingTheory.Polynomial.Selmer
import Mathlib.Tactic.NormNum

/-! # OddZeta.V3.LegendreQuinticGalois · v3.0.4

The Galois group of X^5 − X − 1 realizes the full symmetric group on
its five roots. Consequently none of the roots is solvable by radicals.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Quintic

open Polynomial Equiv

/-- The exact polynomial used in the strict example. -/
def poly : ℚ[X] := X^5 - X - 1

/-- Selmer irreducibility for the quintic. -/
theorem irreducible : Irreducible poly :=
  X_pow_sub_X_sub_one_irreducible_rat (by decide : 5 ≠ 1)

/-- Degree of the Selmer quintic. -/
theorem degree_five : poly.natDegree = 5 := by
  rw [poly, natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow_sub_X (by decide)]
  rw [natDegree_X_pow_sub_X (by decide)]
  simp

/-- There are five distinct roots in the splitting field. -/
theorem card_roots : Fintype.card (poly.rootSet poly.SplittingField) = 5 := by
  rw [card_rootSet_eq_natDegree irreducible.separable (SplittingField.splits poly), degree_five]

private theorem bijective_of_swap {G T : Type*} [Group G] [Fintype T] [DecidableEq T]
    (hc : Fintype.card T = 5) (hd : 5 ∣ Nat.card G)
    (ρ : G →* Perm T) (hi : Function.Injective ρ)
    (hs : ∃ σ, (ρ σ).IsSwap) : Function.Bijective ρ := by
  classical
  obtain ⟨σ, hσ⟩ := hs
  refine ⟨hi, MonoidHom.range_eq_top.mp ?_⟩
  refine Perm.subgroup_eq_top_of_swap_mem (by rw [hc]; decide) ?_
    (show ρ σ ∈ ρ.range from ⟨σ, rfl⟩) hσ
  rw [hc, ← Nat.card_eq_fintype_card, ← Nat.card_congr (MonoidHom.ofInjective hi).toEquiv]
  exact hd

/-- Every permutation of the five roots is induced by a unique automorphism
of the splitting field. -/
theorem full_symmetric :
    ∃ ρ : poly.Gal →* Perm (poly.rootSet poly.SplittingField), Function.Bijective ρ := by
  classical
  let K := poly.SplittingField
  have : NumberField K := NumberField.of_module_finite ℚ K
  have : IsGalois ℚ K := IsGalois.of_separable_splitting_field irreducible.separable
  have : Fact (poly.map (algebraMap ℚ K)).Splits := ⟨SplittingField.splits poly⟩
  let ρ := Gal.galActionHom poly K
  have hd := Gal.prime_degree_dvd_card irreducible (by rw [degree_five]; decide)
  rw [degree_five] at hd
  refine ⟨ρ, bijective_of_swap card_roots hd ρ (Gal.galActionHom_injective poly K) ?_⟩
  have hp (i : poly.rootSet K) : (i.val)^5 - i.val - 1 = 0 := by
    simpa [poly] using (mem_rootSet.mp i.property).2
  obtain ⟨σ, hσ⟩ := exists_swap card_roots Subtype.val Subtype.val_injective hp
    (ρ.comp (Gal.restrict poly K)) (Gal.galActionHom_restrict poly K)
  exact ⟨Gal.restrict poly K σ, hσ⟩

/-- The Galois group is not solvable. -/
theorem gal_not_solvable : ¬ Group.IsSolvable poly.Gal := by
  intro h
  obtain ⟨ρ, hρ⟩ := full_symmetric
  apply Perm.not_isSolvable (poly.rootSet poly.SplittingField)
    (by rw [Cardinal.mk_fintype, card_roots]; simp)
  exact Group.isSolvable_of_surjective hρ.2

/-- The Abel–Ruffini implication excludes every root of this quintic
from the radical closure of the rationals. -/
theorem not_radical {E : Type*} [Field E] [Algebra ℚ E] {x : E} (hx : x^5 - x - 1 = 0) :
    x ∉ solvableByRad ℚ E := by
  intro hr
  apply gal_not_solvable
  apply isSolvable_gal_of_irreducible hr irreducible
  simpa [poly] using hx

end OddZeta.V3.Legendre.Quintic

#lint+ docBlameThm
