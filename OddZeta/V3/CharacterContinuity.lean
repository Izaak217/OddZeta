module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterFiniteExtension
public import OddZeta.V3.CharacterTower
import Mathlib.Tactic.FunProp

/-! # Continuous finite and integral cochains · v3.0.0

Finite cyclotomic factors and the actual radical actions are locally
constant in the Krull topology. This allows the finite comparison to
be stated directly in degree-one continuous Galois cohomology.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character

open scoped Topology
open PrimeLogs

variable {H : Subgroup Gamma}

/-- The orbit map of one algebraic number is locally constant on any subgroup. -/
theorem orbit_local (x : AlgNumbers) (g : H) : ∀ᶠ k in 𝓝 g, k.val x = g.val x := by
  have hc : Continuous (fun k : H => g.val⁻¹ * k.val) :=
    continuous_const.mul continuous_subtype_val
  have h := (stabilizer_isOpen_of_isIntegral (K := ℚ) x).preimage hc
  have hg : g ∈ (fun k : H => g.val⁻¹ * k.val) ⁻¹'
      (MulAction.stabilizer Gamma x : Set Gamma) := by
    rw [Set.mem_preimage, inv_mul_cancel]
    exact Subgroup.one_mem _
  filter_upwards [h.mem_nhds hg] with k hk
  have he : g.val.symm (k.val x) = x := hk
  exact g.val.symm_apply_eq.mp he

/-- Every finite cyclotomic coefficient is locally constant. -/
theorem cyclotomic_local (a : ℕ) (g : H) :
    ∀ᶠ k in 𝓝 g, PadicInt.toZModPow a (chi k.val).val =
      PadicInt.toZModPow a (chi g.val).val := by
  filter_upwards [orbit_local (deck a 1) g] with k hk
  rw [deck_galois, deck_galois, mul_one, mul_one, deck_eq] at hk
  exact hk

/-- Continuity of a dyadic integer-valued map checked on congruence classes. -/
theorem continuous_residues {X : Type} [TopologicalSpace X] (f : X → ℤ_[2])
    (h : ∀ a (x : X), ∀ᶠ y in 𝓝 x, PadicInt.toZModPow a (f y) = PadicInt.toZModPow a (f x)) :
    Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨a, ha⟩ := PadicInt.exists_pow_neg_lt 2 hε
  filter_upwards [h a x] with y hy
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ ha
  rwa [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
    RingHom.mem_ker, map_sub, sub_eq_zero]

/-- Every actual Kummer representative is a continuous cocycle. -/
theorem Kummer.Source.continuous {B : Type} [AddCommGroup B]
    (S : Source H B) (x : B) : Continuous (S.kappa x) := by
  apply continuous_residues
  intro a g
  filter_upwards [orbit_local (S.lift x a) g] with k hk
  rw [S.kappa_spec, S.kappa_spec, mul_left_inj' (S.lift_ne x a), deck_eq] at hk
  exact hk


end OddZeta.V3.Character

#lint+ docBlameThm

