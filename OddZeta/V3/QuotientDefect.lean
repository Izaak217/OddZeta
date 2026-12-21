module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientChannels
public import OddZeta.V3.QuotientShort
public import OddZeta.V3.QuotientMoments
public import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientDefect · v3.0.0

At width R each of the two possible signs of the harmonic term
has a nontrivial kernel in the product of the two quotient rings.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window.Origins

open Polynomial Finset

open Obstruction

variable {s n h : ℕ} {H U T : ℂ[X]} {γ : ℂ}

/-- Vanishing of all rows at origin zero with a specified harmonic term. -/
def Tests (H U T : ℂ[X]) (γ : ℂ) (s n h : ℕ) (P Q : ℂ[X]) : Prop :=
  ∀ j : Fin n, residualLinear (circle ℂ s) (j.val*h) (U*P) +
    γ * moment 2 1 0 (-1) P + residualLinear H (j.val*h) (T*Q) = 0

/-- Measurement of two reduced numerators at the prescribed width. -/
def rows (H U T : ℂ[X]) (γ : ℂ) (s n h : ℕ) :
    degreeLT ℂ (circle ℂ s).natDegree × degreeLT ℂ H.natDegree →ₗ[ℂ] (Fin n → ℂ) where
  toFun p j := residualLinear (circle ℂ s) (j.val*h) (U*p.1.val) +
    γ * moment 2 1 0 (-1) p.1.val + residualLinear H (j.val*h) (T*p.2.val)
  map_add' p q := by
    ext j
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, Pi.add_apply,
      mul_add, map_add]
    ring
  map_smul' a p := by
    ext j
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower,
      Pi.smul_apply, mul_smul_comm, map_smul, smul_eq_mul, RingHom.id_apply]
    ring

/-- A reduced multiple of a monic polynomial vanishes. -/
theorem reduced_zero (hH : H.Monic) (p : degreeLT ℂ H.natDegree) (hp : H ∣ p.val) :
    p = 0 := by
  have he := (modByMonic_eq_zero_iff_dvd hH).mpr hp
  rw [(modByMonic_eq_self_iff hH).mpr (by
    rw [degree_eq_natDegree hH.ne_zero]
    exact mem_degreeLT.mp p.property)] at he
  exact Subtype.ext he

/-- A width below the full quotient dimension leaves a nonzero class
in the joint kernel for every harmonic weight. -/
theorem defect (hH : H.Monic) (hn : n < 2*s + H.natDegree)
    (U T : ℂ[X]) (γ : ℂ) (h : ℕ) :
    ∃ P Q, ¬(circle ℂ s ∣ P ∧ H ∣ Q) ∧ Tests H U T γ s n h P Q := by
  let : FiniteDimensional ℂ (degreeLT ℂ (circle ℂ s).natDegree) :=
    Module.Finite.equiv (degreeLTEquiv ℂ _).symm
  let : FiniteDimensional ℂ (degreeLT ℂ H.natDegree) :=
    Module.Finite.equiv (degreeLTEquiv ℂ _).symm
  by_contra he
  have hinj : Function.Injective (rows H U T γ s n h) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    have hd : circle ℂ s ∣ p.1.val ∧ H ∣ p.2.val :=
      Classical.byContradiction fun hd => he ⟨p.1.val, p.2.val, hd, fun j => congrFun hp j⟩
    exact Prod.ext (reduced_zero (circle_monic _) p.1 hd.1) (reduced_zero hH p.2 hd.2)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_prod, (degreeLTEquiv ℂ _).finrank_eq, (degreeLTEquiv ℂ _).finrank_eq,
    Module.finrank_pi, Module.finrank_pi, Module.finrank_pi, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin, circle_degree] at hle
  exact hn.not_ge hle


end OddZeta.V3.Quotient.Window.Origins

#lint+ docBlameThm
