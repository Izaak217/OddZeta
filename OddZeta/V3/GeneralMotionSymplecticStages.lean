module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticFlag
public import OddZeta.V3.GeneralMotionSymplecticKernels

/-! # Filtration ideals in the joint arithmetic tangent · v3.0.0

All old matrices in the arithmetic span preserve the given flag.
Inside the compact kernel, their pairwise commutators act trivially
on every grade.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open Compact (Tangent Joint Perfect)
open GeneralMotion (Regular PolynomialMap)

variable {K A G : Type} [Field K] [Ring A] [Algebra K A] [Group G]
    {σ : G →* A}

variable {g : ℕ} {ι W : Type} [AddCommGroup W] [Module K W]
    {R : ι → Smaller K σ g} {Q : A →ₐ[K] End K W}

namespace Flag

variable (F : Flag R Q)

/-- The arithmetic span preserves every term of the flag. -/
theorem preserves {a : A} (ha : a ∈ imageSpan K σ) {j : ℕ} {x : W}
    (hx : x ∈ F.level j) : Q a x ∈ F.level j :=
  span_into (Q.toLinearMap.flip x) (F.level j) (fun s => F.stable s j x hx) ha

/-- Commutators in the simultaneous compact kernel lower the flag
by at least one step, on all of the arithmetic span. -/
theorem lowers {a b : A} (ha : a ∈ imageSpan K σ) (hb : b ∈ imageSpan K σ)
    (hk : ∀ i, (R i).pr a = 0) {j : ℕ} {x : W} (hx : x ∈ F.level j) :
    Q (a*b-b*a) x ∈ F.level (j+1) := by
  rcases F.grade j with h|h
  · exact h.span ha hb hx
  · rw [map_sub,map_mul,map_mul,LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp]
    exact (F.level _).sub_mem (h.span ha hk (F.preserves hb hx))
      (F.preserves hb (h.span ha hk hx))

variable [CharZero K] [Fintype ι] {V : Type} [AddCommGroup V] [Module K V]
    {P : Form K V} {ρ : G →* End K V} {D : Joint P (jointLie P σ ρ)}

/-- The partial ideal whose old components lower the flag by n steps.
All compact projections of the old component have already vanished. -/
def stage (P : Form K V) (ρ : G →* End K V) (n : ℕ) : Submodule K (jointLie P σ ρ) where
  carrier := {z | z ∈ compactKernel R P ρ Finset.univ ∧
    ∀ j, ∀ x ∈ F.level j, Q (jointLie.old P σ ρ z) x ∈ F.level (j+n)}
  zero_mem' := by
    refine ⟨(compactKernel R P ρ Finset.univ).zero_mem,fun j x _ => ?_⟩
    rw [map_zero,map_zero,LinearMap.zero_apply]
    exact (F.level _).zero_mem
  add_mem' hz hw := by
    refine ⟨(compactKernel R P ρ Finset.univ).add_mem hz.1 hw.1,fun j x hx => ?_⟩
    rw [map_add,map_add,LinearMap.add_apply]
    exact (F.level _).add_mem (hz.2 j x hx) (hw.2 j x hx)
  smul_mem' c _ hz := by
    refine ⟨(compactKernel R P ρ Finset.univ).smul_mem c hz.1,fun j x hx => ?_⟩
    rw [map_smul,map_smul,LinearMap.smul_apply]
    exact (F.level _).smul_mem c (hz.2 j x hx)

/-- Degree zero is the full simultaneous compact kernel. -/
theorem stage_zero : F.stage P ρ 0 = compactKernel R P ρ Finset.univ := by
  exact le_antisymm (fun _ hz => hz.1) (fun z hz =>
    ⟨hz,fun _ _ hx => F.preserves (jointLie.old_mem z) hx⟩)

end Flag
end OddZeta.V3.Symplectic

#lint+ docBlameThm
