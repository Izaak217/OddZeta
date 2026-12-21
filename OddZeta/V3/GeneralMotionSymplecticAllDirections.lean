module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticDyadicMark
public import OddZeta.V3.GeneralMotionSymplecticSlides
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # All rank-one directions from lattice directions · v3.0.0

Each linear functional vanishing on the prescribed subspace cuts out
a quadratic polynomial in the direction. The spanning additive lattice
is polynomially dense.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open Compact (Sp T slide slide_apply slide_mem)

variable {W : Type} [AddCommGroup W] [Module ℚ_[2] W]
    {B₀ : Form ℚ_[2] W} {Λ : Set W}

variable {K V : Type} [Field K] [Algebra ℚ_[2] K] [AddCommGroup V] [Module K V]
    {P : Form K V}

variable {Γ : Type} [Group Γ] {Φ : Γ →* (W ≃ₗ[ℚ_[2]] W)} {H : Subgroup Γ}
    {ρ : H →* End K V}

open GeneralMotion (Regular PolynomialMap)

namespace DyadicMark

variable [CharZero K] (M : DyadicMark B₀ Λ Φ P ρ)

/-- Scalar regular functions vanishing on the marked integral lattice
vanish on the entire extended vector space. -/
theorem dense (B : Polarized B₀ Λ) {f : V → K} (hf : Regular f)
    (hz : ∀ x ∈ Λ, f (M.vec x) = 0) (v : V) : f v = 0 := by
  have hv : v ∈ Submodule.span K (M.vec '' Λ) := by
    rw [M.spans]
    exact Submodule.mem_top
  refine Elliptic.LineTest.span (S := M.vec '' Λ) ⟨0,B.zero,map_zero M.vec⟩ ?_
    hv (line_test hf) ?_
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact ⟨x+y,B.add hx hy,map_add M.vec x y⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact hz x hx

/-- A subspace containing the rank-one directions from the lattice
contains every rank-one symplectic direction. -/
theorem all_directions [FiniteDimensional K V] (B : Polarized B₀ Λ)
    (S : Submodule K (End K V)) (hs : ∀ x ∈ Λ, T P (M.vec x) ∈ S) (v : V) :
    T P v ∈ S := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S _).mp
  intro f hf
  let L : V →ₗ[K] V →ₗ[K] End K V := LinearMap.smulRightₗ.comp P.ψ
  have hl := PolynomialMap.linear (LinearMap.id (R := K) (M := V))
  have ht : PolynomialMap K (fun x => T P x) := hl.pair hl L
  exact M.dense B (ht f) (fun x hx => (Submodule.mem_dualAnnihilator f).mp hf _ (hs x hx)) v

end DyadicMark
end OddZeta.V3.Symplectic

#lint+ docBlameThm
