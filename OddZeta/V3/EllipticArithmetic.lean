module

import Batteries.Tactic.Lint
public import OddZeta.V3.EllipticDivision
public import OddZeta.V3.EllipticDensity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-! # Rational Kummer independence and simultaneous motions · v3.0.0

Clear the coefficients and the cobounding vector by the same dyadic
power. Arithmetic relations can then be tested on the actual division
points. Independent changes of the marked path lifts by coboundaries
are permitted on each curve.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Elliptic

open Finset

variable {Γ I D : Type} [Group Γ]

/-- Simultaneously clear the row of coefficients and the cobounding vector. -/
theorem clear_vector [Fintype D] (b : D → ℚ_[2]) (v : V ℚ_[2]) :
    ∃ a : ℚ_[2], a ≠ 0 ∧ ∃ d : D → ℤ_[2], ∃ u : V ℤ_[2],
      (∀ j, (d j : ℚ_[2]) = a * b j) ∧ includeV u = a • v := by
  let f : D ⊕ Bool → ℚ_[2] := Sum.elim b (fun j => if j then v.1 else v.2)
  obtain ⟨m,c,hc⟩ := Character.clear_all f
  refine ⟨2^m,pow_ne_zero _ (by norm_num),c ∘ Sum.inl,
    (c (.inr true),c (.inr false)),fun j => hc (.inl j),?_⟩
  exact Prod.ext (hc (.inr true)) (hc (.inr false))

namespace TatePlane

variable {ρ : Γ →* (V ℚ_[2] ≃ₗ[ℚ_[2]] V ℚ_[2])} (T : TatePlane ρ)
    {p : D → rationalPoints T.τ} {z : Γ → D → V ℤ_[2]}

/-- The rational Kummer map on the independent points has independent
cohomology classes, by the finite-level calculation over the fixed group. -/
theorem independent [Fintype D] (hz : T.Lifts p z) (hp : LinearIndependent ℤ p)
    (b : D → ℚ_[2]) (v : V ℚ_[2])
    (hv : ∀ g, ∑ j, b j • includeV (z g j) = ρ g v - v) : b = 0 := by
  obtain ⟨a,ha,d,u,hd,hu⟩ := clear_vector b v
  have he : d = 0 := by
    apply T.integral_independent hz hp d u
    intro g
    apply includeV_injective
    simp only [map_sum, includeV_smul, hd, mul_smul, ← Finset.smul_sum, hv, map_sub,
      T.rational, hu, map_smul, smul_sub]
  funext j
  have hj := hd j
  rw [he, Pi.zero_apply, PadicInt.coe_zero] at hj
  exact (mul_eq_zero.mp hj.symm).resolve_left ha

end TatePlane

/-- Arithmetic markings for the points on a single curve.
Changing a rational lift adds the displayed coboundary. -/
structure Marking (ρ : Γ →* (V ℚ_[2] ≃ₗ[ℚ_[2]] V ℚ_[2]))
    (c : Γ → D → V ℚ_[2]) where
  /-- The Tate module and the Galois action on geometric points. -/
  plane : TatePlane ρ
  /-- The differences of endpoints in the rational point group. -/
  p : D → rationalPoints plane.τ
  /-- The independence assumption on those points. -/
  independent : LinearIndependent ℤ p
  /-- The integral displacements of the chosen division points. -/
  z : Γ → D → V ℤ_[2]
  /-- Finite-level comparison with the multiplication covers. -/
  lifts : plane.Lifts p z
  /-- Choice of origins in the rational vector space. -/
  offset : D → V ℚ_[2]
  /-- The marked cocycle differs from the integral lifts only by this coboundary. -/
  read : ∀ g j, c g j = includeV (z g j) + (ρ g (offset j) - offset j)

namespace Marking

variable {ρ : Γ →* (V ℚ_[2] ≃ₗ[ℚ_[2]] V ℚ_[2])}
    {c : Γ → D → V ℚ_[2]} (M : Marking ρ c)

include M in
/-- The marked path increments satisfy the crossed law. -/
theorem crossed (g h : Γ) (j : D) : c (g*h) j = c g j + ρ g (c h j) := by
  rw [M.read, M.read, M.read, M.plane.rational_crossed M.lifts,
    map_mul, mul_apply_eq_comp, map_add, map_sub]
  abel

include M in
/-- The path displacements retain the cohomological rank of the points. -/
theorem nonsplit [Fintype D] (b : D → ℚ_[2]) (v : V ℚ_[2])
    (hv : ∀ g, ∑ j, b j • c g j = ρ g v - v) : b = 0 := by
  apply M.plane.independent M.lifts M.independent b (v - ∑ j, b j • M.offset j)
  intro g
  have he := hv g
  simp only [M.read, smul_add, smul_sub, sum_add_distrib, sum_sub_distrib] at he
  rw [map_sub, map_sum]
  simp only [map_smul]
  rw [eq_sub_of_add_eq he]
  abel

end Marking

variable {J : I → Type} {ρ : Action Γ ℚ_[2] I} {c : Γ → Block ℚ_[2] J}

/-- The collection of marked endpoint systems, one per non-CM factor. -/
abbrev Markings (ρ : Action Γ ℚ_[2] I) (c : Γ → Block ℚ_[2] J) :=
  ∀ i, Marking (ρ i) (fun g => c g i)

namespace Markings

variable (M : Markings ρ c)

include M in
/-- The cocycle law on the product of all marked planes. -/
theorem crossed : Crossed ρ c := fun g h i j => (M i).crossed g h j

variable [∀ i, Fintype (J i)]

include M in
/-- The arithmetic hypothesis of the Sah argument follows from marked division points. -/
theorem independent : KummerIndependent ρ c := fun i b v h => (M i).nonsplit b v h

include M in
/-- Full translation span and independent special-linear motions over
a common solvable base, after any finite-index restriction. -/
theorem motions [Fintype I] (ho : OpenImage ρ) {S : Type} [Group S]
    [Group.IsSolvable S] (σ : Γ →* S) (H : Subgroup Γ) (hh : H.index ≠ 0) :
    Elementary ρ (σ.ker ⊓ H) ∧ translations ρ c (σ.ker ⊓ H) = ⊤ :=
  Elliptic.motions M.crossed ho M.independent σ H hh

end Markings

end OddZeta.V3.Elliptic

#lint+ docBlameThm
