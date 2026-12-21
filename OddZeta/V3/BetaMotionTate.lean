module

import Batteries.Tactic.Lint
public import OddZeta.V3.EllipticDivision
public import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-! # Division coordinates in arbitrary compact dimension · v3.0.0

A geometric point group and its finite-level torsion markings are
kept separate from the split coefficient field. We work with all
fixed points of the arithmetic group, including torsion. Vanishing
of a finite combination modulo a coboundary will be tested by an
actual fixed division point at every level.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta

open Finset
open Elliptic (rationalPoints residue)

variable {Γ R J : Type} [Group Γ] [Fintype R]

/-- The marked arithmetic module of a compact abelian factor, before
passing to a coefficient field that splits its endomorphisms. -/
structure TateModule (Γ R : Type) [Group Γ] [Fintype R] where
  /-- Geometric points of the factor. -/
  A : Type
  /-- Their additive group law. -/
  [group : AddCommGroup A]
  /-- Galois action. -/
  τ : Γ →* (A ≃ₗ[ℤ] A)
  /-- Mordell–Weil finite generation over the given field. -/
  [fg : Module.Finite ℤ (rationalPoints τ)]
  /-- Action on integral Tate coordinates. -/
  lattice : Γ → (R → ℤ_[2]) → R → ℤ_[2]
  /-- Matrix in rational Tate coordinates. -/
  mat : Γ → R → R → ℚ_[2]
  /-- Compatibility of integral and rational markings. -/
  rational : ∀ g v i, (lattice g v i : ℚ_[2]) = ∑ k, mat g i k * (v k : ℚ_[2])
  /-- The marked torsion at every dyadic level. -/
  torsion : ∀ a : ℕ, (R → ZMod (2^a)) →+ A
  /-- Equivariance on the actual torsion points. -/
  equiv : ∀ a g v, τ g (torsion a (fun i => PadicInt.toZModPow a (v i))) =
    torsion a (fun i => PadicInt.toZModPow a (lattice g v i))

attribute [instance] TateModule.group TateModule.fg

namespace TateModule

variable (T : TateModule Γ R)

/-- The deck displacement read as a geometric point. -/
def deck (a : ℕ) : (R → ℤ_[2]) →+ T.A :=
  (T.torsion a).comp
    { toFun := fun v i => PadicInt.toZModPow a (v i)
      map_zero' := by funext i; exact map_zero _
      map_add' := by intro x y; funext i; exact map_add _ _ _ }

/-- The displacement has order dividing the degree in a single coordinate. -/
theorem killed (a : ℕ) (v : R → ℤ_[2]) : (2^a : ℕ) • T.deck a v = 0 := by
  let y := fun i => PadicInt.toZModPow a (v i)
  change (2^a : ℕ) • T.torsion a y = 0
  rw [← map_nsmul]
  have he : (2^a : ℕ) • y = 0 := by
    funext i
    change (2^a : ℕ) • y i = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rw [he, map_zero]

/-- The action on the deck coordinates agrees with their geometric action. -/
theorem action (a : ℕ) (g : Γ) (v : R → ℤ_[2]) :
    T.τ g (T.deck a v) = T.deck a (T.lattice g v) := T.equiv a g v

/-- At level a an integral coefficient acts through its residue. -/
theorem deck_smul (a : ℕ) (d : ℤ_[2]) (v : R → ℤ_[2]) :
    T.deck a (d • v) = residue a d • T.deck a v := by
  change T.torsion a (fun i => PadicInt.toZModPow a (d * v i)) =
    residue a d • T.torsion a (fun i => PadicInt.toZModPow a (v i))
  rw [← map_nsmul]
  congr 1
  funext i
  simp [residue, nsmul_eq_mul]

/-- A marked lift of a list of rational divisors on all multiplication covers. -/
def Lifts (p : J → rationalPoints T.τ) (z : Γ → J → R → ℤ_[2]) : Prop :=
  ∀ a : ℕ, ∀ j : J, ∃ r : T.A, (2^a : ℕ) • r = (p j).val ∧
    ∀ g : Γ, T.τ g r = T.deck a (z g j) + r

variable {p : J → rationalPoints T.τ} {z : Γ → J → R → ℤ_[2]}

/-- The reduction of an integral coboundary produces a fixed division point. -/
theorem divisible [Fintype J] (hz : T.Lifts p z) (d : J → ℤ_[2]) (u : R → ℤ_[2])
    (hu : ∀ g, ∑ j, d j • z g j = T.lattice g u - u) (a : ℕ) :
    ∃ y : rationalPoints T.τ, ∑ j, residue a (d j) • p j = (2^a : ℕ) • y := by
  choose r hr he using hz a
  let w := ∑ j, residue a (d j) • r j
  have hw (g : Γ) : T.τ g w = T.deck a (T.lattice g u - u) + w := by
    rw [← hu]
    simp only [w, map_sum, map_nsmul, he, smul_add, sum_add_distrib, T.deck_smul]
  have hf : w - T.deck a u ∈ rationalPoints T.τ := by
    intro g
    rw [map_sub, hw, T.action, map_sub]
    abel
  refine ⟨⟨_,hf⟩,?_⟩
  apply Subtype.ext
  change ((rationalPoints T.τ).subtype (∑ j, residue a (d j) • p j)) =
    (2^a : ℕ) • (w - T.deck a u)
  rw [smul_sub, T.killed, sub_zero, map_sum]
  unfold w
  rw [Finset.smul_sum]
  apply sum_congr rfl
  intro j _
  rw [map_nsmul, smul_comm, hr]
  rfl

/-- Simultaneous dyadic denominator clearing of all coefficients and
the entire cobounding vector, followed by finite-level separation. -/
theorem independent [Fintype J] (hz : T.Lifts p z) (hp : LinearIndependent ℤ p)
    (b : J → ℚ_[2]) (v : R → ℚ_[2])
    (hv : ∀ g i, ∑ j, b j * (z g j i : ℚ_[2]) =
      (∑ k, T.mat g i k * v k) - v i) : b = 0 := by
  obtain ⟨m,c,hc⟩ := Character.clear_all (Sum.elim b v)
  let d := c ∘ Sum.inl
  let u := c ∘ Sum.inr
  have hd (j : J) : (d j : ℚ_[2]) = 2^m * b j := hc (.inl j)
  have hu (i : R) : (u i : ℚ_[2]) = 2^m * v i := hc (.inr i)
  have he : d = 0 := by
    apply Elliptic.divisible_zero hp d
    apply T.divisible hz d u
    intro g
    funext i
    apply PadicInt.ext
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      PadicInt.coe_sum, PadicInt.coe_sub, PadicInt.coe_mul, T.rational, hd, hu,
      mul_assoc, ← Finset.mul_sum, hv, mul_sub]
    rw [Finset.mul_sum]
    congr 1
    apply sum_congr rfl
    intro k _
    exact mul_left_comm _ _ _
  funext j
  have hj := hd j
  rw [he, Pi.zero_apply, PadicInt.coe_zero] at hj
  exact (mul_eq_zero.mp hj.symm).resolve_left (pow_ne_zero _ (by norm_num))

end TateModule
end OddZeta.V3.Beta

#lint+ docBlameThm
