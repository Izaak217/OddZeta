module

import Batteries.Tactic.Lint
public import OddZeta.V3.EllipticMW

/-! # Division points and the integral Kummer map · v3.0.0

A marked Tate plane supplies the Galois action on all geometric
points, the reduction of its Tate lattice to torsion points, and
the compatible rational representation. A choice of a division
point over each rational point computes the cocycle at that level.
Injectivity modulo powers of two will be proved by subtracting an
actual torsion point from a sum of these chosen division points.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Elliptic

open Finset

variable {Γ J : Type} [Group Γ]

/-- The lattice in the two marked directions, included into its rational plane. -/
def includeV : V ℤ_[2] →+ V ℚ_[2] where
  toFun x := (x.1, x.2)
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

/-- No integral information is lost in this inclusion. -/
theorem includeV_injective : Function.Injective includeV := by
  intro x y h
  exact Prod.ext (PadicInt.ext (congrArg Prod.fst h)) (PadicInt.ext (congrArg Prod.snd h))

/-- Scalar multiplication passes through the lattice inclusion. -/
theorem includeV_smul (d : ℤ_[2]) (x : V ℤ_[2]) :
    includeV (d • x) = (d : ℚ_[2]) • includeV x := by
  ext <;> simp [includeV]

/-- Both coordinates reduced modulo the same dyadic power. -/
def reduceV (a : ℕ) : V ℤ_[2] →+ V (ZMod (2 ^ a)) where
  toFun x := (PadicInt.toZModPow a x.1, PadicInt.toZModPow a x.2)
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

/-- The reduced scalar acts by its natural representative on the torsion group. -/
theorem reduceV_smul (a : ℕ) (d : ℤ_[2]) (x : V ℤ_[2]) :
    reduceV a (d • x) = residue a d • reduceV a x := by
  ext <;> simp [reduceV, residue, nsmul_eq_mul]

/-- All reductions together detect equality on the lattice. -/
theorem reduceV_ext {x y : V ℤ_[2]} (h : ∀ a, reduceV a x = reduceV a y) : x = y :=
  Prod.ext (PadicInt.ext_of_toZModPow.mp fun a => congrArg Prod.fst (h a))
    (PadicInt.ext_of_toZModPow.mp fun a => congrArg Prod.snd (h a))

/-- Fixed points in the geometric group over the chosen field. -/
def rationalPoints {A : Type} [AddCommGroup A] (τ : Γ →* (A ≃ₗ[ℤ] A)) : AddSubgroup A where
  carrier := {x | ∀ g, τ g x = x}
  zero_mem' := fun _ => map_zero _
  add_mem' := fun hx hy g => (map_add _ _ _).trans (congrArg₂ (·+·) (hx g) (hy g))
  neg_mem' := fun hx g => (map_neg _ _).trans (congrArg Neg.neg (hx g))

/-- A marked Tate module and the action on geometric points.
Finite generation of the fixed subgroup is the Mordell–Weil input. -/
structure TatePlane (ρ : Γ →* (V ℚ_[2] ≃ₗ[ℚ_[2]] V ℚ_[2])) where
  /-- Geometric points of the abelian group. -/
  A : Type
  /-- The group law on geometric points. -/
  [group : AddCommGroup A]
  /-- Arithmetic action on geometric points. -/
  τ : Γ →* (A ≃ₗ[ℤ] A)
  /-- Mordell–Weil finite generation of the points over this field. -/
  [fg : Module.Finite ℤ (rationalPoints τ)]
  /-- The action on the integral Tate lattice. -/
  lattice : Γ → V ℤ_[2] → V ℤ_[2]
  /-- Extending scalars gives the specified two-dimensional representation. -/
  rational : ∀ g x, includeV (lattice g x) = ρ g (includeV x)
  /-- The chosen basis at finite level. -/
  torsion : ∀ a : ℕ, V (ZMod (2 ^ a)) →+ A
  /-- Different pairs of residues give different points. -/
  faithful : ∀ a, Function.Injective (torsion a)
  /-- Equivariance of the reduction. -/
  equiv : ∀ a g x, τ g (torsion a (reduceV a x)) = torsion a (reduceV a (lattice g x))

attribute [instance] TatePlane.group TatePlane.fg

namespace TatePlane

variable {ρ : Γ →* (V ℚ_[2] ≃ₗ[ℚ_[2]] V ℚ_[2])} (T : TatePlane ρ)

/-- Integral coordinates read as an actual torsion point. -/
def deck (a : ℕ) : V ℤ_[2] →+ T.A := (T.torsion a).comp (reduceV a)

/-- Its order divides the level. -/
theorem deck_killed (a : ℕ) (x : V ℤ_[2]) : (2 ^ a : ℕ) • T.deck a x = 0 := by
  change (2 ^ a : ℕ) • T.torsion a (reduceV a x) = 0
  rw [← map_nsmul]
  have he : (2 ^ a : ℕ) • reduceV a x = 0 := by
    have hz : (2 : ZMod (2 ^ a)) ^ a = 0 := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (2 ^ a)
    ext <;> simp [nsmul_eq_mul, hz]
  rw [he, map_zero]

/-- Multiplication of deck coordinates is computed by ordinary integer multiples. -/
theorem deck_smul (a : ℕ) (d : ℤ_[2]) (x : V ℤ_[2]) :
    T.deck a (d • x) = residue a d • T.deck a x := by
  simp only [deck, AddMonoidHom.comp_apply, reduceV_smul, map_nsmul]

/-- An equality of all actual torsion points detects the Tate vector. -/
theorem deck_ext {x y : V ℤ_[2]} (h : ∀ a, T.deck a x = T.deck a y) : x = y :=
  reduceV_ext (fun a => T.faithful a (h a))

/-- Equivariance of the resulting deck action. -/
theorem deck_action (a : ℕ) (g : Γ) (x : V ℤ_[2]) :
    T.τ g (T.deck a x) = T.deck a (T.lattice g x) := T.equiv a g x

/-- A compatible finite-level calculation of the Kummer increments.
No assumption about the kernel of the absolute action is used. -/
def Lifts (p : J → rationalPoints T.τ) (z : Γ → J → V ℤ_[2]) : Prop :=
  ∀ a : ℕ, ∀ j : J, ∃ r : T.A, (2 ^ a : ℕ) • r = (p j).val ∧
    ∀ g : Γ, T.τ g r = T.deck a (z g j) + r

variable {p : J → rationalPoints T.τ} {z : Γ → J → V ℤ_[2]}

/-- The crossed law follows by comparing the action on the same division point. -/
theorem crossed (hz : T.Lifts p z) (g h : Γ) (j : J) :
    z (g*h) j = z g j + T.lattice g (z h j) := by
  apply T.deck_ext
  intro a
  obtain ⟨r,_,hr⟩ := hz a j
  apply add_right_cancel (b := r)
  rw [← hr, map_mul, mul_apply_eq_comp, hr, map_add, T.deck_action, hr, map_add]
  ac_rfl

/-- The dyadic representative is a cocycle, not merely a map on the kernel. -/
theorem rational_crossed (hz : T.Lifts p z) (g h : Γ) (j : J) :
    includeV (z (g*h) j) = includeV (z g j) + ρ g (includeV (z h j)) := by
  rw [T.crossed hz g h j, map_add, T.rational]

/-- A coboundary of a combination gives a rational division point after
subtracting the corresponding torsion point. -/
theorem divisible [Fintype J] (hz : T.Lifts p z) (d : J → ℤ_[2]) (u : V ℤ_[2])
    (hu : ∀ g, ∑ j, d j • z g j = T.lattice g u - u) (a : ℕ) :
    ∃ y : rationalPoints T.τ, ∑ j, residue a (d j) • p j = (2^a : ℕ) • y := by
  choose r hr he using hz a
  let w := ∑ j, residue a (d j) • r j
  have hw (g : Γ) : T.τ g w = T.deck a (T.lattice g u - u) + w := by
    rw [← hu]
    simp only [w, map_sum, map_nsmul, he, smul_add, sum_add_distrib, T.deck_smul]
  have hf : w - T.deck a u ∈ rationalPoints T.τ := by
    intro g
    rw [map_sub, hw, T.deck_action, map_sub]
    abel
  refine ⟨⟨_,hf⟩,?_⟩
  apply Subtype.ext
  change ((rationalPoints T.τ).subtype (∑ j, residue a (d j) • p j)) =
    (2^a : ℕ) • (w - T.deck a u)
  rw [smul_sub, T.deck_killed, sub_zero, map_sum]
  unfold w
  rw [Finset.smul_sum]
  apply sum_congr rfl
  intro j _
  rw [map_nsmul, smul_comm, hr]
  rfl

/-- Integral Kummer independence, deduced from the rational-point hypothesis. -/
theorem integral_independent [Fintype J] (hz : T.Lifts p z)
    (hp : LinearIndependent ℤ p) (d : J → ℤ_[2]) (u : V ℤ_[2])
    (hu : ∀ g, ∑ j, d j • z g j = T.lattice g u - u) : d = 0 :=
  divisible_zero hp d (T.divisible hz d u hu)

end TatePlane

end OddZeta.V3.Elliptic

#lint+ docBlameThm
