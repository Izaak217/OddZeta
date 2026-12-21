module

import Batteries.Tactic.Lint
public import OddZeta.V3.EllipticPairing
import Mathlib.Tactic.Ring

/-! # The relative action determines the lifted product law · v3.0.0

On each curve the path to point j is kept once with all retained
pole labels k ≥ j. The marked compact quotient and the compact
relative pole systems are paired against closed punctured cycles.
We deduce the action on the central coordinates and then evaluate
the actual orbit of the marked rows, with its original normalizations.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Elliptic

variable {Γ K I : Type} [Group Γ] [Field K] {J : I → Type} [∀ i, LinearOrder (J i)]

/-- Compatible linear actions and duality for the punctured path systems.
The Tate line multiplier is allowed to be any function satisfying equivariance. -/
structure Relative (ρ : Action Γ K I) (c d : Γ → Block K J) where
  /-- Action on the system for one path and all its retained punctures. -/
  row : ∀ i (j : J i), Γ →* (PathRow K (Poles j) ≃ₗ[K] PathRow K (Poles j))
  /-- Action on the compact relative system for an opposite pole pair. -/
  pole : ∀ i, J i → Γ →* (PoleRow K ≃ₗ[K] PoleRow K)
  /-- The multiplier of the pairing line. -/
  tate : Γ → K
  /-- The chosen compact and puncture pairing for each retained entry. -/
  pair : ∀ i (j : J i) (k : Poles j), PolePair K k
  /-- Projection of a path to its endpoint coordinate and compact quotient. -/
  path_proj : ∀ g i j y, ((row i j g y).1, (row i j g y).2.1) =
    (y.1, y.1 • c g i j + ρ i g y.2.1)
  /-- Projection in the compact relative system, for the dual displacement. -/
  pole_proj : ∀ g i k y, pole i k g y = (y.1, y.1 • d g i k + ρ i g y.2)
  /-- The pairing on the closed layer is equivariant with values in the Tate line. -/
  equiv : ∀ g i j k v w y,
    (pair i j k).B (row i j g (0,v,w)).2 (pole i k.val g y) =
      tate g * (pair i j k).B (v,w) y

namespace Relative

variable {ρ : Action Γ K I} {c d : Γ → Block K J} (R : Relative ρ c d)

/-- Actual, unscaled puncture reading of a moved row. -/
def raw (g : Γ) : Centre K J := fun i b =>
  (R.row i b.val.1 g (1,0,0)).2.2 ⟨b.val.2,b.property⟩

/-- Normalizing factor for each marked pole pair. -/
def scale (i : I) (b : Period.Triangle (J i)) : K :=
  (R.pair i b.val.1 ⟨b.val.2,b.property⟩).normalizer

/-- Puncture readings normalized only for the arithmetic group computation. -/
def normalized (g : Γ) : Centre K J := fun i b => R.scale i b * R.raw g i b

/-- Compact readings of the moved marked path. -/
theorem marked (g : Γ) (i : I) (j : J i) :
    R.row i j g (1,0,0) = (1,c g i j,(R.row i j g (1,0,0)).2.2) := by
  have hp := R.path_proj g i j (1,0,0)
  simp only [one_smul, map_zero, add_zero, Prod.mk.injEq] at hp
  exact Prod.ext hp.1 (Prod.ext hp.2 rfl)

/-- The absolute vector in a closed cycle transforms by the absolute action alone. -/
theorem compact (g : Γ) (i : I) (j : J i) (v : V K) (w : Poles j → K) :
    (R.row i j g (0,v,w)).2.1 = ρ i g v := by
  have hp := R.path_proj g i j (0,v,w)
  simp only [zero_smul, zero_add, Prod.mk.injEq] at hp
  exact hp.2

include R in
/-- Functorial multiplication of the marked rows implies the full cocycle law. -/
theorem crossed : Crossed ρ c := by
  intro g h i j
  have he := R.marked (g*h) i j
  have hv := congrArg (fun u : PathRow K (Poles j) => u.2.1) he
  change (R.row i j (g*h) (1,0,0)).2.1 = c (g*h) i j at hv
  rw [map_mul, mul_apply_eq_comp, R.marked h] at hv
  have hp := R.path_proj g i j (1,c h i j,(R.row i j h (1,0,0)).2.2)
  simp only [one_smul, Prod.mk.injEq] at hp
  exact hv.symm.trans hp.2

/-- Fixing the absolute cycles forces the pairing multiplier to be 1
whenever a retained pair is being tested. -/
theorem multiplier {h : Γ} (hh : h ∈ kernel ρ) (i : I) (j : J i) (k : Poles j) :
    R.tate h = 1 := by
  apply (R.pair i j k).tate_fixed
  intro v u
  refine ⟨(R.row i j h (0,v,0)).2.2,?_⟩
  have he := R.equiv h i j k v 0 (0,u)
  have hc : (R.row i j h (0,v,0)).2 = (v,(R.row i j h (0,v,0)).2.2) := by
    refine Prod.ext ?_ rfl
    rw [R.compact, (mem_kernel ρ).mp hh]
    rfl
  rw [hc, R.pole_proj] at he
  simp only [zero_smul, zero_add, (mem_kernel ρ).mp hh] at he
  exact he

variable [CharZero K]

/-- The normalized central increment on a lifted compact cycle is the area pairing. -/
theorem closed_shift {h : Γ} (hh : h ∈ kernel ρ)
    (hd : ∀ i k, d h i k = (2 : ℕ) • c h i k) (i : I) (j : J i)
    (k : Poles j) (v : V K) (w : Poles j → K) :
    (R.pair i j k).normalizer * ((R.row i j h (0,v,w)).2.2 k - w k) =
      Period.area (c h i k.val) v := by
  apply (R.pair i j k).normalize
  have he := R.equiv h i j k v w (1,0)
  have hc : (R.row i j h (0,v,w)).2 = (v,(R.row i j h (0,v,w)).2.2) := by
    refine Prod.ext ?_ rfl
    rw [R.compact, (mem_kernel ρ).mp hh]
    rfl
  rw [hc, R.pole_proj, R.multiplier hh i j k, one_mul] at he
  simpa only [one_smul, map_zero, add_zero, hd] using he

/-- Multiplication of path lifts yields the cross term on the normalized
triangular coordinates, even when the second element moves the compact system. -/
theorem lifted (hd : ∀ h ∈ kernel ρ, ∀ i k, d h i k = (2 : ℕ) • c h i k) :
    Lifted ρ c R.normalized := by
  intro h hh g
  funext i b
  rcases b with ⟨⟨j,k⟩,hjk⟩
  let p : Poles j := ⟨k,hjk⟩
  let w := (R.row i j g (1,0,0)).2.2
  have hs := R.closed_shift hh (hd h hh) i j p (c g i j) w
  have hm : R.row i j (h*g) (1,0,0) =
      R.row i j h (1,0,0) + R.row i j h (0,c g i j,w) := by
    rw [map_mul, mul_apply_eq_comp, R.marked g, ← map_add]
    congr 1
    ext <;> simp [w]
  change (R.pair i j p).normalizer * (R.row i j (h*g) (1,0,0)).2.2 p =
    (R.pair i j p).normalizer * (R.row i j h (1,0,0)).2.2 p +
    (R.pair i j p).normalizer * w p + Period.area (c h i p.val) (c g i j)
  rw [hm, Prod.snd_add, Prod.snd_add, Pi.add_apply, ← hs]
  ring

/-- Return to the marked coordinates after varying the normalized centre. -/
def restore : Centre K J →ₗ[K] Centre K J where
  toFun u i b := (R.scale i b)⁻¹ * u i b
  map_add' u v := by funext i b; exact mul_add _ _ _
  map_smul' a u := by funext i b; exact mul_left_comm _ a _

/-- Restoring the actual central coordinates in a moved row. -/
theorem restore_normalized (g : Γ) : R.restore (R.normalized g) = R.raw g := by
  funext i b
  exact inv_mul_cancel_left₀ (R.pair i b.val.1 ⟨b.val.2,b.property⟩).normalizer_ne _

/-- Every marked central tuple has a normalization. -/
theorem restore_surjective : Function.Surjective R.restore := by
  intro u
  refine ⟨fun i b => R.scale i b * u i b,?_⟩
  funext i b
  exact inv_mul_cancel_left₀ (R.pair i b.val.1 ⟨b.val.2,b.property⟩).normalizer_ne _

end Relative

end OddZeta.V3.Elliptic

#lint+ docBlameThm
