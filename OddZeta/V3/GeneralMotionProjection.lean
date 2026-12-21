module

import Batteries.Tactic.Lint
public import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel

/-! # Faltings projection and affine Kummer displacements · v3.0.0

Semisimplicity and the commutant theorem are separated from the
Kummer calculation. The span of the centered displacements is
stable. A complementary projection annihilating this span would
give an actual coboundary among endomorphism translates of the
marked point.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

open Module

variable {Γ K X I : Type} [Group Γ] [Field K] [AddCommGroup X] [Module K X]

/-- Stability under the linear Galois action. -/
def Invariant (ρ : Γ →* End K X) (V : Submodule K X) : Prop :=
  ∀ g v, v ∈ V → ρ g v ∈ V

/-- The two classical Faltings inputs on the original rational
Tate module over the field of this particular finite test. -/
structure Faltings [Fintype I] (ρ : Γ →* End K X) (e : I → End K X) : Prop where
  /-- Every invariant subspace admits an invariant complement. -/
  semisimple : ∀ V, Invariant ρ V → ∃ U, IsCompl U V ∧ Invariant ρ U
  /-- Every equivariant endomorphism is a rational dyadic linear
  combination of the indicated geometric endomorphisms. -/
  commutant : ∀ f : End K X, (∀ g x, f (ρ g x) = ρ g (f x)) →
    ∃ b : I → K, f = ∑ i, b i • e i

/-- The crossed relation in the first layer. -/
def Crossed (ρ : Γ →* End K X) (x : Γ → X) : Prop :=
  ∀ g h, x (g*h) = x g + ρ g (x h)

/-- Change the origin to a potential fixed point of one Frobenius. -/
def centered (ρ : Γ →* End K X) (x : Γ → X) (v : X) (g : Γ) : X :=
  x g + ρ g v - v

variable {ρ : Γ →* End K X} {x : Γ → X} {U V : Submodule K X}

/-- A change of origin preserves the cocycle identity. -/
theorem Crossed.center (h : Crossed ρ x) (v : X) : Crossed ρ (centered ρ x v) := by
  intro g k
  rw [centered,centered,centered,h,map_mul,mul_apply_eq_comp,map_sub,map_add]
  abel

/-- The span of displacements is invariant under the original representation. -/
theorem Crossed.invariant (h : Crossed ρ x) :
    Invariant ρ (Submodule.span K (Set.range x)) := by
  let W := Submodule.span K (Set.range x)
  have hm (k : Γ) : x k ∈ W := Submodule.subset_span ⟨k,rfl⟩
  intro g y hy
  induction hy using Submodule.span_induction with
  | mem y he =>
    obtain ⟨k,rfl⟩ := he
    have heq : ρ g (x k) = x (g*k) - x g := by rw [h]; abel
    rw [heq]
    exact W.sub_mem (hm _) (hm _)
  | zero => rw [map_zero]; exact W.zero_mem
  | add _ _ _ _ ih ik => rw [map_add]; exact W.add_mem ih ik
  | smul c _ _ ih => rw [map_smul]; exact W.smul_mem c ih

/-- Projecting between invariant complementary subspaces is equivariant. -/
theorem projection_equivariant (hp : IsCompl U V) (hu : Invariant ρ U)
    (hv : Invariant ρ V) (g : Γ) (v : X) :
    U.projection V hp (ρ g v) = ρ g (U.projection V hp v) := by
  have h := Submodule.projection_apply_of_mem_right hp
    (hv g _ (Submodule.sub_projection_mem hp v))
  rw [map_sub,map_sub,Submodule.projection_apply_of_mem_left hp
    (hu g _ (Submodule.projection_apply_mem hp v))] at h
  exact sub_eq_zero.mp h

/-- The full span follows from the two Faltings statements and
independence of endomorphism translates modulo coboundaries. -/
theorem Faltings.span [Fintype I] {e : I → End K X} (H : Faltings ρ e) (hc : Crossed ρ x)
    (hi : ∀ b : I → K, ∀ u : X, (∀ g, ∑ i, b i • e i (x g) = ρ g u-u) → b = 0)
    (v : X) : Submodule.span K (Set.range (centered ρ x v)) = ⊤ := by
  let Y := centered ρ x v
  let W := Submodule.span K (Set.range Y)
  have hw : Invariant ρ W := (hc.center v).invariant
  obtain ⟨U,hp,hu⟩ := H.semisimple W hw
  let P := U.projection W hp
  have he (g : Γ) (v : X) : P (ρ g v) = ρ g (P v) := projection_equivariant hp hu hw g v
  obtain ⟨b,hb⟩ := H.commutant P he
  have hz (g : Γ) : P (x g) = ρ g (-(P v)) - (-(P v)) := by
    have hm : Y g ∈ W := Submodule.subset_span ⟨g,rfl⟩
    have hh : P (x g + ρ g v - v) = 0 := Submodule.projection_apply_of_mem_right hp hm
    rw [map_sub,map_add,he] at hh
    rw [map_neg,← add_sub_cancel_right (P (x g)) (ρ g (P v)),sub_eq_zero.mp hh]
    abel
  have hc' : b = 0 := hi b (-(P v)) (fun g => by
    rw [← hz,hb,LinearMap.sum_apply]
    rfl)
  have hP : P = 0 := by rw [hb,hc']; simp
  apply top_unique
  intro y _
  exact (Submodule.projection_apply_eq_zero_iff hp).mp (by change P y = 0; rw [hP]; rfl)
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
