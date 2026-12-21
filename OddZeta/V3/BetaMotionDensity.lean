module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaMotionLifted
public import OddZeta.V3.BetaMotionTriangular

/-! # Full marked row motion over a prescribed coefficient point · v3.0.0

A polynomial identity on the joint image specializes above each
fixed coefficient point to an identity for every compact endpoint
and every retained puncture entry, in the actual row normalizations.
Here the old coordinates are the representation matrices themselves.
The translation to unipotent increments is internal to the proof.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta

open scoped Classical

variable {Γ K I S : Type} [Group Γ] [Field K] [Algebra ℚ_[2] K] [CommGroup S]
    {q : I → ℕ} {J : I → Type} [∀ i, LinearOrder (J i)] {π : Γ →* S} {τ : Γ →* Kˣ}
    {P : ∀ i, Polarization K (q i)} {p : Γ → First K q J} {d : Γ → Dual K q J}
    {D : Arithmetic π τ P p} [Fintype I] [∀ i, Fintype (J i)] [CharZero K]

namespace Relative

variable (R : Relative D d) {A : Type} [Ring A] [Algebra K A] {σ : Γ →* A}

/-- Orbit test over an arbitrary translate of the pure kernel. This
keeps the old action at its original reading and uses no discrete
lifts with prescribed first or central displacement. -/
theorem translated (hA : ∀ a, (D.A a).Independent) (L : PoleMarkings D d)
    (T : TateLayers π.ker σ τ) (H : Subgroup Γ) (hh : H.index ≠ 0) (g : Γ)
    {f : A → First K q J → Centre K q J → K} (hf : Test f)
    (hz : ∀ h ∈ π.ker ⊓ H, f (σ (h*g)) (p (h*g)) (R.raw (h*g)) = 0)
    (x : First K q J) (z : Centre K q J) : f (σ g) x z = 0 := by
  let F := fun (a : A) (y : First K q J) (w : Centre K q J) =>
    f ((a+1)*σ g) (y+p g) (R.restore (w+R.normalized g+cross P y (p g)))
  have hF : Test F := by
    intro a y w ha hy hw
    exact hf _ _ _ ((ha.add (.const 1)).mul (.const _)) (hy.add (.const _))
      (((hw.add (.const _)).add (hy.pair (.const _) (cross P))).map R.restore)
  have hZ : ∀ h ∈ π.ker ⊓ H, F (σ h-1) (p h) (R.normalized h) = 0 := by
    intro h hs
    unfold F
    rw [sub_add_cancel,← map_mul,← D.split.add hs.1,← R.lifted L hs.1,R.restore_normalized]
    exact hz h hs
  obtain ⟨v,hv⟩ := R.restore_surjective z
  have he := finite_identity D.split (D.independent hA) T (R.law L) H hh hF hZ
    (x-p g) (v - cross P (x-p g) (p g) - R.normalized g)
  unfold F at he
  rw [zero_add,one_mul,sub_add_cancel,sub_add_cancel,sub_add_cancel,hv] at he
  exact he

/-- Specialization at the identity of all pure and old systems. -/
theorem identity (hA : ∀ a, (D.A a).Independent) (L : PoleMarkings D d)
    (T : TateLayers π.ker σ τ) (H : Subgroup Γ) (hh : H.index ≠ 0)
    {f : A → First K q J → Centre K q J → K} (hf : Test f)
    (hz : ∀ h ∈ π.ker ⊓ H, f (σ h) (p h) (R.raw h) = 0)
    (x : First K q J) (z : Centre K q J) : f 1 x z = 0 := by
  simpa only [map_one] using R.translated hA L T H hh 1 hf
    (fun h hs => by rw [mul_one]; exact hz h hs) x z

/-- Fix both coefficient actions at any chosen arithmetic point while
varying the marked first and central coordinates independently. -/
theorem joint_density (hA : ∀ a, (D.A a).Independent) (L : PoleMarkings D d)
    (T : TateLayers π.ker σ τ) (H : Subgroup Γ) (hh : H.index ≠ 0)
    {f : S → A → First K q J → Centre K q J → K} (hf : ∀ s, Test (f s))
    (hz : ∀ g ∈ H, f (π g) (σ g) (p g) (R.raw g) = 0)
    (g : Γ) (hg : g ∈ H) (x : First K q J) (z : Centre K q J) :
    f (π g) (σ g) x z = 0 := by
  apply R.translated hA L T H hh g (hf (π g)) _ x z
  intro h hs
  have he := hz (h*g) (H.mul_mem hs.2 hg)
  rw [map_mul,MonoidHom.mem_ker.mp hs.1,one_mul] at he
  exact he

end Relative

/-- The concrete joint motion theorem for triangular mixed Tate
coefficients and any abelian pure systems containing the displayed
compact characters and the Tate multiplier. -/
theorem arithmetic_density {n : ℕ} {σ : Γ →* Matrix (Fin n) (Fin n) K}
    (D : Arithmetic π τ P p) (hA : ∀ a, (D.A a).Independent)
    (L : PoleMarkings D d) (R : Relative D d)
    (U : Triangular.Old σ τ) (ht : ∀ g ∈ π.ker, τ g = 1)
    (H : Subgroup Γ) (hh : H.index ≠ 0)
    {f : S → Matrix (Fin n) (Fin n) K → First K q J → Centre K q J → K}
    (hf : ∀ s, Test (f s)) (hz : ∀ g ∈ H, f (π g) (σ g) (p g) (R.raw g) = 0)
    (g : Γ) (hg : g ∈ H) (x : First K q J) (z : Centre K q J) :
    f (π g) (σ g) x z = 0 :=
  R.joint_density hA L (U.layers π.ker ht) H hh hf hz g hg x z
end OddZeta.V3.Beta

#lint+ docBlameThm
