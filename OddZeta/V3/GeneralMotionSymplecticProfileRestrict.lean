module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticProfile

/-! # Retention under finite restriction · v3.0.0

A subgroup may alter character coincidences or action on roots of
unity. Once a profile exists, its flag and all readout identities
restrict along every further inclusion.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open Compact (Perfect)
open GeneralMotion (Regular PolynomialMap)
open scoped Classical

variable {Γ K B : Type} [Group Γ] [Field K] {H : Subgroup Γ}
    {r : Γ → B → K} {h g : ℕ}

variable {G G' A U ι : Type} [Group G] [Group G'] [Ring A] [Algebra K A]
    [AddCommGroup U] [Module K U] {σ : G →* A} {R : ι → Smaller K σ g}
    {Q : A →ₐ[K] End K U}

/-- Restrict a smaller compact action and its original matrix reading. -/
def Smaller.restrict (D : Smaller K σ g) (e : G' →* G) : Smaller K (σ.comp e) g where
  h := D.h
  lt := D.lt
  W := D.W
  basis := D.basis
  form := D.form
  nd := D.nd
  action := D.action.comp e
  sim := fun s => D.sim (e s)
  pr := D.pr
  read := fun s => D.read (e s)

/-- Both types of grades pass to every subgroup. -/
def Flag.restrict (F : Flag R Q) (e : G' →* G) :
    Flag (fun i => (R i).restrict e) Q where
  faithful := F.faithful
  depth := F.depth
  level := F.level
  first := F.first
  last := F.last
  down := F.down
  stable := fun s => F.stable (e s)
  grade j := by
    rcases F.grade j with h|⟨L,hL⟩
    · exact .inl (fun s t => h (e s) (e t))
    · exact .inr ⟨L,fun s => hL (e s)⟩

/-- Arithmetic profiles may be restricted without field-wide claims
about which subgroup indices are admissible. -/
def Profile.restrict (X : Profile g H r) {H' : Subgroup Γ} (le : H' ≤ H) :
    Profile g H' r where
  A := X.A
  raw := X.raw.comp (Subgroup.inclusion le)
  read b := by
    obtain ⟨f,hf,he⟩ := X.read b
    exact ⟨f,hf,fun s => he (Subgroup.inclusion le s)⟩
  L := X.L
  blocks := fun i => (X.blocks i).restrict (Subgroup.inclusion le)
  U := X.U
  act := X.act
  flag := X.flag.restrict (Subgroup.inclusion le)
end OddZeta.V3.Symplectic

#lint+ docBlameThm
