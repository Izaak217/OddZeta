module

import Batteries.Tactic.Lint
public import OddZeta.V3.EllipticArithmetic
public import OddZeta.V3.EllipticLattice

/-! # From the dyadic open image theorem to the two arithmetic motions · v3.0.0

The external input is the finite index statement in the product of
the integral linear groups with common determinant, as supplied by
Lombardo's Theorem 1.1 for the marked non-CM nonisogenous curves.
We may project a larger system onto a subset of its curves, for
example after adjoining an auxiliary curve in the one-curve case.
No openness of the affine Kummer image is an input.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Elliptic

variable {Γ I I' K : Type} [Group Γ] [Field K]

/-- Projection along an embedding of the curve index sets preserves
the elementary and common-scalar hypotheses. -/
theorem OpenImage.project {ρ : Action Γ K I} {ρ' : Action Γ K I'}
    (ho : OpenImage ρ') (e : I ↪ I') (he : ∀ i, ρ i = ρ' (e i)) : OpenImage ρ := by
  constructor
  · obtain ⟨g,t,ht,hg⟩ := ho.center
    exact ⟨g,t,ht,fun i v => by rw [he]; exact hg _ v⟩
  · intro i
    obtain ⟨g,t,ht,hg⟩ := ho.upper (e i)
    refine ⟨g,t,ht,?_,?_⟩
    · rw [he]
      exact hg.1
    · intro k hk
      rw [he]
      exact hg.2 _ (e.injective.ne hk)
  · intro i
    obtain ⟨g,t,ht,hg⟩ := ho.lower (e i)
    refine ⟨g,t,ht,?_,?_⟩
    · rw [he]
      exact hg.1
    · intro k hk
      rw [he]
      exact hg.2 _ (e.injective.ne hk)

variable {ρ : Action Γ ℚ_[2] I}

/-- Finite index of the joint absolute image in the common-determinant group.
Only its intersection with that group enters the argument. -/
def Lombardo (ρ : Action Γ ℚ_[2] I) : Prop :=
  (frame ρ).range.relIndex (commonGroup I) ≠ 0

namespace Lombardo

/-- Each particular integral common-determinant matrix has an actual
positive power in the simultaneous arithmetic image. -/
theorem power (ho : Lombardo ρ) {a : Frame ℚ_[2] I} (ha : a ∈ commonGroup I) :
    ∃ n : ℕ, 0 < n ∧ ∃ g, frame ρ g = a^n := by
  obtain ⟨n,hn,_,hg⟩ := (frame ρ).range.exists_pow_mem_of_relIndex_ne_zero ho ha
  exact ⟨n,hn,hg.1⟩

/-- The common central homothety and independent elementary directions
are consequences of the index bound. -/
theorem openImage (ho : Lombardo ρ) : OpenImage ρ := by
  constructor
  · obtain ⟨n,hn,g,hg⟩ := ho.power (triple_mem I)
    refine ⟨g,3^n,triple_infinite hn,?_⟩
    intro i x
    exact (DFunLike.congr_fun (congrFun hg i) x).trans (triple_pow i n x)
  · intro i
    obtain ⟨n,hn,g,hg⟩ := ho.power (up_mem i)
    refine ⟨g,n,Nat.cast_ne_zero.mpr hn.ne',upper_iff.mpr ?_⟩
    rw [hg, ← map_pow, up_pow, mul_one]
  · intro i
    obtain ⟨n,hn,g,hg⟩ := ho.power (down_mem i)
    refine ⟨g,n,Nat.cast_ne_zero.mpr hn.ne',lower_iff.mpr ?_⟩
    rw [hg, ← map_pow, down_pow, mul_one]

end Lombardo

variable {J : I → Type} [Fintype I] [∀ i, Fintype (J i)] {c : Γ → Block ℚ_[2] J}
    {S : Type} [Group S] [Group.IsSolvable S]

/-- Joint arithmetic motions from the finite-index absolute theorem,
marked multiplication covers, and independent Mordell–Weil points. -/
theorem arithmetic_motions (ho : Lombardo ρ) (M : Markings ρ c)
    (σ : Γ →* S) (H : Subgroup Γ) (hh : H.index ≠ 0) :
    Elementary ρ (σ.ker ⊓ H) ∧ translations ρ c (σ.ker ⊓ H) = ⊤ :=
  M.motions ho.openImage σ H hh

/-- One may apply the absolute finite-index theorem to an enlarged
set of curves and keep only the desired planes and point systems. -/
theorem projected_motions {ρ' : Action Γ ℚ_[2] I'} (ho : Lombardo ρ')
    (e : I ↪ I') (he : ∀ i, ρ i = ρ' (e i)) (M : Markings ρ c)
    (σ : Γ →* S) (H : Subgroup Γ) (hh : H.index ≠ 0) :
    Elementary ρ (σ.ker ⊓ H) ∧ translations ρ c (σ.ker ⊓ H) = ⊤ :=
  M.motions (ho.openImage.project e he) σ H hh

end OddZeta.V3.Elliptic

#lint+ docBlameThm
