module

import Batteries.Tactic.Lint
public import OddZeta.V3.EllipticDuality
public import OddZeta.V3.EllipticLombardo
public import OddZeta.V3.EllipticPolePoints

/-! # Joint orbit identity on the actual marked arithmetic rows · v3.0.0

The raw rows are read in their original coordinate order and scale.
For the transition from first displacements to pole directions the
only additional marking is a choice of division points for the doubled
endpoints and a compatible pairing on the compact and punctured systems.
The final theorem uses no assumption about a dense translation or
central orbit. The old solvable image and any finite-index restriction
are imposed simultaneously.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Elliptic

variable {Γ K I : Type} [Group Γ] [Field K] [CharZero K] [Fintype I] {J : I → Type}
    [∀ i, Fintype (J i)] [∀ i, LinearOrder (J i)]

namespace Relative

variable {ρ : Action Γ K I} {c d : Γ → Block K J} (R : Relative ρ c d)

/-- Specialization in the original puncture coordinates of the marked rows. -/
theorem raw_density {L : Subgroup Γ}
    (hd : ∀ h ∈ kernel ρ, ∀ i k, d h i k = (2 : ℕ) • c h i k)
    (he : Elementary ρ L) (ht : translations ρ c L = ⊤)
    {f : (I → Mat K) → Block K J → Centre K J → K}
    (hm : ∀ x u, Regular (fun M => f M x u))
    (hp : ∀ M u, LineTest K (fun x => f M x u)) (hq : ∀ M x, LineTest K (f M x))
    (h : ∀ g ∈ L, f (fun i => point (ρ i g)) (c g) (R.raw g) = 0)
    (M : I → Mat K) (hM : ∀ i, det (M i) = 1) (x : Block K J) (u : Centre K J) :
    f M x u = 0 := by
  obtain ⟨v,rfl⟩ := R.restore_surjective u
  refine joint_density R.crossed (R.lifted hd) he ht
    (f := fun A y w => f A y (R.restore w)) (fun y w => hm y _)
    (fun A w => hp A _) (fun A y => (hq A y).comp R.restore) ?_ M hM x v
  intro g hg
  rw [R.restore_normalized]
  exact h g hg

end Relative

variable {ρ : Action Γ ℚ_[2] I} {c d : Γ → Block ℚ_[2] J}

/-- Division readings of all opposite pole divisors on their own marked curves. -/
abbrev PoleMarkings (M : Markings ρ c) (d : Γ → Block ℚ_[2] J) :=
  ∀ i, PoleMarking (M i) (fun g => d g i)

omit [Fintype I] [∀ i, Fintype (J i)] [∀ i, LinearOrder (J i)] in
/-- The arithmetic displacement for each pole pair is double that of
the corresponding endpoint, simultaneously on the absolute kernel. -/
theorem PoleMarkings.double {M : Markings ρ c} (N : PoleMarkings M d)
    (h : Γ) (hh : h ∈ kernel ρ) (i : I) (k : J i) : d h i k = (2 : ℕ) • c h i k :=
  (N i).double ((mem_kernel ρ).mp hh i) k

/-- Joint arithmetic specialization on the marked linear rows, from
the finite absolute index, the two division readings, and equivariant
pairings. The field may be enlarged after all markings have been chosen. -/
theorem arithmetic_density (ho : Lombardo ρ) (M : Markings ρ c) (N : PoleMarkings M d)
    (R : Relative ρ c d) {S : Type} [Group S] [Group.IsSolvable S]
    (σ : Γ →* S) (H : Subgroup Γ) (hh : H.index ≠ 0)
    {f : (I → Mat ℚ_[2]) → Block ℚ_[2] J → Centre ℚ_[2] J → ℚ_[2]}
    (hm : ∀ x u, Regular (fun A => f A x u))
    (hp : ∀ A u, LineTest ℚ_[2] (fun x => f A x u)) (hq : ∀ A x, LineTest ℚ_[2] (f A x))
    (h : ∀ g ∈ σ.ker ⊓ H, f (fun i => point (ρ i g)) (c g) (R.raw g) = 0)
    (A : I → Mat ℚ_[2]) (hA : ∀ i, det (A i) = 1) (x : Block ℚ_[2] J)
    (u : Centre ℚ_[2] J) : f A x u = 0 := by
  obtain ⟨he,ht⟩ := arithmetic_motions ho M σ H hh
  exact R.raw_density N.double he ht hm hp hq h A hA x u

end OddZeta.V3.Elliptic

#lint+ docBlameThm
