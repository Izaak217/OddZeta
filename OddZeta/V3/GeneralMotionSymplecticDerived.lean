module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticDrops
public import OddZeta.V3.GeneralMotionSymplecticProfile

/-! # Trivial old action at a derived depth · v3.0.0

The bound is supplied by the length of the actual arithmetic flag.
No solvable quotient or choice of algebraically closed coefficients
enters this argument.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open scoped Classical commutatorElement

variable {Γ K A B W ι : Type} [Group Γ] [Field K] [Ring A] [Algebra K A]
    [AddCommGroup W] [Module K W] {σ : Γ →* A} {Q : A →ₐ[K] End K W}
    {R : ι → Smaller K σ 0}

namespace Flag

variable (F : Flag R Q)

/-- The nth actual derived subgroup acts in depth n. -/
theorem derived_drops (n : ℕ) : Subgroup.derivedSeries Γ n ≤ F.drops n := by
  induction n with
  | zero => exact fun s _ => F.drops_zero s
  | succ n ih => exact (Subgroup.commutator_mono ih ih).trans (F.drops_comm n)

/-- The displacements of the old representation vanish at the
derived depth determined by its filtration. -/
theorem derived_identity {s : Γ} (hs : s ∈ Subgroup.derivedSeries Γ F.depth) : σ s = 1 := by
  have h := F.derived_drops F.depth hs
  apply sub_eq_zero.mp
  apply F.faithful
  rw [map_zero]
  apply LinearMap.ext
  intro x
  have he := h 0 x (by rw [F.first]; exact Submodule.mem_top)
  rw [Nat.zero_add,F.last,Submodule.mem_bot] at he
  exact he

/-- A solvable profile has commuting successive grades. -/
theorem abelian_grade (j : ℕ) : AbelianStep σ Q (F.level j) (F.level (j+1)) :=
  fun s t _ hx => F.lowers (Submodule.subset_span ⟨s,rfl⟩)
    (Submodule.subset_span ⟨t,rfl⟩) (fun i => (Nat.not_lt_zero _ (R i).lt).elim) hx

end Flag

namespace Profile

variable {H : Subgroup Γ} {r : Γ → B → K} (X : Profile 0 H r)

/-- Reuse a solvable profile at any larger genus. -/
def atGenus (g : ℕ) : Profile g H r where
  A := X.A
  raw := X.raw
  read := X.read
  L := Empty
  blocks := Empty.elim
  U := X.U
  act := X.act
  flag :=
    { faithful := X.flag.faithful
      depth := X.flag.depth
      level := X.flag.level
      first := X.flag.first
      last := X.flag.last
      down := X.flag.down
      stable := X.flag.stable
      grade := fun j => .inl (X.flag.abelian_grade j) }

/-- Every old row entry is unchanged by the indicated derived term,
on the subgroup carrying the original profile. -/
theorem fixed {s : H} (hs : s ∈ Subgroup.derivedSeries H X.flag.depth) (t : H) :
    r (s.val*t.val) = r t.val := by
  funext b
  obtain ⟨f,_,he⟩ := X.read b
  rw [show r (s.val*t.val) b = _ from he (s*t),he t,map_mul,
    X.flag.derived_identity hs,one_mul]

end Profile
end OddZeta.V3.Symplectic

#lint+ docBlameThm
