module

import Batteries.Tactic.Lint
public import OddZeta.V3.CompactTriangle
public import OddZeta.V3.CompactSmaller



/-! # Separation over the preceding coefficient field · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Compact

open Module Symplectic
variable {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
variable {L I : Type} [AddCommGroup L] [Module K L] [LinearOrder I]
namespace Joint
variable {P : Form K V} (D : Joint P L)

/-- Successive kernels on smaller compact factors, followed by
abelian steps. The stability conditions concern only joint tangents. -/
inductive Cuts (g : ℕ) : Submodule K L → Prop
  /-- The whole joint algebra. -/
  | start : Cuts g ⊤
  /-- An older compact block. -/
  | compact {S U : Submodule K L} {X : Type} [AddCommGroup X] [Module K X]
      [FiniteDimensional K X] {h : ℕ} (prev : Cuts g S) (hu : D.Stable U)
      (hh : h < g) (bound : finrank K X ≤ h*(2*h+1)+1) (q : S →ₗ[K] X)
      (kill : ∀ x : S, q x = 0 → x.val ∈ U) : Cuts g U
  /-- A layer of a solvable image, including relative paths. -/
  | solvable {S U : Submodule K L} (prev : Cuts g S) (hs : D.Stable S) (hu : D.Stable U)
      (kill : ∀ x ∈ S, ∀ y ∈ S, D.bracket x y ∈ U) : Cuts g U

variable {D} [Fintype I]
/-- Even after killing the old algebra the new directions all lift. -/
theorem separate {g : ℕ} (F : Frame P I) (dim : Fintype.card I = 2*g) (nd : Perfect P)
    {U : Submodule K L} (h : D.Cuts g U) : D.Total U := by
  induction h with
  | start => exact D.total_top
  | compact _ hu hh bound q kill ih =>
    apply smaller F nd ih hu q kill
    rw [symp_dim I dim]
    exact lt_of_le_of_lt bound (smaller_dim hh)
  | solvable _ hs hu kill ih => exact derived ih hs hu nd kill

end Joint

end OddZeta.V3.Compact

#lint+ docBlameThm
