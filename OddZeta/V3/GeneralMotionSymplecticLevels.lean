module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticGrades

/-! # The three successive terms of the relative flag · v3.0.0

The compact and relative representations enter the next arithmetic
step on the same raw module. The empty endpoint array retains the
single absolute compact summand.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open Compact (Perfect)

variable {Γ K V J : Type} [Group Γ] [Field K] [AddCommGroup V] [Module K V]
    [LinearOrder J] {ρ : Γ →* End K V} {τ : Γ →* Kˣ} {p : Γ → J → V}
    {P : Form K V}

namespace Bundle

/-- The full bundle, closed cycles, punctures, and zero thereafter. -/
def levels (K V J : Type) [Field K] [AddCommGroup V] [Module K V] [LinearOrder J] :
    ℕ → Submodule K (Bundle K V J)
  | 0 => ⊤
  | 1 => closedPart K V J
  | 2 => puncturePart K V J
  | _+3 => ⊥

/-- The three nonzero positions make a descending flag. -/
theorem levels_down : Antitone (levels K V J) := by
  apply antitone_nat_of_succ_le
  intro n
  match n with
  | 0 => exact le_top
  | 1 => exact fun _ h => h.1
  | 2 => exact bot_le
  | _+3 => exact le_rfl

end Bundle

open Bundle

namespace Geometry

variable (G : Geometry P ρ τ p)

/-- All bundle levels are stable under the original arithmetic action. -/
theorem levels_stable (s : Γ) (n : ℕ) (x : Bundle K V J) (hx : x ∈ levels K V J n) :
    G.bundle s x ∈ levels K V J n := by
  match n with
  | 0 => exact Submodule.mem_top
  | 1 => exact G.closedPart_stable s hx
  | 2 =>
    rw [G.puncturePart_action s hx]
    exact (levels K V J 2).smul_mem _ hx
  | _+3 =>
    change x = 0 at hx
    rw [hx,map_zero]
    exact Submodule.zero_mem _

/-- The arithmetic grade of path boundaries is trivial. -/
theorem abelian_boundary :
    AbelianStep G.bundle (AlgHom.id K (End K (Bundle K V J))) ⊤ (closedPart K V J) := by
  intro s t x _ j
  change ((G.bundle s (G.bundle t x) - G.bundle t (G.bundle s x)).2 j).1 = 0
  rw [Prod.snd_sub,Pi.sub_apply,Prod.fst_sub,G.boundary,G.boundary,G.boundary,G.boundary,sub_self]

/-- The arithmetic grade of punctures is a repeated scalar action. -/
theorem abelian_punctures :
    AbelianStep G.bundle (AlgHom.id K (End K (Bundle K V J))) (puncturePart K V J) ⊥ := by
  intro s t x hx
  change G.bundle s (G.bundle t x) - G.bundle t (G.bundle s x) = 0
  rw [G.puncturePart_action t hx,G.puncturePart_action s hx,map_smul,map_smul,
    G.puncturePart_action t hx,G.puncturePart_action s hx,smul_comm,sub_self]

end Geometry
end OddZeta.V3.Symplectic

#lint+ docBlameThm
