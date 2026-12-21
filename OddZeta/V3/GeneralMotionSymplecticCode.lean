module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticSmaller
public import OddZeta.V3.GeneralMotionSymplecticSim

/-! # Detecting old tangents by an upper triangle and one scalar · v3.0.0

The first multiplier coordinate is taken from a nonzero pairing. Once
it vanishes, the symmetric bilinear form is detected by its upper triangle.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open Compact (Tangent Joint Perfect)
open GeneralMotion (Regular PolynomialMap)

variable {K A G : Type} [Field K] [Ring A] [Algebra K A] [Group G]
    {σ : G →* A}

namespace Smaller

variable {g : ℕ} (D : Smaller K σ g)

/-- The upper-triangle and multiplier coordinates in the old genus. -/
abbrev Code := (Pole (Fin (2*D.h)) → K) × K

/-- The dimension bound used by the compact cut. -/
theorem code_dim : finrank K D.Code = D.h * (2*D.h+1) + 1 := by
  unfold Code
  rw [Module.finrank_prod,Module.finrank_pi,Module.finrank_self,
    Compact.symp_dim _ (Fintype.card_fin _)]

/-- Read the upper triangle of the bilinear form and one variation. -/
def code (u v : D.W) : End K D.W →ₗ[K] D.Code where
  toFun Z := (fun i => D.form.ψ (D.basis i.val.1) (Z (D.basis i.val.2)),
    Sim.variation D.form u v Z)
  map_add' Z Y := by
    refine Prod.ext (funext fun i => ?_) (map_add (Sim.variation D.form u v) Z Y)
    exact (D.form.ψ (D.basis i.val.1)).map_add _ _
  map_smul' c Z := by
    refine Prod.ext (funext fun i => ?_) (map_smul (Sim.variation D.form u v) c Z)
    exact (D.form.ψ (D.basis i.val.1)).map_smul c _

/-- Vanishing upper entries force the entire endomorphism to vanish
in the infinitesimal symplectic subspace. -/
theorem detect {Z : End K D.W} (hs : Compact.Infinitesimal D.form Z)
    (hh : ∀ i j, i ≤ j → D.form.ψ (D.basis i) (Z (D.basis j)) = 0) : Z = 0 := by
  apply D.basis.ext
  intro j
  rw [LinearMap.zero_apply]
  apply D.nd
  have he : D.form.ψ.flip (Z (D.basis j)) = 0 := by
    apply D.basis.ext
    intro i
    change D.form.ψ (D.basis i) (Z (D.basis j)) = 0
    rcases le_total i j with h|h
    · exact hh _ _ h
    · rw [hs,hh j i h]
  exact fun x => DFunLike.congr_fun he x

/-- Vanishing of the small code on an arithmetic tangent implies
vanishing in the full matrix algebra, independently of all other factors. -/
theorem code_zero {u v : D.W} (hn : D.form.ψ u v ≠ 0)
    {a : A} (ha : Tangent K σ a) (hz : D.code u v (D.pr a) = 0) : D.pr a = 0 := by
  have ht : Tangent K D.action (D.pr a) := tangent_map ha D.pr D.read
  have hs := Sim.infinitesimal D.sim ht hn (congrArg Prod.snd hz)
  exact D.detect hs (fun i j hij => congrFun (congrArg Prod.fst hz) ⟨(i,j),hij⟩)

end Smaller
end OddZeta.V3.Symplectic

#lint+ docBlameThm
