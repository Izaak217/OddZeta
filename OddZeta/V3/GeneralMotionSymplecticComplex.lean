module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticMarked
public import OddZeta.V3.GeneralMotionSymplecticCell
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The numerical fixed-multiplier cell in a compact basis · v3.0.0

A single nonzero old-field multiplier and the two Gram matrices
supply every transfer condition. The remaining identities concern
the selected polynomial coordinates on the whole free cell.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic


open Module
open scoped Classical
open Compact (Sp Perfect)
open Period (Powers moments)

variable {F V V₀ U I : Type} [Field F] [Algebra F ℂ] [Fintype U] [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup V₀] [Module ℚ V₀] [FiniteDimensional ℚ V₀]
    {P : Form ℂ V} {P₀ : Form ℚ V₀}

namespace MarkedBasis

variable (M : MarkedBasis P₀ P I)

/-- Construct the compact comparison cell from polynomial coordinate identities
and the actual fixed-multiplier comparison. The bound on raw entries can differ
from the bound on free moments. -/
def cell (nd : Perfect P) {Ω : Set (End ℂ V)} {base : End ℂ V} (inside : base ∈ Ω)
    {δ : F} (hn : δ ≠ 0)
    (fibre : ∀ m ∈ Ω, ∀ u v, P.ψ (m u) (m v) = algebraMap F ℂ δ * P.ψ u v)
    (coords : End ℂ V → U → ℂ)
    (dense : ∀ f : (U → ℂ) → ℂ, GeneralMotion.Regular f →
      (∀ m ∈ Ω, f (coords m) = 0) → ∀ y, f y = 0)
    {N L : ℕ} (c : Powers U L → Raw I N → F)
    (formula : ∀ m ∈ Ω, ∀ j, (∑ d, c j d • moments N
      (fun i => RationalMark.entry M.b i m) d) = moments L (coords m) j) :
    Cell (M.rational N) (Sp P₀) F L (coords base) where
  V := V
  W := M.extended N
  Ω := Ω
  spread := M.spread nd N (fun m hm =>
    ⟨Units.mk0 (algebraMap F ℂ δ) ((map_ne_zero_iff _ (algebraMap F ℂ).injective).mpr hn),
      fibre m hm⟩)
  base := base
  inside := inside
  coords := coords
  marked := rfl
  dense := dense
  δ := δ
  nonzero := hn
  multiplier m hm := P.multiplier_eq M.unit (fibre m hm)
  coeff := c
  formula := formula

end MarkedBasis
end OddZeta.V3.Symplectic

#lint+ docBlameThm
