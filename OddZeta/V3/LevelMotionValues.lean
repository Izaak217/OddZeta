module

import Batteries.Tactic.Lint
public import OddZeta.V3.LevelMotionIndices
public import OddZeta.V3.BetaEulerBasic

/-! # Integral values of the retained all-level rows · v3.0.0

The compact indices refer to the actual exponents of the differentials,
and the pole indices use the specified positive orientation.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.LevelMotion

variable {I : Type} {q : I → ℕ} {J : I → Type} [∀ i, LinearOrder (J i)]

/-- The complete retained list of complex numbers at all levels. -/
def readValues (q : I → ℕ) (t : ∀ i, J i → ℝ) : Affine q J → ℂ :=
  readAffine (fun i j r => (Beta.Euler.I r.val (t i j) : ℂ))
    (fun i b => Beta.Euler.J b.val.2.2 (t i b.val.1) (t i b.val.2.1))

variable (t : ∀ i, J i → ℝ)

/-- Read one actual first or second kind integral. -/
theorem readValues_first (i : I) (j : J i) (r : Compact (q i)) :
    readValues q t (.inl ⟨i,j,r⟩) = (Beta.Euler.I r.val (t i j) : ℂ) := rfl

/-- Read one actual third kind integral. -/
theorem readValues_pole (i : I) (b : Pole (q i) (J i)) :
    readValues q t (.inr ⟨i,b⟩) =
      Beta.Euler.J b.val.2.2 (t i b.val.1) (t i b.val.2.1) := rfl
end OddZeta.V3.LevelMotion

#lint+ docBlameThm
