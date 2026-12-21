module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaMotionReadings
public import OddZeta.V3.BetaEulerBasic

/-! # The retained array of actual Euler integrals · v3.0.0

The compact entry of label r integrates x to the power r.val.
The corresponding residue in the beta notation is r.val + 1.
The pole rotation uses that same positive residue. The first
argument of a pole integral is always the path endpoint.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta

variable {I : Type} {J : I → Type} [∀ i, LinearOrder (J i)]

/-- The entire retained complex array in the marked affine order. -/
def readValues (q : I → ℕ) (t : ∀ i, J i → ℝ) : Affine q J → ℂ :=
  readAffine (fun i j r => (Euler.I r (t i j) : ℂ))
    (fun i b => Euler.J b.val.2.2 (t i b.val.1) (t i b.val.2.1))

variable {q : I → ℕ} (t : ∀ i, J i → ℝ)

/-- The numerical compact path coordinate. -/
theorem readValues_first (i : I) (j : J i) (r : Slot (q i)) :
    readValues q t (.inl ⟨i,j,r⟩) = (Euler.I r (t i j) : ℂ) := rfl

/-- The numerical puncture coordinate in the original normalization. -/
theorem readValues_pole (i : I) (b : Pole (q i) (J i)) :
    readValues q t (.inr ⟨i,b⟩) =
      Euler.J b.val.2.2 (t i b.val.1) (t i b.val.2.1) := rfl
end OddZeta.V3.Beta

#lint+ docBlameThm
