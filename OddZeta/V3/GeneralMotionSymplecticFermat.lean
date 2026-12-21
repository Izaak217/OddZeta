module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticRotations

/-! # Fermat rotation summands on a common coefficient field · v3.0.0

Joint separation of the two rotation characters is required within
each summand alone. Repeated copies and an extension
of the splitting field do not require distinct characters across blocks.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open Compact (Tangent Joint Perfect)
open GeneralMotion (Regular PolynomialMap)

variable {K A G : Type} [Field K] [Ring A] [Algebra K A] [Group G]
    {σ : G →* A}

variable {g : ℕ} {ι W : Type} [AddCommGroup W] [Module K W]
    {R : ι → Smaller K σ g} {Q : A →ₐ[K] End K W}

variable {X : Type} [AddCommGroup X] [Module K X]
    {U U' : Submodule K W} {r : G →* End K X}

namespace Grade

/-- Commutation can be checked after an injective family of
comparisons. The ambient group is the one fixing all rotations. -/
theorem family (D : Grade σ Q U U' r)
    {T : Type} {Y : T → Type} (e : ∀ t, X → Y t)
    (separate : ∀ x y, (∀ t, e t x = e t y) → x = y)
    (h : ∀ t s g x, e t (r s (r g x)) = e t (r g (r s x))) :
    AbelianStep σ Q U U' := by
  apply D.abelian
  intro s g
  exact LinearMap.ext (fun x => separate _ _ (fun t => h t s g x))

/-- A single split Fermat grade is commuting on the base comparison
space, even if the rotation eigenlines are defined only after extending
scalars. -/
theorem fermat (D : Grade σ Q U U' r)
    {L Y I J : Type} [Field L] [AddCommGroup Y] [Module L Y]
    (e : X → Y) (inj : Function.Injective e) (m : G → End L Y)
    (inter : ∀ g x, e (r g x) = m g (e x)) (b : Basis I L Y)
    {q : ℕ} {ζ : L} (hζ : IsPrimitiveRoot ζ q)
    {a : I → J → Fin q} (ha : Function.Injective a)
    (rot : J → End L Y) (hd : ∀ j i, rot j (b i) = ζ^(a i j).val • b i)
    (defined : ∀ g j, Commute (rot j) (m g)) :
    AbelianStep σ Q U U' := by
  apply D.abelian
  intro s t
  apply LinearMap.ext
  intro x
  apply inj
  rw [mul_apply_eq_comp,mul_apply_eq_comp,inter,inter,inter,inter]
  exact DFunLike.congr_fun (Rotations.commute b hd (Rotations.exponents hζ ha)
    (defined s) (defined t)).eq (e x)

end Grade
end OddZeta.V3.Symplectic

#lint+ docBlameThm
