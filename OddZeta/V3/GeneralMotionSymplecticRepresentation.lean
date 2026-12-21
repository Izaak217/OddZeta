module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticDescent

/-! # The compact quotient is a representation · v3.0.0

The identity and multiplication laws are checked by evaluating the
translated columns on all compact matrices. This supplies the common
algebraic quotient used on compact and Hodge systems.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open scoped Classical

variable {K D V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype D]
    {degree : D → ℕ} {W : Words K V degree} {Ω : Set (End K V)}
    {g : End K V}

variable {V₀ C Γ : Type} [AddCommGroup V₀] [Module ℚ V₀] [CharZero K] [Fintype C]
    [Monoid Γ] {R : Words ℚ V₀ degree} {S₀ : Set (End ℚ V₀)} (E : Frame R S₀ C)

namespace Frame

/-- Any monoid of right translations acts on the same finite quotient.
The kernel hypothesis follows by comparison with the rational frame. -/
def representation (ρ : Γ →* End K V)
    (ker : W.relations Ω = LinearMap.ker (E.projectK K))
    (shift : ∀ t, W.Shift Ω (ρ t))
    (right : ∀ t, ∀ m ∈ Ω, m * ρ t ∈ Ω) : Γ →* End K (C → K) where
  toFun t := E.action (shift t)
  map_one' := by
    apply LinearMap.ext
    intro z
    change E.projectK K ((shift 1).matrix (E.liftK K z)) = z
    refine Eq.trans ?_ (E.project_lift K z)
    apply E.same ker
    intro m hm
    rw [(shift 1).read m hm,map_one,mul_one]
  map_mul' s t := by
    apply LinearMap.ext
    intro z
    change E.projectK K ((shift (s*t)).matrix (E.liftK K z)) =
      E.action (shift s) (E.projectK K ((shift t).matrix (E.liftK K z)))
    rw [← E.descend ker (shift s) (right s)]
    apply E.same ker
    intro m hm
    rw [(shift (s*t)).read m hm,(shift s).read m hm,(shift t).read _ (right s m hm),
      map_mul,mul_assoc]

/-- The reduced row is the orbit of the identity row in the quotient
representation. This applies to both arithmetic and comparison matrices. -/
theorem orbit (ρ : Γ →* End K V) (P : Spread R S₀ W Ω)
    (ker : W.relations Ω = LinearMap.ker (E.projectK K))
    (shift : ∀ t, W.Shift Ω (ρ t))
    (right : ∀ t, ∀ m ∈ Ω, m * ρ t ∈ Ω) (hone : 1 ∈ Ω)
    (t : Γ) (i : C) :
    (∑ j, E.representation ρ ker shift right t (Pi.single i 1) j * E.reduced W 1 j) =
      E.reduced W (ρ t) i := by
  have he := E.action_read P (shift t) 1 hone (Pi.single i 1)
  rw [one_mul] at he
  refine he.trans ?_
  simp [Pi.single_apply]

end Frame
end OddZeta.V3.Symplectic

#lint+ docBlameThm
