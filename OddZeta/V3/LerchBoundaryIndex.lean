module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchBoundarySigns
public import OddZeta.V3.LerchArithmetic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Transporting indexed twists to one exact conductor · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open Finset


variable {m k : ℕ} {q : Nat.Primes}
    {V P I : Type} [AddCommGroup V] [Module ℂ V] {D : Places V P}

namespace Index

/-- Regard the primitive twist as a character of the specified equal modulus. -/
def atLevel (i : Index) (h : i.f = m) : DirichletCharacter ℂ m := h ▸ i.χ

/-- Changing the displayed modulus by equality preserves exact conductor. -/
theorem primitive_level (i : Index) (h : i.f = m) : (i.atLevel h).IsPrimitive := by
  subst m
  exact i.prim

/-- At these shifts the integer coordinate is one of the two positive representatives. -/
theorem boundary_h (i : Index) (he : i.Endpoint) : i.h = 1 ∨ i.h = 2 :=
  (i.endpoint_data he).2.imp And.right And.right

/-- Equality of the integer coordinates at endpoints forces equality of the shifts. -/
theorem boundary_shift (i j : Index) (hi : i.Endpoint) (hj : j.Endpoint) (hh : i.h = j.h) :
    i.a = j.a := by
  rcases (i.endpoint_data hi).2 with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
    rcases (j.endpoint_data hj).2 with ⟨hu', hv'⟩ | ⟨hu', hv'⟩
  · exact hu.trans hu'.symm
  · omega
  · omega
  · exact hu.trans hu'.symm

/-- At one prime, order and conductor there are no repetitions in the pair
consisting of the shift label and the character. -/
theorem boundary_ext (i j : Index) (hi : i.Endpoint) (hj : j.Endpoint)
    (hp : i.prime = j.prime) (hk : i.k = j.k) (hu : i.f = m) (hv : j.f = m)
    (he : (i.h, i.atLevel hu) = (j.h, j.atLevel hv)) : i = j := by
  have ha := i.boundary_shift j hi hj (congrArg Prod.fst he)
  have hc : i.atLevel hu = j.atLevel hv := congrArg Prod.snd he
  have hn : i.p = j.p := congrArg Subtype.val hp
  clear hi hj hp he
  rcases i with ⟨pi, ki, ai, fi, χi, _, _, _, _, _, _⟩
  rcases j with ⟨pj, kj, aj, fj, χj, _, _, _, _, _, _⟩
  change pi = pj at hn
  change ki = kj at hk
  change ai = aj at ha
  change fi = m at hu
  change fj = m at hv
  subst pj kj aj fi fj
  change χi = χj at hc
  subst χj
  rfl

/-- Recognition of the omitted zero column using the exact endpoint label. -/
theorem whole_not_two (i : Index) (he : i.Endpoint) (hr : i.Regular) (hs : ¬i.Special)
    (hf : i.f = 1) (hh : i.h = 2) : i.p ≠ 2 := by
  have ha : i.a = 1 := ((i.endpoint_data he).2.resolve_left
    (fun h => by have := h.2; omega)).1
  have hk := ((i.regular_iff.mp hr).resolve_left (not_not.mpr he)).1
  intro hp
  by_cases h : i.k = 3
  · exact hr.2.2 ⟨hp, h, ha, hf⟩
  · exact hs ⟨hp, by omega, ha, hf⟩

/-- Transport of the entire projected row to a fixed prime and conductor. -/
theorem atLevel_base (D : Places V P) (i : Index) [NeZero m]
    (hp : i.prime = q) (hf : i.f = m) :
    D.endpointBase i =
      D.removePrime q (endpointClass D.v q.val i.h (i.atLevel hf)) := by
  subst q m
  rfl

end Index

namespace Boundary

/-- The two coordinates of an indexed list in one conductor are jointly injective. -/
theorem level_injective (x : I → Index) (hx : Function.Injective x)
    (he : ∀ i, (x i).Endpoint) (hp : ∀ i, (x i).prime = q) (hk : ∀ i, (x i).k = k)
    (hf : ∀ i, (x i).f = m) :
    Function.Injective (fun i => ((x i).h, (x i).atLevel (hf i))) := by
  intro i j h
  exact hx ((x i).boundary_ext (x j) (he i) (he j)
    ((hp i).trans (hp j).symm) ((hk i).trans (hk j).symm) (hf i) (hf j) h)

end Boundary

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
