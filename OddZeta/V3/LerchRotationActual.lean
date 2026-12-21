module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchRotationRealizes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Realization of the prime action on every radical circle · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Rotation

open Finset
open scoped Classical

open ZMod Ordinary


open Primitive
variable {V P : Type} [AddCommGroup V] [Module ℂ V] {D : Places V P}
    {g : Gamma} {L : V →ₗ[ℂ] V} {J : Finset Index} {q : Nat.Primes}

/-- Formula for the phase change on an individual argument. -/
theorem turn_radical (i : Index) (b : i.Phases) :
    i.radical (i.turn b) =
      stdAddChar (2 : ZMod i.level) * radial i.p i.level * phaseRoot b.1 b.2 := by
  have hb : i.turn b = (b.1,b.2 + 2) := rfl
  rw [hb]
  change radial i.p i.level * phaseRoot b.1 (b.2 + 2) = _
  rw [phaseRoot,phaseRoot,AddChar.map_add_eq_mul]
  ring

/-- A rotation of the positive radial branch acts by the given turn on the
whole fiber, since the remaining factor is a root of unity. -/
theorem Realizes.radical (h : Realizes D g L) (hg : FixAbelian g) (i : Index)
    (hg' : g (rad i.p i.level) =
      ph (if i.prime = q then (2 : ZMod i.level) else 0) * rad i.p i.level)
    (b : i.Phases) :
    L (D.v (1 - i.radical b)) =
      D.v (1 - i.radical (if i.prime = q then i.turn b else b)) := by
  let z : AlgNumbers := ⟨phaseRoot b.1 b.2,phaseRoot_mem _ _⟩
  have hz : z ^ (i.level * i.f) = 1 := by
    apply Subtype.ext
    change phaseRoot b.1 b.2 ^ (i.level * i.f) = 1
    rw [pow_mul,phaseRoot_pow,phase_pow_period]
  let y := 1 - rad i.p i.level * z
  have hy : y ≠ 0 := by
    intro he
    have hx : 1 - i.radical b = 0 := congrArg Subtype.val he
    exact (i.radical_data b).2.2.ne (by rw [← sub_eq_zero.mp hx,norm_one])
  change L (D.v (y : ℂ)) = _
  rw [h _ hy]
  unfold y
  rw [map_sub,map_one,map_mul,hg',hg z (abelian_root hz)]
  by_cases hq : i.prime = q
  · rw [ite_eq_left hq,ite_eq_left hq,turn_radical]
    rfl
  · rw [ite_eq_right hq,ite_eq_right hq,phase_zero,one_mul]
    rfl

/-- The abelian subspace needed by the rank argument only requires endpoint
classes and rational prime directions. -/
def elementary (v : ℂ → V) : Submodule AlgNumbers V :=
  Submodule.span AlgNumbers
    ({z | ∃ x, EndpointArgument x ∧ z = v (1 - x)} ∪
      Set.range (fun q : Nat.Primes ↦ v (q.val : ℂ)))

/-- The indicated span is fixed pointwise. -/
theorem Realizes.elementary (h : Realizes D g L) (hg : FixAbelian g)
    {z : V} (hz : z ∈ elementary D.v) : L z = z := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨x,hx,rfl⟩|⟨q,rfl⟩
    · exact h.endpoint hg hx
    · exact h.prime q
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add,hx,hy]
  | smul a x _ hx => rw [L.map_smul_of_tower,hx]

/-- Every system of places can be restricted to the classes used by the
argument, with precisely the same two endpoint matrices. -/
def restrict (D : Places V P) : Places V P := { D with
  space := D.space ⊓ elementary D.v
  arguments := fun {x} hx ↦ ⟨D.arguments hx,Submodule.subset_span (Or.inl ⟨x,hx,rfl⟩)⟩
  primes q := ⟨D.primes q,Submodule.subset_span (Or.inr ⟨q,rfl⟩)⟩
  algebraic := fun hz ↦ D.algebraic hz.1
  finite := fun hz ↦ D.finite hz.1
  unit_span := fun hz ↦ D.unit_span hz.1 }

/-- The simultaneous doubled rotations give all parts of the action used in
the eigenvalue proof, without any a priori Kummer rank assumption. -/
def action (U : Universal D.v) (J : Finset Index) : Action J (restrict D) := by
  choose g hg using simultaneous J
  choose L hL using fun q ↦ realizes U (g q)
  refine ⟨L,fun q _ hz ↦ (hL q).elementary (hg q).1 hz.2,?_,?_⟩
  · intro i hi _ b
    have h := (hL i.prime).radical (hg i.prime).1 i ((hg i.prime).2 i hi) b
    rw [ite_eq_left rfl] at h
    exact h
  · intro i hi _ q hq b
    have h := (hL q).radical (hg q).1 i ((hg q).2 i hi) b
    rw [ite_eq_right hq] at h
    exact h

end OddZeta.V3.Lerch.Rotation
end

#lint+ docBlameThm
