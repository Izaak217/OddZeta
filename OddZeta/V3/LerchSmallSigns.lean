module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchObstructions
public import OddZeta.V3.CharacterProjection
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The even primitive four-unit characters at conductors 5, 8 and 12 · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open Finset DirichletCharacter

/-- Integer sign table supported at the two pairs ±1 and ±r. -/
def signTable (f r : ℕ) (a : ZMod f) : ℤ :=
  ((if a = 1 then 1 else 0) + (if a = -1 then 1 else 0)) -
  ((if a = r then 1 else 0) + (if a = -(r : ZMod f) then 1 else 0))

/-- Finite checks including a unit distinguishing this character from every proper
conductor. These checks will be discharged at all three explicit conductors. -/
structure ValidSigns (f r : ℕ) : Prop where
  /-- The character takes the value one at one. -/
  unit : signTable f r 1 = 1
  /-- Multiplicativity on the full residue ring. -/
  mul : ∀ a b, signTable f r (a * b) = signTable f r a * signTable f r b
  /-- Zero extension to nonunits. -/
  nonunit : ∀ a, ¬ IsUnit a → signTable f r a = 0
  /-- The character is even. -/
  even : signTable f r (-1) = 1
  /-- The second node is nonzero, so its logarithm is defined. -/
  node : (r : ZMod f) ≠ 0
  /-- There is a negative unit congruent to one at each proper divisor of f. -/
  separates : ∀ d : Fin f, d.val ∣ f → ∃ a : Fin f,
    0 < a.val ∧ a.val.Coprime f ∧ d.val ∣ a.val - 1 ∧ signTable f r a.val = -1

/-- The positive discriminant five. -/
theorem signs_five : ValidSigns 5 2 := by constructor <;> decide

/-- The positive discriminant eight. -/
theorem signs_eight : ValidSigns 8 3 := by constructor <;> decide

/-- The positive discriminant twelve. -/
theorem signs_twelve : ValidSigns 12 5 := by constructor <;> decide

namespace ValidSigns

variable {f r : ℕ}

/-- The integral Dirichlet character defined by the signed pairs. -/
def integral (h : ValidSigns f r) : DirichletCharacter ℤ f where
  toFun := signTable f r
  map_one' := h.unit
  map_mul' := h.mul
  map_nonunit' := h.nonunit

/-- The exact complex Dirichlet character. -/
def character (h : ValidSigns f r) : DirichletCharacter ℂ f :=
  h.integral.ringHomComp (Int.castRingHom ℂ)

/-- Evaluation of the complex character via integers. -/
theorem apply (h : ValidSigns f r) (a : ZMod f) :
    h.character a = (signTable f r a : ℂ) := rfl

/-- These real-valued characters are self-inverse on all residues. -/
theorem inv_apply (h : ValidSigns f r) (a : ZMod f) :
    h.character⁻¹ a = (signTable f r a : ℂ) := by
  rw [← Character.conjugate, h.apply, map_intCast]

/-- The complete character sum is the signed difference of the two pairs of nodes. -/
theorem sum (h : ValidSigns f r) [NeZero f] (F : ZMod f → ℂ) :
    ∑ a, h.character⁻¹ a * F a = (F 1 + F (-1)) - (F r + F (-(r : ZMod f))) := by
  simp only [h.inv_apply, signTable, Int.cast_sub, Int.cast_add, apply_ite (Int.cast (R := ℂ)),
    Int.cast_one, Int.cast_zero, sub_mul, add_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The negative unit at a proper divisor contradicts any factorization through it. -/
theorem primitive (h : ValidSigns f r) [NeZero f] : h.character.IsPrimitive := by
  rw [isPrimitive_def]
  by_contra hne
  have hlt : h.character.conductor < f :=
    lt_of_le_of_ne (Nat.le_of_dvd (NeZero.pos f) h.character.conductor_dvd_level) hne
  obtain ⟨a, ha, hc, hd, hn⟩ :=
    h.separates ⟨h.character.conductor, hlt⟩ h.character.conductor_dvd_level
  let d := h.character.conductor
  have hcast : (a.val : ZMod d) = 1 := by
    obtain ⟨t, ht⟩ := hd
    change a.val - 1 = d * t at ht
    rw [show a.val = d * t + 1 by omega, Nat.cast_add, Nat.cast_mul,
      ZMod.natCast_self, zero_mul, Nat.cast_one, zero_add]
  obtain ⟨hdf, χ, he⟩ := h.character.factorsThrough_conductor
  have hh := changeLevel_eq_cast_of_dvd χ hdf (ZMod.unitOfCoprime a.val hc)
  rw [← he, ZMod.coe_unitOfCoprime, ZMod.cast_natCast hdf, hcast, map_one, h.apply, hn] at hh
  norm_num at hh

/-- The conductor is nontrivial because the second node is distinct from zero. -/
theorem nontrivial (h : ValidSigns f r) : Nontrivial (ZMod f) :=
  ⟨⟨_, _, h.node⟩⟩

/-- The characters are nonprincipal. -/
theorem ne_principal (h : ValidSigns f r) [NeZero f] :
    h.character ≠ 1 := by
  intro he
  have hf := eq_one_iff_conductor_eq_one.mp he
  have hp : h.character.conductor = f := h.primitive
  exact (ZMod.nontrivial_iff.mp h.nontrivial) (hp.symm.trans hf)

/-- The corresponding actual index of the noncritical benchmark at weight one. -/
def index (h : ValidSigns f r) [NeZero f] : Character.Index where
  j := 1
  f := f
  χ := h.character
  hj := by norm_num
  hf := NeZero.pos f
  prim := h.primitive
  parity := by rw [h.apply, h.even]; norm_num
  regular := .inl h.ne_principal

end ValidSigns

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
