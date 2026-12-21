module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterOrbit
public import OddZeta.V3.CharacterRank
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Inverting the common-level character transform · v3.0.0

This file counts the surviving characters, identifies each one with the
unique primitive index of its sign, and gives explicit inversion on the
noncritical parity component. No conductor-one value is dropped.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Distribution

open Finset DirichletCharacter HurwitzZeta
open scoped Classical

variable {m w : ℕ} [NeZero m]

/-- The surviving part of the character group. -/
abbrev Band (m w : ℕ) := {χ : DirichletCharacter ℂ m // χ (-1) = (-1 : ℂ) ^ (w-1)}

omit [NeZero m] in
/-- A character has the desired sign or its negative. -/
theorem opposite {χ : DirichletCharacter ℂ m} (h : χ (-1) ≠ (-1 : ℂ) ^ (w-1)) :
    χ (-1) = -((-1 : ℂ) ^ (w-1)) := by
  have hs : χ (-1) ^ 2 = ((-1 : ℂ) ^ (w-1)) ^ 2 := by
    rw [← map_pow, neg_one_sq, map_one, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_left h

/-- Exactly half of all characters have the given sign, provided the
two signs on the group are distinct. -/
theorem band_card (w : ℕ) (hm : (-1 : ZMod m) ≠ 1) :
    2 * Fintype.card (Band m w) = m.totient := by
  let ε := (-1 : ℂ) ^ (w-1)
  have he : ε * ε = 1 := by
    rw [← pow_two, show ε = (-1 : ℂ) ^ (w-1) from rfl, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hh (χ : DirichletCharacter ℂ m) :
      (if χ (-1) = ε then (2 : ℂ) else 0) = 1 + ε * χ (-1) := by
    split
    next h => rw [h, he]; norm_num
    next h => rw [opposite h, mul_neg, he, add_neg_cancel]
  have hs := congrArg (fun f : DirichletCharacter ℂ m → ℂ => ∑ χ, f χ) (funext hh)
  change (∑ χ : DirichletCharacter ℂ m, if χ (-1) = ε then (2 : ℂ) else 0) =
    (∑ χ : DirichletCharacter ℂ m, (1 + ε * χ (-1))) at hs
  rw [← sum_filter, sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum,
    sum_characters_eq_zero ℂ hm, mul_zero, add_zero, sum_const, card_univ, nsmul_eq_mul,
    mul_one, ← Nat.card_eq_fintype_card, card_eq_totient_of_hasEnoughRootsOfUnity,
    ← Fintype.card_subtype, mul_comm] at hs
  apply Nat.cast_injective (R := ℂ)
  rw [Nat.cast_mul, Nat.cast_ofNat]
  exact hs

/-- The finite inverse transform on the sign component. -/
theorem inversion (a : (ZMod m)ˣ) (w : ℕ) :
    ∑ χ : Band m w, χ.val a * response χ.val w =
      (m.totient : ℂ) * projected w a.val := by
  let F (χ : DirichletCharacter ℂ m) :=
    ∑ b : (ZMod m)ˣ, χ⁻¹ b * projected w (a.val * b.val)
  have ht : ∑ χ : Band m w, χ.val a * response χ.val w =
      ∑ χ : DirichletCharacter ℂ m, F χ := by
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
    · intro χ hχ
      exact parity_miss (fun he => hχ ⟨⟨χ, he⟩, rfl⟩) a
    · intro χ
      exact (parity_match χ.property a).symm
  rw [ht]
  unfold F
  rw [sum_comm]
  have hh (b : (ZMod m)ˣ) : (∑ χ : DirichletCharacter ℂ m, χ⁻¹ b) =
      if b = 1 then (m.totient : ℂ) else 0 := by
    refine (Equiv.sum_comp (Equiv.inv (DirichletCharacter ℂ m)) (fun χ => χ b)).trans ?_
    simp only [sum_characters_eq, Units.val_eq_one]
  simp only [← sum_mul, hh, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true,
    Units.val_one, mul_one]

/-- The conductor is positive at every nonzero level. -/
theorem conductor_ne (χ : DirichletCharacter ℂ m) : χ.conductor ≠ 0 :=
  fun h => NeZero.ne m (zero_dvd_iff.mp (h ▸ χ.conductor_dvd_level))

omit [NeZero m] in
/-- Induction preserves the value at minus one. -/
theorem primitive_sign (χ : DirichletCharacter ℂ m) : χ.primitiveCharacter (-1) = χ (-1) := by
  have hh := changeLevel_eq_cast_of_dvd χ.primitiveCharacter χ.conductor_dvd_level (-1)
  rw [χ.changeLevel_primitiveCharacter, Units.val_neg, Units.val_one, ZMod.cast_neg
    χ.conductor_dvd_level, ZMod.cast_one χ.conductor_dvd_level] at hh
  exact hh.symm

/-- The primitive index corresponding to a common-level character. -/
def index (hw : 1 < w) (χ : Band m w) : Index where
  j := w
  f := χ.val.conductor
  χ := χ.val.primitiveCharacter
  hj := Nat.zero_lt_of_lt hw
  hf := Nat.pos_of_ne_zero (conductor_ne χ.val)
  prim := χ.val.primitiveCharacter_isPrimitive
  parity := (primitive_sign χ.val).trans χ.property
  regular := Or.inr hw.ne'

/-- Distinguished embedding of one degree into the primitive list. -/
theorem index_injective (hw : 1 < w) : Function.Injective (index (m := m) hw) := by
  intro χ ψ he
  let recover : Index → DirichletCharacter ℂ m := fun i =>
    if h : i.f ∣ m then changeLevel h i.χ else 1
  have hr (η : Band m w) : recover (index hw η) = η.val := by
    simp only [recover, index, dite_eq_left η.val.conductor_dvd_level, changeLevel_primitiveCharacter]
  exact Subtype.ext ((hr χ).symm.trans ((congrArg recover he).trans (hr ψ)))

/-- Every primitive index of the prescribed weight and dividing
conductor is obtained uniquely. -/
theorem index_onto (i : Index) (h : i.f ∣ m) (hw : 1 < i.j) :
    ∃ χ : Band m i.j, index hw χ = i := by
  let χ := changeLevel h i.χ
  have he : χ (-1) = i.χ (-1) := by
    have hh := changeLevel_eq_cast_of_dvd i.χ h (-1)
    rw [Units.val_neg, Units.val_one, ZMod.cast_neg h, ZMod.cast_one h] at hh
    exact hh
  let η : Band m i.j := ⟨χ, he.trans i.parity⟩
  refine ⟨η, primitive_inj χ.conductor_dvd_level h rfl ?_⟩
  exact χ.changeLevel_primitiveCharacter

/-- The multiplier on the surviving character, in the coefficient field. -/
def scalar (χ : Band m w) : AlgNumbers :=
  let : NeZero χ.val.conductor := ⟨conductor_ne χ.val⟩
  ⟨multiplier χ.val.primitiveCharacter m w, multiplier_mem χ.val.primitiveCharacter m w⟩

/-- At a higher weight all the normalizations are nonzero. -/
theorem scalar_ne (hw : 1 < w) (χ : Band m w) : scalar χ ≠ 0 := by
  let : NeZero χ.val.conductor := ⟨conductor_ne χ.val⟩
  intro h
  exact multiplier_ne χ.val.primitiveCharacter_isPrimitive χ.val.conductor_dvd_level hw
    (congrArg Subtype.val h)

/-- Complete diagonal formula for each surviving character. -/
theorem response_eq (hw : 1 < w) (χ : Band m w) :
    response χ.val w = (scalar χ : ℂ) * (index hw χ).value := by
  let : NeZero χ.val.conductor := ⟨conductor_ne χ.val⟩
  have h := euler χ.val.primitiveCharacter_isPrimitive χ.val.conductor_dvd_level hw
  rw [χ.val.changeLevel_primitiveCharacter] at h
  exact h

end OddZeta.V3.Character.Distribution

#lint+ docBlameThm

