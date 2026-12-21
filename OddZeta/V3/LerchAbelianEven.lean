module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchAbelianCharacters
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Counting the even nonprincipal characters at a common level · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Abelian

open Finset
open scoped Classical

open Primitive


open DirichletCharacter

variable {N : ℕ} [NeZero N]

/-- Characters of the unit group modulo the sign. -/
def evenGroup (N : ℕ) [NeZero N] : Subgroup (DirichletCharacter ℂ N) :=
  (MulChar.subgroupOrderIsoSubgroupMulChar (ZMod N) ℂ
    (Subgroup.zpowers (-1 : (ZMod N)ˣ))).ofDual

/-- The even group has index two when the level is larger than two. -/
theorem card_even (hn : 2 < N) : Nat.card (evenGroup N) = N.totient / 2 := by
  have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr (by omega)
  let H := Subgroup.zpowers (-1 : (ZMod N)ˣ)
  have hH : Nat.card H = 2 := by
    rw [Nat.card_zpowers,Units.orderOf_neg_one,ZMod.ringChar_zmod_n,ite_eq_right hn.ne']
  have he := H.card_eq_card_quotient_mul_card_subgroup
  rw [hH,Nat.card_eq_fintype_card,ZMod.card_units_eq_totient] at he
  rw [evenGroup,MulChar.card_subgroupOrderIsoSubgroupMulChar,he,Nat.mul_div_cancel _ (by decide : 0 < 2)]

/-- The nonprincipal members of the even group. -/
abbrev Regular (N : ℕ) [NeZero N] := {χ : evenGroup N // χ ≠ 1}

/-- Their number agrees exactly with the Dirichlet unit rank. -/
theorem regular_card (hn : 2 < N) :
    Fintype.card (Regular N) = NumberField.Units.rank (cyclo N) := by
  rw [cyclo_rank hn,← card_even hn, Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype_compl (fun χ : evenGroup N ↦ χ = 1)).trans
    (congrArg (Fintype.card (evenGroup N) - ·) (Fintype.card_subtype_eq 1))

/-- A regular character induces the correctly normalized primitive index. -/
def index (χ : Regular N) : WeightOne := by
  let ψ := χ.val.val
  have he : ψ (-1) = 1 :=
    (MulChar.mem_subgroupOrderIsoSubgroupMulChar_iff.mp χ.val.property) _
      (Subgroup.mem_zpowers (-1 : (ZMod N)ˣ))
  have hp : ψ.primitiveCharacter (-1) = 1 := by
    have ht := ψ.primitiveCharacter_apply_of_isCoprime (a := -1) ⟨-1,0,by ring⟩
    simpa only [Int.cast_neg,Int.cast_one,he] using ht
  have hψ : ψ.primitiveCharacter ≠ 1 := by
    intro ht
    have hu := ψ.changeLevel_primitiveCharacter
    rw [ht,map_one] at hu
    exact χ.property (Subtype.ext hu.symm)
  exact ⟨⟨1,ψ.conductor,ψ.primitiveCharacter,one_pos,Nat.pos_of_ne_zero ψ.conductor_ne_zero,
    ψ.primitiveCharacter_isPrimitive,by simpa using hp,.inl hψ⟩,rfl⟩

/-- The conductor of each recovered primitive character divides the level. -/
theorem index_dvd (χ : Regular N) : (index χ).val.f ∣ N :=
  χ.val.val.conductor_dvd_level

/-- Only the character is induced back to the common field. Its analytic
period and its Gauss normalization stay at the primitive conductor. -/
theorem index_recovers (χ : Regular N) :
    changeLevel (index_dvd χ) (index χ).val.χ = χ.val.val :=
  χ.val.val.changeLevel_primitiveCharacter

end OddZeta.V3.Lerch.Abelian
end

#lint+ docBlameThm
