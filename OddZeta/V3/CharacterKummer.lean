module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterIntegral
import Mathlib.Tactic.Positivity

/-! # Kummer reduction on the restricted Galois group · v3.0.0

Roots and their conjugates live in the algebraic closure. The radical
chosen at one level may differ from any other choice by a deck element.
The resulting cochains differ by the actual cyclotomic coboundary.
This works on an arbitrary subgroup of the absolute Galois group.

The saturation condition below is relative to this subgroup. The source
may have torsion. In particular the argument does not discard the roots
of unity in a complex number field.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Kummer

open IntegralExtension PrimeLogs

variable {H : Subgroup Gamma} {B : Type} [AddCommGroup B]

/-- The source is written additively. Its image in the multiplicative group
is closed under extracting dyadic roots that are fixed by the given subgroup. -/
structure Source (H : Subgroup Gamma) (B : Type) [AddCommGroup B] where
  /-- The embedding into the algebraic numbers. -/
  val : B → AlgNumbers
  /-- Multiplicative identity. -/
  zero : val 0 = 1
  /-- Multiplication of the represented numbers. -/
  add : ∀ x y, val (x + y) = val x * val y
  /-- Faithfulness, including on torsion. -/
  inj : Function.Injective val
  /-- Each source element belongs to the fixed field. -/
  fixed : ∀ x (g : H), g.val (val x) = val x
  /-- Closure under roots inside the fixed field. -/
  closed : ∀ (a : ℕ), 0 < a → ∀ x r, r ^ (2 ^ a) = val x →
    (∀ g : H, g.val r = r) → ∃ y, val y = r

/-- Every deck element is killed by the degree of its cover. -/
theorem deck_pow (a : ℕ) (u : ℤ_[2]) : deck a u ^ 2 ^ a = 1 := by
  rw [deck, ← pow_mul, mul_comm, pow_mul, (unity_primitive a).pow_eq_one, one_pow]

/-- Deck transformations are invertible. -/
theorem deck_ne (a : ℕ) (u : ℤ_[2]) : deck a u ≠ 0 := by
  intro h
  have he := deck_pow a u
  rw [h, zero_pow (by positivity : 2 ^ a ≠ 0)] at he
  exact zero_ne_one he

/-- Any two nonzero roots in the same fibre differ by a deck transformation. -/
theorem deck_transitive {a : ℕ} {x r t : AlgNumbers}
    (hx : x ≠ 0) (hr : r ^ 2 ^ a = x) (ht : t ^ 2 ^ a = x) :
    ∃ u : ℤ_[2], t = deck a u * r := by
  have hn : r ≠ 0 := by
    rintro rfl
    rw [zero_pow (by positivity : 2 ^ a ≠ 0)] at hr
    exact hx hr.symm
  have he : (t / r) ^ (2 ^ a) = 1 := by rw [div_pow, ht, hr, div_self hx]
  obtain ⟨k, _, hk⟩ := (unity_primitive a).eq_pow_of_pow_eq_one he
  exact ⟨k, (div_eq_iff hn).mp (hk.symm.trans (deck_nat a k).symm)⟩

namespace Source

variable (S : Source H B)

/-- The image of every element is nonzero. -/
theorem ne (x : B) : S.val x ≠ 0 := by
  intro h
  have e := S.add x (-x)
  rw [add_neg_cancel, S.zero, h, zero_mul] at e
  exact one_ne_zero e

/-- A dyadic multiple in the additive group is a power in the fixed field. -/
theorem multiple (x : B) (a : ℕ) :
    S.val (((2 : ℤ) ^ a) • x) = S.val x ^ (2 ^ a) := by
  have h (n : ℕ) : S.val (n • x) = S.val x ^ n := by
    induction n with
    | zero => rw [zero_smul, S.zero, pow_zero]
    | succ n ih => rw [succ_nsmul, S.add, ih, pow_succ]
  simpa only [← Nat.cast_ofNat (R := ℤ) (n := 2), ← Nat.cast_pow, natCast_zsmul] using h (2 ^ a)

/-- A representative at level a, using an arbitrary lift of its finite
cochain to dyadic integers. -/
def Represents (x : B) (a : ℕ) (z : H → ℤ_[2]) : Prop :=
  ∃ r : AlgNumbers, r ^ (2 ^ a) = S.val x ∧ ∀ g : H, g.val r = deck a (z g) * r

/-- A root exists in the algebraic closure and supplies a representative. -/
theorem exists_rep (x : B) (a : ℕ) : ∃ z, S.Represents x a z := by
  let : IsAlgClosed AlgNumbers := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (S.val x) (by positivity : 0 < 2 ^ a)
  choose z hz using fun g : H => deck_transitive (S.ne x) hr
    (show g.val r ^ 2 ^ a = S.val x by rw [← map_pow, hr, S.fixed])
  exact ⟨z, r, hr, hz⟩

/-- A change of root produces the cyclotomic coboundary at this level. -/
theorem unique {x : B} {a : ℕ} {z z' : H → ℤ_[2]}
    (hz : S.Represents x a z) (hz' : S.Represents x a z') :
    reduced H 1 a z = reduced H 1 a z' := by
  obtain ⟨r, hr, eg⟩ := hz
  obtain ⟨t, ht, fg⟩ := hz'
  obtain ⟨u, hu⟩ := deck_transitive (S.ne x) ht hr
  have hn : t ≠ 0 := by
    intro e
    rw [e, zero_pow (by positivity : 2 ^ a ≠ 0)] at ht
    exact S.ne x ht.symm
  unfold reduced
  apply (Submodule.Quotient.eq _).mpr
  refine ⟨PadicInt.toZModPow a u, ?_⟩
  funext g
  have he : deck a ((chi g.val).val * u + z' g) = deck a (z g + u) := by
    apply mul_right_cancel₀ hn
    have h := eg g
    rw [hu, map_mul, deck_galois, fg, ← mul_assoc, ← mul_assoc, ← deck_add, ← deck_add] at h
    exact h
  have h := (deck_eq a _ _).mp he
  change PadicInt.toZModPow a ((chi g.val).val ^ 1 - 1) * PadicInt.toZModPow a u =
    PadicInt.toZModPow a (z g) - PadicInt.toZModPow a (z' g)
  rw [pow_one, map_sub, map_one, sub_mul, one_mul, sub_eq_sub_iff_add_eq_add]
  rw [map_add, map_add, map_mul] at h
  exact h

/-- The finite reduction of the Kummer class. -/
def red (a : ℕ) : B →+ Classes H 1 a where
  toFun x := reduced H 1 a (Classical.choose (S.exists_rep x a))
  map_zero' := by
    have h0 : S.Represents 0 a 0 := by
      refine ⟨1, by rw [one_pow, S.zero], ?_⟩
      intro g
      simp [deck]
    rw [S.unique (Classical.choose_spec (S.exists_rep 0 a)) h0]
    simp [reduced]
    exact ⟨0, map_zero _⟩
  map_add' x y := by
    let z (x : B) := Classical.choose (S.exists_rep x a)
    have hz (x : B) : S.Represents x a (z x) := Classical.choose_spec (S.exists_rep x a)
    have h : S.Represents (x + y) a (z x + z y) := by
      obtain ⟨r, hr, er⟩ := hz x
      obtain ⟨t, ht, et⟩ := hz y
      refine ⟨r * t, by rw [mul_pow, hr, ht, S.add], ?_⟩
      intro g
      rw [map_mul, er, et, Pi.add_apply, deck_add]
      ac_rfl
    rw [S.unique (hz (x + y)) h]
    unfold reduced
    rw [← map_add]
    congr 1
    funext g
    exact map_add _ _ _

/-- Compatibility with any chosen cochain on the radical cover. -/
theorem compatible {x : B} {a : ℕ} {z : H → ℤ_[2]} (hz : S.Represents x a z) :
    S.red a x = reduced H 1 a z :=
  S.unique (Classical.choose_spec (S.exists_rep x a)) hz

/-- A vanishing class has a fixed root. This uses the whole restricted
group, including its cyclotomic action. -/
theorem fixed_root {x : B} {a : ℕ} (h : S.red a x = 0) :
    ∃ r : AlgNumbers, r ^ 2 ^ a = S.val x ∧ ∀ g : H, g.val r = r := by
  obtain ⟨z, hz⟩ := S.exists_rep x a
  rw [S.compatible hz, reduced] at h
  obtain ⟨v, hv⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
  let u : ℤ_[2] := v.val
  have hu : PadicInt.toZModPow a u = v := by rw [show u = (v.val : ℤ_[2]) from rfl,
    map_natCast, ZMod.natCast_zmod_val]
  obtain ⟨r, hr, he⟩ := hz
  refine ⟨r / deck a u, by rw [div_pow, hr, deck_pow, div_one], ?_⟩
  intro g
  have eq : deck a (z g + u) = deck a ((chi g.val).val * u) := by
    apply (deck_eq a _ _).mpr
    have hh : PadicInt.toZModPow a ((chi g.val).val ^ 1 - 1) * v =
        PadicInt.toZModPow a (z g) := congrFun hv g
    rw [map_add, ← hh, map_mul, hu, pow_one, map_sub, map_one, sub_mul, one_mul,
      sub_add_cancel]
  rw [map_div₀, he, deck_galois, ← eq, deck_add, mul_div_mul_left _ _ (deck_ne _ _)]

/-- Injectivity after reduction modulo every positive power of two. -/
theorem injective (a : ℕ) (ha : 0 < a) (x : B) (hx : S.red a x = 0) :
    ∃ y, x = ((2 : ℤ) ^ a) • y := by
  obtain ⟨r, hr, he⟩ := S.fixed_root hx
  obtain ⟨y, hy⟩ := S.closed a ha x r hr he
  exact ⟨y, S.inj (by rw [S.multiple, hy, hr])⟩

end Source

end OddZeta.V3.Character.Kummer

#lint+ docBlameThm

