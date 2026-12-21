module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaMotionGrouping
import Mathlib.Tactic.Positivity

/-! # Exactly which endpoints contribute to a character block · v3.0.0

A reduced fraction occurs once for every endpoint whose level
is divisible by its denominator. The resulting bijection allows
one to use the point independence theorem with its original list
of endpoints and without any choice of representatives.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta

variable {I : Type} {q : I → ℕ} {J : I → Type}

/-- The rational label belongs to the open unit interval. -/
theorem ratio_bounds {n : ℕ} (a : Slot n) : 0 < ratio a ∧ ratio a < 1 := by
  obtain ⟨ha,hb⟩ := index_bounds a
  have hn : 0 < (n : ℚ) := Nat.cast_pos.mpr (ha.trans hb)
  exact ⟨div_pos (Nat.cast_pos.mpr ha) hn, (div_lt_one hn).mpr (Nat.cast_lt.mpr hb)⟩

/-- A label is present exactly at the positive multiples of its denominator. -/
theorem occurs_iff {a : ℚ} (ha : 0 < a) (hb : a < 1) {n : ℕ} (hn : 0 < n) :
    (∃ r : Slot n, ratio r = a) ↔ a.den ∣ n := by
  constructor
  · rintro ⟨r,rfl⟩
    exact ratio_den r
  rintro ⟨k,hk⟩
  let m := a.num.toNat * k
  have hh : 0 < a.num := by
    have hq : 0 < (a.num : ℚ) := by
      rw [← Rat.mul_den_eq_num]
      exact mul_pos ha (Nat.cast_pos.mpr a.den_pos)
    exact_mod_cast hq
  have he : (m : ℚ) = a * n := by
    rw [hk, Nat.cast_mul a.den, ← mul_assoc, Rat.mul_den_eq_num]
    unfold m
    rw [Nat.cast_mul, ← Int.cast_natCast, Int.toNat_of_nonneg hh.le]
  have hp := Nat.cast_pos (α := ℚ) |>.mpr hn
  have hm : 0 < m := Nat.cast_pos (α := ℚ) |>.mp (by rw [he]; exact mul_pos ha hp)
  have hlt : m < n := (Nat.cast_lt (α := ℚ)).mp (by
    rw [he]
    exact (mul_lt_of_lt_one_left hp hb))
  refine ⟨⟨m-1,by omega⟩,?_⟩
  have hi : index (⟨m-1,by omega⟩ : Slot n) = m := Nat.sub_add_cancel hm
  rw [ratio, hi, he, mul_div_cancel_right₀ _ hp.ne']

/-- Endpoints projected to the primitive part of denominator d. -/
abbrev Endpoints (q : I → ℕ) (J : I → Type) (d : ℕ) :=
  {p : Σ i, J i // d ∣ q p.1}

/-- Forgetting the residue gives precisely the list of endpoints
projecting to this primitive factor, each taken once. -/
def copiesEquiv (hq : ∀ i, 0 < q i) (a : Fractions q J) :
    Copies a ≃ Endpoints q J a.val.den := by
  have hd (u : Copies a) : a.val.den ∣ q u.val.1 := by
    rw [← congrArg Subtype.val u.property]
    exact ratio_den u.val.2.2
  refine Equiv.ofBijective (fun u => ⟨⟨u.val.1,u.val.2.1⟩,hd u⟩) ⟨?_,?_⟩
  · rintro ⟨⟨i,j,r⟩,hr⟩ ⟨⟨k,l,s⟩,hs⟩ he
    have hp : (⟨i,j⟩ : Σ i, J i) = ⟨k,l⟩ := congrArg Subtype.val he
    cases hp
    have heq : ratio r = ratio s := congrArg Subtype.val (hr.trans hs.symm)
    cases ratio_injective heq
    rfl
  · rintro ⟨⟨i,j⟩,hi⟩
    have hb : 0 < a.val ∧ a.val < 1 := by
      obtain ⟨u,hu⟩ := a.property
      rw [← hu]
      exact ratio_bounds u.2.2
    obtain ⟨r,hr⟩ := (occurs_iff hb.1 hb.2 (hq i)).mpr hi
    exact ⟨⟨⟨i,j,r⟩,Subtype.ext hr⟩,rfl⟩
end OddZeta.V3.Beta

#lint+ docBlameThm
