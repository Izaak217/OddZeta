module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreCurve
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreValuation · v3.0.0

Valuations of nonzero rational differences and the triangular
valuation table of the explicit square classes.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre

variable {p q l : ℕ}


/-- An integer indivisible by q has valuation zero. -/
theorem val_nat {n : ℕ} (h : ¬q ∣ n) : padicValRat q n = 0 := by
  rw [padicValRat.of_nat,multiplicity_eq_zero_of_not_dvd h, Nat.cast_zero]

/-- The useful special case of a positive integer below the prime. -/
theorem val_small {n : ℕ} (hn : 0 < n) (hlt : n < q) :
    padicValRat q n = 0 :=
  val_nat (Nat.not_dvd_of_pos_of_lt hn hlt)

/-- One less than an integer below q, computed in the rational field. -/
theorem val_small_sub {n : ℕ} (hn : 1 < n) (hlt : n ≤ q) :
    padicValRat q ((n:ℚ)-1) = 0 := by
  rw [← Nat.cast_one (R := ℚ),← Nat.cast_sub hn.le]
  exact val_small (by omega) (by omega)

/-- An unequal pair of valuations gives a nonzero difference whose
valuation is that of the first term when this one is smaller. -/
theorem val_sub_left [Fact q.Prime] {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : padicValRat q a < padicValRat q b) :
    a-b ≠ 0 ∧ padicValRat q (a-b) = padicValRat q a := by
  have hn : a-b ≠ 0 := sub_ne_zero.mpr (fun he => h.ne (congrArg _ he))
  refine ⟨hn,?_⟩
  rw [sub_eq_add_neg] at hn ⊢
  exact padicValRat.add_eq_of_lt hn ha (neg_ne_zero.mpr hb) (by rwa [padicValRat.neg])

/-- The symmetric rule for the second term. -/
theorem val_sub_right [Fact q.Prime] {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : padicValRat q b < padicValRat q a) :
    a-b ≠ 0 ∧ padicValRat q (a-b) = padicValRat q b := by
  obtain ⟨hn,hv⟩ := val_sub_left hb ha h
  rw [← neg_sub b a, padicValRat.neg]
  exact ⟨neg_ne_zero.mpr hn,hv⟩

/-- The valuation formula at an arbitrary prime for the rational radicand. -/
theorem val_radicand [Fact q.Prime] (hp : 1 < p) (hl : 1 < l) :
    padicValRat q (radicand p l) =
      padicValRat q ((l:ℚ)-1) + padicValRat q ((p:ℚ)*l-1) -
      (padicValRat q p + 3*padicValRat q l) := by
  have hp' : (1:ℚ) < p := by exact_mod_cast hp
  have hl' : (1:ℚ) < l := by exact_mod_cast hl
  have h₁ := sub_pos.mpr hl'
  have h₂ := sub_pos.mpr (one_lt_mul_of_lt_of_le hp' hl'.le)
  rw [radicand,padicValRat.div (by positivity) (by positivity),
    padicValRat.mul h₁.ne' h₂.ne',padicValRat.mul (by positivity) (by positivity),
    padicValRat.pow]
  norm_num

/-- At its own prime the new radicand has odd valuation −3. -/
theorem val_fresh (hp : 1 < p) (hl : l.Prime) (hpl : p < l) :
    padicValRat l (radicand p l) = -3 := by
  let : Fact l.Prime := ⟨hl⟩
  have hl' := hl.one_lt
  have h₀ := val_small (Nat.zero_lt_of_lt hp) hpl
  have hm : padicValRat l ((p:ℚ)*l) = 1 := by
    rw [padicValRat.mul (by positivity) (by positivity),h₀,padicValRat.self hl']
    norm_num
  have hn := val_sub_right (q := l) (a := (p:ℚ)*l) (by positivity) one_ne_zero
    (by rw [hm,padicValRat.one]; decide)
  rw [val_radicand hp hl',val_small_sub hl' le_rfl,hn.2,h₀,padicValRat.self hl']
  norm_num

/-- Every earlier radicand is a unit at a prime beyond p times its index. -/
theorem val_earlier (hp : 1 < p) (hl : 1 < l) (hq : q.Prime) (hlq : p * l < q) :
    padicValRat q (radicand p l) = 0 := by
  let : Fact q.Prime := ⟨hq⟩
  have hpq : p < q := lt_of_le_of_lt (Nat.le_mul_of_pos_right p (by omega)) hlq
  have hlq' : l < q := lt_of_le_of_lt (Nat.le_mul_of_pos_left l (by omega)) hlq
  rw [val_radicand hp hl,val_small_sub hl hlq'.le,← Nat.cast_mul,
    val_small_sub (one_lt_mul_of_lt_of_le hp hl.le) hlq.le,
    val_small (by omega) hpq,val_small (by omega) hlq']
  norm_num


end OddZeta.V3.Legendre

#lint+ docBlameThm
