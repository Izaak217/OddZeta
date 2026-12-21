module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreValuation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreDuplication · v3.0.0

At the first double, cancel (p−1)² before taking valuations. The
remaining numerator is odd and the denominator a multiple of four.
Every subsequent doubling decreases the valuation by two.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre

variable {p q l : ℕ}


/-- Rational duplication map in the scaled coordinate. -/
def twiceX (p : ℕ) (x : ℚ) : ℚ := (x^2-parameter p)^2 / (4*cubic p x)

/-- The duplication map at the rational starting abscissa. -/
theorem twiceX_eq (hp : 1 < p) (hl : 1 < l) :
    twiceX p (abscissa p l) =
      ((p:ℚ)*l^2-1)^2 / (4*p*l*((p:ℚ)*l-1)*((l:ℚ)-1)) := by
  have hp' : (1:ℚ) < p := by exact_mod_cast hp
  have hl' : (1:ℚ) < l := by exact_mod_cast hl
  have h₁ := sub_pos.mpr hl'
  have h₂ := sub_pos.mpr (one_lt_mul_of_lt_of_le hp' hl'.le)
  rw [twiceX,cubic_abscissa (by omega) (by omega)]
  unfold abscissa parameter radicand
  field_simp
  ring

/-- Cancel the common factor when l = 1 + (p−1)n. -/
theorem twiceX_cancel (hp : 1 < p) (hl : 1 < l)
    {n : ℕ} (hn : l-1 = (p-1)*n) :
    twiceX p (abscissa p l) =
      ((1+p*n*(l+1):ℕ):ℚ)^2 / (4*((p*l*(1+p*n)*n:ℕ):ℚ)) := by
  have hp' : (1:ℚ) < p := by exact_mod_cast hp
  have he := congrArg (Nat.cast : ℕ → ℚ) hn
  rw [Nat.cast_sub hl.le,Nat.cast_mul,Nat.cast_sub hp.le,Nat.cast_one] at he
  have h₁ : (p:ℚ)*l-1 = (p-1)*(1+p*n) := by
    linear_combination (p:ℚ) * he
  have h₂ : (p:ℚ)*l^2-1 = (p-1)*(1+p*n*(l+1)) := by
    linear_combination (p:ℚ) * (l+1) * he
  have h₃ : ((p:ℚ)-1)^2 ≠ 0 := pow_ne_zero _ (sub_pos.mpr hp').ne'
  rw [twiceX_eq hp hl,h₂,h₁,he,mul_pow]
  push_cast
  rw [show (4:ℚ)*p*l*((p-1)*(1+p*n))*((p-1)*n) =
    (p-1)^2 * (4*(p*l*(1+p*n)*n)) by ring]
  rw [mul_div_mul_left _ _ h₃]

/-- The initial double has strictly negative 2-adic valuation. -/
theorem first_negative (hp : 1 < p) (hl : 1 < l) (ho : Odd l)
    (hc : l ≡ 1 [MOD p-1]) : padicValRat 2 (twiceX p (abscissa p l)) ≤ -2 := by
  obtain ⟨n,hn⟩ := (Nat.modEq_iff_dvd' hl.le).mp hc.symm
  have hn' : n ≠ 0 := by
    intro he
    rw [he,mul_zero] at hn
    omega
  have hodd : Odd (1+p*n*(l+1)) := by
    rw [add_comm 1]
    exact (Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr ho) |>.mul_left (p*n)).add_odd odd_one
  have h4 : padicValRat 2 4 = 2 := by
    rw [show (4:ℚ) = 2^2 by norm_num,padicValRat.pow]
    have h2 := padicValRat.self (p := 2) (by decide)
    norm_num at h2 ⊢
    exact h2
  rw [twiceX_cancel hp hl hn,padicValRat.div (by positivity) (by positivity),
    padicValRat.pow,val_nat hodd.not_two_dvd_nat,
    padicValRat.mul (by positivity) (by positivity),h4]
  have := zero_le_padicValRat_of_nat (p := 2) (p*l*(1+p*n)*n)
  omega

/-- In the region of negative valuation the curve is away from the
2-torsion and every new double has valuation smaller by exactly two. -/
theorem negative_step (hp : 1 < p) (ho : Odd p)
    {x : ℚ} (hx : padicValRat 2 x < 0) :
    cubic p x ≠ 0 ∧ padicValRat 2 (twiceX p x) = padicValRat 2 x - 2 := by
  have hx' : x ≠ 0 := fun h => by simp [h] at hx
  have hm : parameter p ≠ 0 := by unfold parameter; positivity
  have hv : padicValRat 2 (parameter p) = 0 := by
    rw [parameter,padicValRat.inv,val_nat ho.not_two_dvd_nat,neg_zero]
  obtain ⟨ha,ha'⟩ := val_sub_left (q := 2) hx' one_ne_zero (by rwa [padicValRat.one])
  obtain ⟨hb,hb'⟩ := val_sub_left (q := 2) hx' hm (by rwa [hv])
  obtain ⟨hc,hc'⟩ := val_sub_left (q := 2) (pow_ne_zero 2 hx') hm
    (by rw [hv,padicValRat.pow]; norm_num; omega)
  have hd : cubic p x ≠ 0 := mul_ne_zero (mul_ne_zero hx' ha) hb
  refine ⟨hd,?_⟩
  rw [twiceX,padicValRat.div (pow_ne_zero _ hc) (mul_ne_zero (by norm_num) hd),
    padicValRat.pow,hc',padicValRat.pow,padicValRat.mul (by norm_num) hd,
    cubic,padicValRat.mul (mul_ne_zero hx' ha) hb,padicValRat.mul hx' ha,ha',hb',
    show (4:ℚ) = 2^2 by norm_num,padicValRat.pow]
  have h2 := padicValRat.self (p := 2) (by decide)
  norm_num at h2 ⊢
  omega


end OddZeta.V3.Legendre

#lint+ docBlameThm
