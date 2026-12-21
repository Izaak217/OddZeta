module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveReadings
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two opposite primitive square phases at a multiple of four · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


open Ordinary
variable {V : Type} [AddCommGroup V] [Module ℂ V] {v : ℂ → V}
    {q : Nat.Primes} {ℓ m e Q : ℕ} [NeZero e] [NeZero Q] {b : ZMod Q} {x : ℂ}

/-- The antipode is obtained after half of a positive even period. -/
theorem power_half (hm : 0 < m) (he : Even m) (ho : orderOf x = m) :
    x ^ (m / 2) = -1 := by
  have hd := he.two_dvd
  have ht : (x ^ (m / 2)) ^ 2 = 1 := by
    rw [← pow_mul,show m / 2 * 2 = m by omega,← ho,pow_orderOf_eq_one]
  apply (sq_eq_one_iff.mp ht).resolve_left
  intro h
  have hs := orderOf_dvd_of_pow_eq_one h
  rw [ho] at hs
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hs

/-- Negating a phase of order divisible by four preserves its exact order. -/
theorem opposite_order (hd : 4 ∣ m) (ho : orderOf x = m) : orderOf (-x) = m := by
  have he : Even m := even_iff_two_dvd.mpr (by omega)
  apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (by rw [he.neg_pow,← ho,pow_orderOf_eq_one]))
  let d := orderOf (-x)
  have ht : x ^ (d * 2) = 1 := by
    rw [Nat.mul_comm d 2,pow_mul,← neg_sq x,← pow_mul, Nat.mul_comm 2 d,pow_mul,
      show (-x) ^ d = 1 from pow_orderOf_eq_one _,one_pow]
  have hs := orderOf_dvd_of_pow_eq_one ht
  rw [ho] at hs
  have he' : Even d := even_iff_two_dvd.mpr (by have := hd.trans hs; omega)
  have hu : (-x) ^ d = 1 := pow_orderOf_eq_one _
  rw [he'.neg_pow] at hu
  rw [← ho]
  exact orderOf_dvd_of_pow_eq_one hu

omit [NeZero e] in
/-- Negate any even-order label without changing the ambient modulus. -/
theorem label_negate (hm : 0 < m) (he : Even m) (ho : labelOrder e b = m) :
    ∃ a : ZMod Q, label e a = -label e b := by
  refine ⟨(m / 2) • b + b, ?_⟩
  have hs := power_half hm he (show orderOf (label e b) = m from ho)
  rw [label,AddChar.map_add_eq_mul,AddChar.map_nsmul_eq_pow,mul_pow,← pow_mul,
    Nat.mul_comm (m / 2) e,pow_mul]
  exact (congrArg (· * label e b) hs).trans (neg_one_mul _)

/-- A prime of the full factor produces at least one sign over each phase
of even order, leaving the square label unchanged. -/
theorem even_one (F : FiniteReadings v) (hm : 0 < m) (he : Even m)
    (A : Adic ℓ) (hq : ¬ℓ ∣ q.val) (hℓ : ¬ℓ ∣ 2 * m) (hd : ℓ ∣ cyclo q m)
    (ho : labelOrder (2 * e) b = m) :
    ∃ a : ZMod Q, label (2 * e) a = label (2 * e) b ∧ AtSign v q e m ℓ a := by
  let : NeZero m := ⟨hm.ne'⟩
  rcases full_meets A hq (squareBase_sq q e) (primitive_lift ho) hd with h | h
  · exact ⟨b,rfl,at_sign F hq hℓ h⟩
  have ht : label e b ^ m = -1 := by
    have h₁ := power_half hm he (show orderOf (label (2*e) b) = m from ho)
    rw [← square,← pow_mul,show 2 * (m / 2) = m by have := he.two_dvd; omega] at h₁
    exact h₁
  let a := m • b + b
  have ha : label e a = -label e b := by
    rw [show a = m • b + b from rfl,label,AddChar.map_add_eq_mul,
      AddChar.map_nsmul_eq_pow,mul_pow,← pow_mul,Nat.mul_comm m e,pow_mul]
    exact (congrArg (· * label e b) ht).trans (neg_one_mul _)
  have halg : ph a ^ e = -(ph b ^ e) := Subtype.ext ha
  refine ⟨a,by rw [← square,← square,ha,neg_sq], at_sign F hq hℓ ?_⟩
  rw [halg,neg_div]
  exact h

/-- Two related but distinct signed labels are available for a level
divisible by four, regardless of quadratic splitting. -/
theorem even_available (F : FiniteReadings v) (hm : 0 < m) (h4 : 4 ∣ m)
    (A : Adic ℓ) (hq : ¬ℓ ∣ q.val) (hℓ : ¬ℓ ∣ 2 * m) (hd : ℓ ∣ cyclo q m)
    (ho : labelOrder (2 * e) b = m) : Available v q e m ℓ b := by
  have he : Even m := even_iff_two_dvd.mpr (by omega)
  obtain ⟨c,hc⟩ := label_negate hm he ho
  have hco : labelOrder (2 * e) c = m := by
    rw [labelOrder,hc]
    exact opposite_order h4 ho
  obtain ⟨a,ha,hA⟩ := even_one F hm he A hq hℓ hd ho
  obtain ⟨d,hd',hD⟩ := even_one F hm he A hq hℓ hd hco
  have hneg := hd'.trans hc
  refine Or.inr ⟨a,d,?_,⟨by rw [ha],Or.inl ha⟩,⟨?_,Or.inr ⟨?_,hneg⟩⟩,hA,hD⟩
  · intro h
    have ht : label (2*e) a = label (2*e) d := by rw [← square,← square,h]
    rw [ha,hneg] at ht
    exact pow_ne_zero _ (phase_nonzero b) (neg_eq_self.mp ht.symm)
  · rw [hd']
    exact hco.trans ho.symm
  · exact (show orderOf (label (2*e) b) = m from ho).symm ▸ he

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
