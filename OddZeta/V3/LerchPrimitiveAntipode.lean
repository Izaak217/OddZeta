module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveEvenRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Antipodal profiles at full two-primary conductor · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {M m n N e Q : ℕ} [NeZero m] [NeZero e] [NeZero Q] {I : Type} [Fintype I]
    {x : I → Index} {c : I → ℂ} {J : Finset Index} {q : Nat.Primes}

omit [NeZero m] in
/-- Multiplicative characters with even conductor vanish at every even
argument. -/
theorem char_even (hm : 2 ∣ m) (hn : 2 ∣ n) (χ : DirichletCharacter ℂ m) :
    χ (n : ZMod m) = 0 := by
  apply χ.map_nonunit
  intro hu
  have hc := (ZMod.isUnit_iff_coprime n m).mp hu
  have hd := Nat.dvd_gcd hn hm
  rw [hc.gcd_eq_one] at hd
  exact (by decide : ¬2 ∣ 1) hd

/-- A unit frequency with full two-primary conductor has sign minus
one on the half period. -/
theorem unit_half (hM : 2 ∣ M) (hm : m ∣ M) (hn : ¬m ∣ M / 2) (j : ZMod m)
    (hj : IsUnit j) : stdAddChar j ^ (M / 2) = -1 := by
  have hh : (stdAddChar j ^ (M / 2)) ^ 2 = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel hM]
    exact orderOf_dvd_iff_pow_eq_one.mp (by rw [order_phase j hj]; exact hm)
  apply (sq_eq_one_iff.mp hh).resolve_left
  intro ht
  have hd := orderOf_dvd_of_pow_eq_one ht
  rw [order_phase _ hj] at hd
  exact hn hd

/-- The primitive Fourier support gives an exact sign change under
the half period, including at nonunits. -/
theorem char_half (hM : 2 ∣ M) (hm : m ∣ M) (hn : ¬m ∣ M / 2)
    (χ : DirichletCharacter ℂ m) (hχ : χ.IsPrimitive) (n : ℕ) :
    χ ((n + M / 2 : ℕ) : ZMod m) = -χ (n : ZMod m) := by
  rw [coefficients_eval (N := m) χ (n + M / 2), coefficients_eval (N := m) χ n, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : IsUnit j
  · rw [pow_add, unit_half hM hm hn j hj, mul_neg_one, mul_neg]
  · rw [Boundary.primitive_support hχ j hj, zero_mul, zero_mul, neg_zero]

omit [NeZero m] in
/-- At even profile arguments, only the constant contribution remains. -/
theorem EvenSupport.char_zero (hm : EvenSupport M m)
    (χ : DirichletCharacter ℂ m) (hn : 2 ∣ n) : χ (n : ZMod m) = χ 0 := by
  rcases hm with rfl | ⟨hm,_,_⟩
  · exact congrArg χ (Subsingleton.elim _ _)
  · rw [char_even hm hn, ← Nat.cast_zero (R := ZMod m), char_even hm (dvd_zero _)]

/-- At opposite arguments, the sum is twice the constant contribution. -/
theorem EvenSupport.char_pair (hm : EvenSupport M m) (hM : 2 ∣ M)
    (χ : DirichletCharacter ℂ m) (hχ : χ.IsPrimitive) (n : ℕ) :
    χ (n : ZMod m) + χ ((n + M / 2 : ℕ) : ZMod m) = 2 * χ 0 := by
  rcases hm with rfl | ⟨he,hm,hn⟩
  · rw [two_mul, Subsingleton.elim (n : ZMod 1) 0,
      Subsingleton.elim ((n + M / 2 : ℕ) : ZMod 1) 0]
  · have h0 : χ 0 = 0 := by simpa only [Nat.cast_zero] using char_even he (dvd_zero _) χ
    rw [h0, mul_zero, char_half hM hm hn χ hχ, add_neg_cancel]

/-- A primitive profile is constant on the even arguments. -/
theorem profile_even (hf : ∀ i, EvenSupport M (x i).f) (h : ℕ) (hn : 2 ∣ n) :
    profile N x c h n = profile N x c h 0 := by
  refine sum_congr rfl fun i _ => ?_
  rw [(hf i).char_zero _ hn, Nat.cast_zero]

/-- Pair a profile with its half-period translate. -/
theorem profile_pair (hf : ∀ i, EvenSupport M (x i).f) (hM : 2 ∣ M) (h n : ℕ) :
    profile N x c h n + profile N x c h (n + M / 2) = 2 * profile N x c h 0 := by
  rw [profile, profile, profile, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : h = (x i).h
  · simp only [hi, ↓reduceIte, Nat.cast_zero]
    rw [← mul_add, ← mul_add, (hf i).char_pair hM _ (x i).prim n]
    ring
  · simp [hi]

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
