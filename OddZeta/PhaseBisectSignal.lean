module

import Batteries.Tactic.Lint
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Int.GCD
public import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseBisectSignal · v0.3.1

The rational phase, the integer line label, and its computable short list.
-/

@[expose] public section

section
namespace OddZeta.Search.Phase.Bisect

open Finset

/-- Rational coefficients of a phase at one offset on one dyadic window. -/
structure Signal where
  /-- Linear coefficient. -/
  α : ℚ
  /-- Constant coefficient. -/
  β : ℚ
  /-- Reciprocal coefficient. -/
  γ : ℚ
  /-- Inverse-square coefficient. -/
  d : ℚ
  /-- Inverse-cube coefficient. -/
  e : ℚ

namespace Signal

/-- The original rational phase as a function of the natural order. -/
def value (f : Signal) (n : ℕ) : ℚ :=
  f.α*n + f.β + f.γ/n + f.d/(n:ℚ)^2 + f.e/(n:ℚ)^3

/-- Exact candidate condition of the phase search in Appendix A. -/
def passes (f : Signal) (n : ℕ) (m : ℤ) : Prop :=
  (n:ℚ)^7 * (f.value n - m)^2 ≤ 1

/-- The maximum deviation of a line label from q times the intercept. -/
def width (f : Signal) : ℚ := 3+|f.γ|+|f.d|+|f.e|

/-- Lower endpoint for the integer line labels j. -/
def lower (f : Signal) (q : ℕ) : ℤ := ⌈q*f.β-f.width⌉

/-- Upper endpoint for the integer line labels j. -/
def upper (f : Signal) (q : ℕ) : ℤ := ⌊q*f.β+f.width⌋

/-- Exactly the relevant integer labels, with no scan of the dyadic block. -/
def labels (f : Signal) (q : ℕ) : List ℤ :=
  (List.range (f.upper q - f.lower q + 1).toNat).map fun i : ℕ => f.lower q + (i:ℤ)

variable {f : Signal} {X q n : ℕ} {a j m : ℤ}

/-- The generated list is exactly the closed label interval. -/
theorem mem_labels :
    j ∈ f.labels q ↔ |(j:ℚ) - q*f.β| ≤ f.width := by
  rw [labels,List.mem_map,abs_le]
  have hi : j ∈ f.labels q ↔ f.lower q ≤ j ∧ j ≤ f.upper q := by
    rw [labels,List.mem_map]
    simp only [List.mem_range]
    constructor
    · rintro ⟨i,hi,he⟩
      omega
    · rintro ⟨hl,hu⟩
      exact ⟨(j-f.lower q).toNat,by omega,by omega⟩
  rw [labels,List.mem_map] at hi
  rw [hi,lower,upper,Int.ceil_le,Int.le_floor]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

/-- The list length bound is independent of both q and the intercept. -/
theorem labels_length (f : Signal) (q : ℕ) :
    ((f.labels q).length:ℚ) ≤ 2*f.width+1 := by
  rw [labels,List.length_map,List.length_range]
  by_cases h : 0 ≤ f.upper q - f.lower q + 1
  · rw [← Int.cast_natCast,Int.toNat_of_nonneg h,upper,lower]
    push_cast
    linarith only [Int.floor_le (q*f.β+f.width),Int.le_ceil (q*f.β-f.width)]
  · rw [Int.toNat_of_nonpos (le_of_not_ge h),Nat.cast_zero]
    unfold width
    positivity

/-- A power threshold implies a uniform bound on the first scaled residual. -/
theorem passes_bound (hn : 0 < n) (h : f.passes n m) :
    (n:ℚ)*|f.value n-m| ≤ 1 := by
  have hn' : (1:ℚ) ≤ n := by exact_mod_cast hn
  have he : ((n:ℚ)*|f.value n-m|)^2 ≤ 1 := by
    rw [mul_pow,sq_abs]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn' (by decide : 2 ≤ 7))
      (sq_nonneg _)).trans h
  nlinarith only [he,sq_nonneg ((n:ℚ)*|f.value n-m|-1)]

/-- Each reciprocal term has a uniformly bounded scaled contribution. -/
theorem reciprocal {w : ℚ} (x : ℚ) (hp : 0 < w) (hq : (q:ℚ) ≤ w) :
    |q*x/w| ≤ |x| := by
  rw [abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg q : (0:ℚ) ≤ q),
    abs_of_pos hp,div_le_iff₀ hp,mul_comm |x|]
  exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)

/-- Every solution produces one of the bounded labels j = qm - an. -/
theorem in_labels (hq : 0 < q) (hq' : q ≤ X) (ha : |q*f.α-a| ≤ 1/(X:ℚ))
    (hl : X < n) (hu : n ≤ 2*X) (h : f.passes n m) :
    (q:ℤ)*m - a*n ∈ f.labels q := by
  have hx : 0 < X := hq.trans_le hq'
  have hn := hx.trans hl
  have hx' : (0:ℚ) < X := by positivity
  have hn' : (1:ℚ) ≤ n := by exact_mod_cast hn
  have hqn : (q:ℚ) ≤ n := by exact_mod_cast hq'.trans hl.le
  have hm : |q*(f.value n-m)| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg q : (0:ℚ) ≤ q)]
    exact (mul_le_mul_of_nonneg_right hqn (abs_nonneg _)).trans (passes_bound hn h)
  have h₁ : |(q*f.α-a)*n| ≤ 2 := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n : (0:ℚ) ≤ n)]
    refine (mul_le_mul ha (show (n:ℚ) ≤ 2*X by exact_mod_cast hu)
      (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  have h₂ := reciprocal f.γ (by positivity) hqn
  have h₃ := reciprocal f.d (by positivity) (hqn.trans (le_self_pow₀ hn' (by decide : 2 ≠ 0)))
  have h₄ := reciprocal f.e (by positivity) (hqn.trans (le_self_pow₀ hn' (by decide : 3 ≠ 0)))
  rw [mem_labels,width]
  push_cast
  unfold value at hm
  simp only [div_eq_mul_inv] at hm h₂ h₃ h₄
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp hm).1,(abs_le.mp hm).2,
    (abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2,
    (abs_le.mp h₃).1,(abs_le.mp h₃).2,
    (abs_le.mp h₄).1,(abs_le.mp h₄).2]

end Signal

end OddZeta.Search.Phase.Bisect
end

#lint+ docBlameThm
