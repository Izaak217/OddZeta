module

import Batteries.Tactic.Lint
public import OddZeta.GraphSieveCross
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.GraphSieveBorder · v0.3.1

Boundary estimates for a finite set of integer rows and the prime tail.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Finset


variable {ι ξ : Type} [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
    {G : Finset (ι × ι)} {P Q : Finset Nat.Primes} {T : Finset (ι → ℤ)}
    {A : ξ → ι → ℤ} {d : ι → ℕ} {L K : ℕ} {a V : ℝ}

/-- The two boundary strips and the complete enlarged set. V is an
upper estimate for the volume with an absolute constant included. -/
structure Border (T : Finset (ι → ℤ)) (A : ξ → ι → ℤ) (L : ℕ) (V : ℝ) : Prop where
  /-- The original count. -/
  size : (T.card:ℝ) ≤ V
  /-- The enlarged count used for the first crossing. -/
  outer : ((back T A (2*L)).card:ℝ) ≤ V
  /-- Addition from a backward shift of size q. -/
  add : ∀ q : ℕ, 0 < q → q ≤ L →
    (((back T A q).card:ℝ) - T.card) * L ≤ V*q
  /-- Removal for a forward shift of size q. -/
  sub : ∀ q : ℕ, 0 < q → q ≤ L →
    ((T.card:ℝ) - (core T A q).card) * L ≤ V*q

/-- Outer and inner translations imply the centered error estimate
for the squarefree local pattern. -/
theorem pattern_gap
    (hs : ∀ i, ∃ c : ξ → ℤ, ∀ l, ∑ j, c j * A j l = if l = i then (d i:ℤ) else 0)
    (hd : ∀ p ∈ Q, ∀ i, ¬ p.val ∣ d i) (hq : modulus Q ≤ L) (hb : Border T A L V) :
    |((events G Q T).card:ℝ) - prob G Q * T.card| * L ≤ prob G Q * V * modulus Q := by
  have h₁ : ((events G Q T).card:ℝ) ≤ prob G Q * (back T A (modulus Q)).card :=
    pattern_upper hs hd (fun z hz t ht => mem_back.mpr ⟨z,hz,t,ht,rfl⟩)
  have h₂ : prob G Q * (core T A (modulus Q)).card ≤ ((events G Q T).card:ℝ) :=
    pattern_lower hs hd (fun _ hz => (mem_core.mp hz).2)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) L),← abs_mul]
  apply abs_le.mpr
  have hp := prob_nonneg G Q
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (hb.sub _ (modulus_pos Q) hq) hp,
      mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) L)]
  · linarith only [mul_le_mul_of_nonneg_left (hb.add _ (modulus_pos Q) hq) hp,
      mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) L)]

/-- Splitting a positive integer into powers at the truncation level. -/
theorem split_power {q : ℕ} (hq : 0 < q) (h : q ≤ L) (ha : 0 < a) :
    (q:ℝ) ≤ (q:ℝ)^(1-a) * (L:ℝ)^a := by
  have hq' := Nat.cast_pos (α := ℝ) |>.mpr hq
  have he : (q:ℝ)^(1-a) * (q:ℝ)^a = q := by
    rw [← Real.rpow_add hq',sub_add_cancel,Real.rpow_one]
  exact he.symm.le.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hq'.le (Nat.cast_le.mpr h) ha.le) (by positivity))

/-- The Euler product tail is estimated over all unused primes at
once, with the same summable weight as the branches. -/
theorem tail_loss (hG : ∀ e ∈ G, e.1 ≠ e.2) (ha : 0 < a) (ha' : a ≤ 1)
    (hL : 0 < L) (hstop : ∀ p ∈ P, L < p.val * modulus Q) :
    (1 - good G P) * L ≤ mass G a * (modulus Q:ℝ)^(1-a) * (L:ℝ)^a := by
  have hL' := Nat.cast_pos (α := ℝ) |>.mpr hL
  have hs : (∑ p ∈ P, weight G a p) ≤ mass G a :=
    (weight_sum hG ha).sum_le_tsum P (fun p _ => weight_nonneg _ _ p)
  refine (mul_le_mul_of_nonneg_right (good_loss G P) hL'.le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs
    (by positivity : 0 ≤ (modulus Q:ℝ)^(1-a))) (by positivity : 0 ≤ (L:ℝ)^a))
  rw [sum_mul,sum_mul,sum_mul]
  apply sum_le_sum
  intro p hp
  have h : (L:ℝ)^(1-a) ≤ ((p.val:ℝ) * modulus Q)^(1-a) :=
    Real.rpow_le_rpow hL'.le (by exact_mod_cast (hstop p hp).le) (sub_nonneg.mpr ha')
  rw [Real.mul_rpow (by positivity) (by positivity)] at h
  have he : (L:ℝ)^(1-a) * (L:ℝ)^a = L := by
    rw [← Real.rpow_add hL',sub_add_cancel,Real.rpow_one]
  unfold weight
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h
    (by positivity : 0 ≤ (L:ℝ)^a)) (delta_nonneg G p),congrArg (fun x => delta G p*x) he]

end OddZeta.GraphSieve
end

#lint+ docBlameThm
