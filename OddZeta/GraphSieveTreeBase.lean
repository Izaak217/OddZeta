module

import Batteries.Tactic.Lint
public import OddZeta.GraphSievePattern
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.GraphSieveTreeBase · v0.3.1

Prime conditions and summable branch weights for the truncated sieve.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Finset


variable {ι : Type} {G : Finset (ι × ι)} {T : Finset (ι → ℤ)}
    {P Q : Finset Nat.Primes} {p : Nat.Primes}

/-- Rows satisfying the positive and negative prime conditions at a
node of the truncated inclusion-exclusion tree. -/
def node (G : Finset (ι × ι)) (P Q : Finset Nat.Primes) (T : Finset (ι → ℤ)) :
    Finset (ι → ℤ) := by
  classical
  exact (events G Q T).filter (fun z => ∀ p ∈ P, ¬ marked G p z)

/-- Unfold both parts of the prime conditions. -/
theorem mem_node {z : ι → ℤ} :
    z ∈ node G P Q T ↔ z ∈ events G Q T ∧ ∀ p ∈ P, ¬ marked G p z := by
  classical
  exact mem_filter

/-- A node splits at a new prime into a difference of two smaller counts. -/
theorem node_split (G : Finset (ι × ι)) (T : Finset (ι → ℤ)) (P Q : Finset Nat.Primes)
    (p : Nat.Primes) : (node G (insert p P) Q T).card + (node G P (insert p Q) T).card =
      (node G P Q T).card := by
  classical
  let W := node G P Q T
  have h₁ : node G (insert p P) Q T = W.filter (fun z => ¬ marked G p z) := by
    ext z
    simp only [W,mem_node,mem_filter,forall_mem_insert]
    tauto
  have h₂ : node G P (insert p Q) T = W.filter (marked G p) := by
    ext z
    simp only [W,mem_node,mem_filter,mem_events,forall_mem_insert]
    tauto
  rw [h₁,h₂,add_comm]
  exact card_filter_add_card_filter_not _

/-- Rows of a pattern that fail at one or more of the remaining primes. -/
def cross (G : Finset (ι × ι)) (P Q : Finset Nat.Primes) (T : Finset (ι → ℤ)) :
    Finset (ι → ℤ) := by
  classical
  exact (events G Q T).filter (fun z => ∃ p ∈ P, marked G p z)

/-- Unfold the first crossing condition. -/
theorem mem_cross {z : ι → ℤ} :
    z ∈ cross G P Q T ↔ z ∈ events G Q T ∧ ∃ p ∈ P, marked G p z := by
  classical
  exact mem_filter

/-- At a leaf the count differs from the unrestricted pattern by exactly
the first crossing set. -/
theorem node_cross (G : Finset (ι × ι)) (T : Finset (ι → ℤ)) (P Q : Finset Nat.Primes) :
    (node G P Q T).card + (cross G P Q T).card = (events G Q T).card := by
  classical
  have h : node G P Q T =
      (events G Q T).filter (fun z => ¬ ∃ p ∈ P, marked G p z) := by
    ext z
    simp [mem_node]
  rw [h,cross,add_comm]
  exact card_filter_add_card_filter_not _

variable [Fintype ι] [DecidableEq ι] {a : ℝ}

/-- The local success probability for finitely many primes. -/
def good (G : Finset (ι × ι)) (P : Finset Nat.Primes) : ℝ :=
  ∏ p ∈ P, (1 - delta G p)

/-- Euler product over a finite set of primes is positive. -/
theorem good_pos (G : Finset (ι × ι)) (P : Finset Nat.Primes) : 0 < good G P :=
  prod_pos fun p _ => sub_pos.mpr (delta_lt_one _ p)

/-- Each local success probability is at most one. -/
theorem good_le (G : Finset (ι × ι)) (P : Finset Nat.Primes) : good G P ≤ 1 :=
  prod_le_one₀ (fun p _ => (sub_pos.mpr (delta_lt_one G p)).le)
    (fun p _ => sub_le_self _ (delta_nonneg G p))

/-- Adding a prime gives one extra success factor. -/
theorem good_insert (hp : p ∉ P) : good G (insert p P) = (1 - delta G p)*good G P :=
  prod_insert hp

/-- A finite union bound on local densities. -/
theorem good_loss (G : Finset (ι × ι)) (P : Finset Nat.Primes) :
    1 - good G P ≤ ∑ p ∈ P, delta G p := by
  induction P using Finset.induction_on with
  | empty => simp [good]
  | @insert p P hp ih =>
    rw [good_insert hp,sum_insert hp]
    linarith only [ih, mul_le_of_le_one_right (delta_nonneg G p) (good_le G P)]

/-- The weighted density at a prime. The positive exponent a can be
taken arbitrarily small. -/
def weight (G : Finset (ι × ι)) (a : ℝ) (p : Nat.Primes) : ℝ :=
  (p.val:ℝ)^(1-a) * delta G p

/-- Nonnegativity of the local weight. -/
theorem weight_nonneg (G : Finset (ι × ι)) (a : ℝ) (p : Nat.Primes) :
    0 ≤ weight G a p := mul_nonneg (by positivity) (delta_nonneg _ _)

/-- Summability of the weighted local densities controls the full tree
without any divisor-function estimate. -/
theorem weight_sum (hG : ∀ e ∈ G, e.1 ≠ e.2) (ha : 0 < a) :
    Summable (weight G a) := by
  have hs := (Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 1+a)).comp_injective
    Nat.Primes.coe_nat_injective
  apply (hs.mul_left (G.card:ℝ)).of_nonneg_of_le (weight_nonneg _ _)
  intro p
  have hp := Nat.cast_pos (α := ℝ) |>.mpr p.2.pos
  change (p.val:ℝ)^(1-a) * delta G p ≤ G.card * (1/(p.val:ℝ)^(1+a))
  refine (mul_le_mul_of_nonneg_left (delta_le hG p) (by positivity :
    0 ≤ (p.val:ℝ)^(1-a))).trans_eq ?_
  rw [mul_one_div,mul_div_assoc',div_eq_div_iff (by positivity) (by positivity)]
  calc
    _ = G.card * ((p.val:ℝ)^(1-a) * (p.val:ℝ)^(1+a)) := by ring
    _ = _ := by rw [← Real.rpow_add hp,show 1-a+(1+a)=((2:ℕ):ℝ) by norm_num,
      Real.rpow_natCast]

/-- The total weight used in the uniform estimate. -/
def mass (G : Finset (ι × ι)) (a : ℝ) : ℝ := ∑' p, weight G a p

/-- A finite product of branch factors is bounded independently of the
number of available primes. -/
theorem branch_bound (hG : ∀ e ∈ G, e.1 ≠ e.2) (ha : 0 < a) (P : Finset Nat.Primes) :
    (∏ p ∈ P, (1 + weight G a p)) ≤ Real.exp (mass G a) := by
  calc
    _ ≤ ∏ p ∈ P, Real.exp (weight G a p) := prod_le_prod₀
      (fun p _ => add_nonneg one_pos.le (weight_nonneg G a p))
      (fun p _ => by rw [add_comm]; exact Real.add_one_le_exp _)
    _ ≤ _ := by
      rw [← Real.exp_sum]
      exact Real.exp_le_exp.mpr
        ((weight_sum hG ha).sum_le_tsum P (fun p _ => weight_nonneg _ _ p))

end OddZeta.GraphSieve
end

#lint+ docBlameThm
