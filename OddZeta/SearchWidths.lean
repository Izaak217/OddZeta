module

import Batteries.Tactic.Lint
public import OddZeta.SearchBits
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchWidths · v0.3.1

Input widths for the short lcm, the common clearing factor and the recovery height.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

namespace Width

/-- Binary ceiling logarithm is subadditive under multiplication. -/
theorem mul (a b : ℕ) : E (a*b) ≤ E a + E b := by
  rw [E, Nat.clog_le_iff_le_pow (by decide), pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)

/-- The exponent times the input width suffices for a power. -/
theorem power (a k : ℕ) : E (a^k) ≤ E a*k := by
  rw [E, Nat.clog_le_iff_le_pow (by decide), pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _

/-- Adding one costs at most one further bit. -/
theorem inc (a : ℕ) : E (1+a) ≤ E a + 1 := by
  rw [E, Nat.clog_le_iff_le_pow (by decide), pow_succ]
  have h : a ≤ 2^E a := Nat.le_pow_clog (by decide) _
  have ht : 0 < 2^E a := by positivity
  omega

/-- The uniform word width of a prime or strip entry. -/
theorem small {X t : ℕ} (h : t ≤ 8*X) : E t ≤ E X+3 := by
  exact (Nat.clog_mono_right 2 h).trans ((mul 8 X).trans (by rw [show E 8 = 3 by decide, add_comm]))

/-- Aggregate width of the actual list of positive strip entries. -/
def strips (b : Box) : ℕ := ∑ j ∈ b.strips, (E j+1)

/-- The lcm width is bounded by the aggregate input width. -/
theorem common {b : Box} (hb : b.Valid) : E b.common ≤ strips b := by
  have hd : b.common ∣ ∏ j ∈ b.strips, j :=
    lcm_dvd (fun j hj => dvd_prod_of_mem (fun n => n) hj)
  have h := Nat.le_of_dvd (prod_pos (fun j hj => Box.strips_pos hb hj)) hd
  rw [E, Nat.clog_le_iff_le_pow (by decide), strips, ← prod_pow_eq_pow_sum]
  exact h.trans (prod_le_prod (fun j _ => (show j ≤ 2^E j from
    Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide) (by omega))))

variable {X : ℕ} {z : ℕ × ℕ}

/-- A short strip lies entirely in the interval used by the prime sieve. -/
theorem subset (hx : 0 < X) (z : ℕ × ℕ) : (cut X z).strips ⊆ range (8*X) := by
  intro j hj
  simp only [Box.strips,mem_union,mem_Ico,mem_Ioc,cut] at hj
  rw [mem_range]
  omega

/-- Uniform binary bound for every collection of strip entries. -/
theorem strips_bound (hx : 0 < X) (z : ℕ × ℕ) :
    strips (cut X z) ≤ 8*X*(E X+4) := by
  have h := subset hx z
  refine (sum_le_sum (g := fun _ => E X+4)
    (fun j hj => Nat.succ_le_succ (small (mem_range.mp (h hj)).le))).trans ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((card_le_card h).trans_eq (card_range _))

/-- The exact clearing factor needs the span plus eleven lcm widths. -/
theorem clearing (b : Box) : E b.clearing ≤ b.span+1 + E b.common*11 := by
  refine (mul _ _).trans (Nat.add_le_add ?_ (power _ _))
  exact (Nat.clog_pow 2 _ (by decide)).le

/-- The extra multiplier in the target bound costs only logarithmically
many bits, independently of the unobserved target. -/
theorem height (hx : 0 < X) (z : ℕ × ℕ) :
    let b := cut X z
    E b.height ≤ E b.clearing + 4*E X+20 := by
  let b := cut X z
  have hr : b.hi+b.right ≤ 8*X := by simp only [b,cut]; omega
  have hs : b.span ≤ 8*X := by unfold Box.span; omega
  have hl : E b.large ≤ 4+(E X+3)*2 :=
    (mul 13 _).trans (Nat.add_le_add (by decide) ((power _ _).trans
      (Nat.mul_le_mul_right _ (small hr))))
  have ht := mul b.clearing (1+b.span*b.large*(1+4*b.span))
  have h₁ := inc (b.span*b.large*(1+4*b.span))
  have h₂ := mul (b.span*b.large) (1+4*b.span)
  have h₃ := mul b.span b.large
  have h₅ := inc (4*b.span)
  have h₆ := mul 4 b.span
  change E (b.clearing * (1+b.span*b.large*(1+4*b.span))) ≤ _
  have h₄ : E 4 = 2 := by decide
  have he := small hs
  change _ ≤ E b.clearing + 4*E X+20
  omega

/-- Total per-tile input accounting, with an extra bit for exact integer
values and two linear-width slots for the raw CRT sums. -/
def tileData (X : ℕ) (b : Box) : ℕ :=
  strips b + (E b.common+1) + (E b.clearing+1) + (E b.height+1) +
    (6*slots b.primes 11 + 2*slots b.primes 2) + 2*(24*X+1)

/-- A common bit-volume envelope verified for the actual arithmetic data.
The row oracle has a separate width parameter in the cost model. -/
theorem tileData_bound (hx : 0 < X) (hz : z ∈ retained X) :
    tileData X (cut X z) ≤ 4096*X*(E X+1) := by
  let b := cut X z
  have hs : b.span ≤ 8*X := by simp only [b,Box.span,cut]; omega
  have h₁ := strips_bound hx z
  have h₂ := common (cut_valid hz)
  have h₃ := clearing b
  have h₄ : E b.height ≤ E b.clearing+4*E X+20 := height hx z
  have h₅ := payload hz
  have h₆ := Nat.le_mul_of_pos_left (E X) hx
  unfold tileData
  unfold b at *
  nlinarith only [hs,h₁,h₂,h₃,h₄,h₅,h₆,hx]

end Width

end OddZeta.Search

#lint+ docBlameThm
