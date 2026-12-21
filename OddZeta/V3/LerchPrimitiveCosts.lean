module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveWeighted
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rational tail certificates for the remaining short rows · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


/-- Five exact initial costs followed by a geometric remainder. -/
theorem majorant_six {B r s : ℝ} {C : ℕ → ℝ} {a : ℝ} (b c d e f U : ℝ)
    (hB : 2 ≤ B) (hr : 0 ≤ r) (hs : 0 ≤ s) (hU : 0 ≤ U) (hc : ∀ j, C j ≤ U)
    (hp : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 ≤ f)
    (h : C 1 * pairCost B r s 0 ≤ a - r*b ∧ C 2 * pairCost B r s 1 ≤ b - r*c ∧
      C 3 * pairCost B r s 2 ≤ c - r*d ∧ C 4 * pairCost B r s 3 ≤ d - r*e ∧
      C 5 * pairCost B r s 4 ≤ e - r*f ∧ U * pairCost B r s 5 ≤ f - r*f) :
    Majorant B r s C a := by
  obtain ⟨ha,hb,hc',hd,he,hf⟩ := hp
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := h
  refine ⟨six a b c d e f, rfl, ?_, ?_⟩
  · rintro (_ | (_ | (_ | (_ | (_ | n)))))
    · exact ha
    · exact hb
    · exact hc'
    · exact hd
    · exact he
    · exact hf
  · rintro (_ | (_ | (_ | (_ | (_ | n)))))
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
    · have ht : 0 ≤ pairCost B r s (n + 5) := by
        have hb' : 0 < B := by linarith
        have hpos : 0 < B * ((n + 5 : ℕ) + 1 : ℝ) - 1 := by push_cast; nlinarith
        unfold pairCost
        positivity
      exact (mul_le_mul (hc _) (pairCost_anti hB hr hs (by omega : 5 ≤ n + 5)) ht hU).trans h₅

/-- Pairwise coefficient bound for the odd leading residue. -/
def oddCap (j : ℕ) : ℝ := if j % 2 = 0 then 2/3 else 1

/-- Rational majorant at the ratio 3/13 with the indicated support restrictions. -/
theorem odd_majorant :
    Majorant (13/3) (708/1000) (831/1000) oddCap (61/100) := by
  refine majorant_six (3125/10000) (2703/10000) (2124/10000) (2157/10000) (2037/10000)
    (100/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) ?_
  · intro j
    unfold oddCap
    split_ifs <;> norm_num
  · norm_num [pairCost, oddCap]

/-- Pairwise coefficient bound for the even reflection difference. -/
def evenCap (j : ℕ) : ℝ := if j % 2 = 1 then 2/3 else if j % 4 = 0 then 1 else 0

/-- Rational majorant at the ratio 6/13 with the indicated support restrictions. -/
theorem even_majorant :
    Majorant (13/6) (708/1000) (975/1000) evenCap (98/100) := by
  refine majorant_six (3799/10000) (5365/10000) (5019/10000) (4257/10000) (4515/10000)
    (100/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) ?_
  · intro j
    unfold evenCap
    split_ifs <;> norm_num
  · norm_num [pairCost, evenCap]

/-- Rational majorant at the ratio 1/11 with the indicated support restrictions. -/
theorem fiveOdd_majorant :
    Majorant (11/1) (448/1000) (520/1000) (fun _ => (1 : ℝ)) (13/100) := by
  refine majorant_six (646/10000) (453/10000) (354/10000) (296/10000) (267/10000)
    (100/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) ?_
  · intro j
    norm_num
  · norm_num [pairCost]

/-- Pairwise coefficient bound for the even fifth-order residue. -/
def fiveEvenCap (j : ℕ) : ℝ := if j = 1 then 13/100 else 1

/-- Rational majorant at the ratio 2/11 with the indicated support restrictions. -/
theorem fiveEven_majorant :
    Majorant (11/2) (448/1000) (610/1000) fiveEvenCap (13/100) := by
  refine majorant_six (1431/10000) (998/10000) (777/10000) (650/10000) (585/10000)
    (100/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) ?_
  · intro j
    unfold fiveEvenCap
    split_ifs <;> norm_num
  · norm_num [pairCost, fiveEvenCap]

/-- Pairwise coefficient bound for the low even progression. -/
def evenLowCap (j : ℕ) : ℝ := if j % 2 = 1 then 1 else 0

/-- Rational majorant at the ratio 1/5 with the indicated support restrictions. -/
theorem evenLow_majorant :
    Majorant (5/1) (500/1000) (660/1000) evenLowCap (28/100) := by
  refine majorant_six (500/10000) (999/10000) (429/10000) (857/10000) (778/10000)
    (100/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) ?_
  · intro j
    unfold evenLowCap
    split_ifs <;> norm_num
  · norm_num [pairCost, evenLowCap]

/-- Pairwise coefficient bound for the high even progression. -/
def evenHighCap (j : ℕ) : ℝ := if j % 2 = 1 then 28/100 else 128/100

/-- Rational majorant at the ratio 6/13 with the indicated support restrictions. -/
theorem evenHigh_majorant :
    Majorant (13/6) (500/1000) (950/1000) evenHighCap (60/100) := by
  refine majorant_six (5979/10000) (2260/10000) (3179/10000) (1860/10000) (2941/10000)
    (128/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) ?_
  · intro j
    unfold evenHighCap
    split_ifs <;> norm_num
  · norm_num [pairCost, evenHighCap]

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
