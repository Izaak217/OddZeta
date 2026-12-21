module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveEstimate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Parity-sensitive bounds on differences fixed at multiples of four · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {e L Q g j k : ℕ} [NeZero L] [NeZero e] [NeZero Q] {q : Nat.Primes} {Y : ℝ}

omit [NeZero e] in
/-- Parity of either arm of a reflected progression of odd period. -/
theorem pair_parity (he : Odd e) (hg : g < e) (hj : 0 < j)
    (hk : k = e * j + g ∨ k = e * j - g) : k % 2 = (j + g) % 2 := by
  have hle := hg.le.trans (Nat.le_mul_of_pos_right e hj)
  obtain ⟨a,ha⟩ := he
  have ht : e * j = 2 * (a * j) + j := by rw [ha]; ring
  omega

omit [NeZero e] in
/-- If the leading divisor and the pair number both have exactly one
factor of two, the two reflected targets are multiples of four. -/
theorem pair_four (he : Odd e) (hg : g < e) (hj : 0 < j)
    (hk : k = e * j + g ∨ k = e * j - g) (hg' : g % 4 = 2) (hj' : j % 4 = 2) :
    4 ∣ k := by
  have hle := hg.le.trans (Nat.le_mul_of_pos_right e hj)
  obtain ⟨a,ha⟩ := he
  have ht : e * j = 4 * (a * (j / 2)) + j := by
    have hx : j = 2 * (j / 2) := by omega
    rw [ha, add_mul, one_mul, show 2 * a * j = 4 * (a * (j / 2)) by
      calc
        _ = 2 * a * (2 * (j / 2)) := congrArg (fun u => 2 * a * u) hx
        _ = _ := by ring]
  omega

/-- The normalized maximum permits a smaller contribution at an odd
residue. -/
def allowance (n : ℕ) : ℝ := if 2 ∣ n then 1 else 2 / 3

/-- Both parity allowances are strictly positive. -/
theorem allowance_pos (n : ℕ) : 0 < allowance n := by
  unfold allowance
  split <;> norm_num

namespace Chart.Solution

variable {C : Chart e L Q} (S : C.Solution q)

/-- Strict improvement at odd residues of sufficiently small gcd. -/
theorem improve_odd (he : Odd e) (hL : 4 ∣ L) (hY : 0 ≤ Y)
    (hm : ∀ w, ‖S.V w‖ ≤ Y * allowance w.val) (v : ZMod L)
    (hv : ¬2 ∣ v.val) (hd : 13 * v.val.gcd L ≤ 3 * e) :
    ‖S.V v‖ ≤ Y * (61 / 100) := by
  have hpos := NeZero.pos e
  have hq : 2 ≤ (q.val : ℝ) := by exact_mod_cast q.property.two_le
  refine S.estimate (a := 3) (d := 13) (r := 708/1000) (s := 831/1000) (cap := oddCap)
    v rfl (by decide) (by norm_num) hd (by norm_num) (by norm_num)
    (by linarith) (by norm_num) (by norm_num) hY
    (by simpa only [Nat.cast_ofNat] using odd_majorant) ?_
  intro j k hj hk w hw
  have hp := pair_parity he (by omega : v.val.gcd L < e) hj hk
  have hu := hw 2 (dvd_trans (by decide : 2 ∣ 4) hL)
  have hg : ¬2 ∣ v.val.gcd L := fun h => hv (h.trans (Nat.gcd_dvd_left _ _))
  have ha : allowance w.val = oddCap j := by
    unfold allowance oddCap
    split_ifs <;> first | rfl | omega
  rw [← ha]
  exact hm w

/-- Strict improvement at residues divisible by two but not four,
using the complete disappearance of every other even pair. -/
theorem improve_even (he : Odd e) (hL : 4 ∣ L) (hY : 0 ≤ Y)
    (hm : ∀ w, ‖S.V w‖ ≤ Y * allowance w.val) (hz : ∀ w : ZMod L, 4 ∣ w.val → S.V w = 0)
    (v : ZMod L) (hv : 2 ∣ v.val) (hv' : ¬4 ∣ v.val) (hd : 13 * v.val.gcd L ≤ 6 * e) :
    ‖S.V v‖ ≤ Y * (98 / 100) := by
  have hpos := NeZero.pos e
  have hq : 2 ≤ (q.val : ℝ) := by exact_mod_cast q.property.two_le
  refine S.estimate (a := 6) (d := 13) (r := 708/1000) (s := 975/1000) (cap := evenCap)
    v rfl (by decide) (by norm_num) hd (by norm_num) (by norm_num)
    (by linarith) (by norm_num) (by norm_num) hY
    (by simpa only [Nat.cast_ofNat] using even_majorant) ?_
  intro j k hj hk w hw
  have hL' := dvd_trans (by decide : 2 ∣ 4) hL
  have hp := pair_parity he (by omega : v.val.gcd L < e) hj hk
  have hu := hw 2 hL'
  have hg := Nat.dvd_gcd hv hL'
  have hg' : ¬4 ∣ v.val.gcd L := fun h => hv' (h.trans (Nat.gcd_dvd_left _ _))
  by_cases hj' : j % 4 = 2
  · have ht := pair_four he (by omega : v.val.gcd L < e) hj hk (by omega) hj'
    rw [hz w ((hw 4 hL).mpr ht), norm_zero, evenCap, ite_eq_right (by omega : ¬j % 2 = 1),
      ite_eq_right (by omega : ¬j % 4 = 0), mul_zero]
  have ha : allowance w.val = evenCap j := by
    unfold allowance evenCap
    split_ifs <;> first | rfl | omega
  rw [← ha]
  exact hm w

end Chart.Solution

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
