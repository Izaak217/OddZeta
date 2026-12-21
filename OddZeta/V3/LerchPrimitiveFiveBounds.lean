module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveEstimate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform control away from the two exceptional fifth-order residues · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {Q : ℕ} [NeZero Q] {q : Nat.Primes} {Y : ℝ}

namespace Chart.Solution

variable {C : Chart 11 10 Q} (S : C.Solution q)

/-- In the split order-five case, the coprime residues have a small
uniform bound relative to the largest coefficient. -/
theorem five_odd_bound (hp : q.val = 5) (hY : 0 ≤ Y) (hm : ∀ v, ‖S.V v‖ ≤ Y)
    (v : ZMod 10) (hg : v.val.gcd 10 = 1) : ‖S.V v‖ ≤ Y * (13 / 100) := by
  refine S.estimate (a := 1) (d := 11) (r := 448/1000) (s := 520/1000)
    (cap := (fun _ => 1)) v hg (by decide) (by norm_num) (by decide)
    (by norm_num) (by norm_num) (by rw [hp]; norm_num) (by norm_num) (by norm_num)
    hY (by simpa only [Nat.cast_ofNat,Nat.cast_one] using fiveOdd_majorant) ?_
  intro j k _ _ w _
  rw [mul_one]
  exact hm w

/-- In the other low-gcd row, both first reflected coefficients are
already bounded by the coprime-residue estimate. -/
theorem five_even_bound (hp : q.val = 5) (hY : 0 ≤ Y) (hm : ∀ v, ‖S.V v‖ ≤ Y)
    (v : ZMod 10) (hg : v.val.gcd 10 = 2) : ‖S.V v‖ ≤ Y * (13 / 100) := by
  refine S.estimate (a := 2) (d := 11) (r := 448/1000) (s := 610/1000)
    (cap := fiveEvenCap) v hg (by decide) (by norm_num) (by decide)
    (by norm_num) (by norm_num) (by rw [hp]; norm_num) (by norm_num) (by norm_num)
    hY (by simpa only [Nat.cast_ofNat] using fiveEven_majorant) ?_
  intro j k _ hk w hw
  rw [fiveEvenCap]
  split
  · rename_i hj
    subst j
    apply S.five_odd_bound hp hY hm
    have ht : w.val.gcd 10 ∣ k.gcd 10 := by
      exact Nat.dvd_gcd ((hw _ (Nat.gcd_dvd_right _ _)).mp (Nat.gcd_dvd_left _ _))
        (Nat.gcd_dvd_right _ _)
    apply Nat.eq_one_of_dvd_one
    rcases hk with rfl | rfl <;> exact ht
  · rw [mul_one]
    exact hm w

/-- All eight residues off the multiples of five obey the same bound. -/
theorem five_bound (hp : q.val = 5) (hY : 0 ≤ Y) (hm : ∀ v, ‖S.V v‖ ≤ Y)
    (v : ZMod 10) (hg : ¬5 ∣ v.val) : ‖S.V v‖ ≤ Y * (13 / 100) := by
  have ht : ∀ w : ZMod 10, ¬5 ∣ w.val → w.val.gcd 10 = 1 ∨ w.val.gcd 10 = 2 := by decide
  rcases ht v hg with h | h
  · exact S.five_odd_bound hp hY hm v h
  · exact S.five_even_bound hp hY hm v h

end Chart.Solution

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
