module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowActual
public import OddZeta.WitnessHeight
public import OddZeta.WitnessPhase
/-! # OddZeta.SingleRowWitness · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel Kernel.Den Filter

/-- The witness normalization is the signed half of our doubled integer
grid. This equality holds also at the unused zeroth index. -/
theorem signed_grid_eq (A n : ℕ) : Witness.signedGrid A n = signedBase n (A*n) := by
  rw [Witness.signedGrid,signedBase,base,← two_mul,← Nat.centralBinom_eq_two_mul_choose,
    add_comm n (A*n),Z]
  push_cast
  ring

/-- Arbitrary signed-grid corrections are exactly covered by the
unsigned integer family, via an explicit change of sign. -/
theorem corrected_signed (k A e n : ℕ) (a : ℤ) :
    corrected k A e n ((-1)^n*a) = R k (A*n+e) n + (a:ℚ)/Witness.signedGrid A n := by
  rw [corrected,row,signed_grid_eq,signedBase]
  push_cast
  simp only [div_eq_mul_inv,mul_inv,inv_inv,← inv_pow,inv_neg,inv_one]
  ring

/-- Sufficient room for the simultaneous cutoff at the exact integer
budget in the selection argument, including both dyadic roundings. -/
theorem binary_room {K : ℝ} (hK : 4 ≤ K) {X : ℕ} (hx : 1 < X)
    (h : (K^4 * 16^3) * (4:ℕ).factorial ≤ log X) :
    K^4*((X:ℝ)/((Witness.budget X:ℝ)*log 2))^3 ≤ X := by
  have h1 := (binary_width hx).1
  have h2 := (binary_width hx).2.2
  have hk : 0 ≤ K := by linarith
  have ht := log_power (by exact_mod_cast (show 1 ≤ X by omega) : 1 ≤ (X:ℝ)) 3 h
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 3)
    (pow_nonneg hk 4)).trans ?_
  rw [mul_pow,← mul_assoc]
  exact ht

/-- The actual local order inputs required by the common selection hold for
every integer correction rule on every fixed permitted grid and delay. -/
theorem row_orders {k A : ℕ} (hk : 0 < k) (hA : 0 < A) (e : ℕ) (a : ℕ → ℤ) :
    Witness.OrderInputs (fun n => (corrected k A e n (a n)).den) (center (k+3) (A+1)) := by
  obtain ⟨K,hK,horders⟩ := actual_orders hk hA (show (0:ℝ) ≤ 1 by norm_num)
  have ht : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h4 := log_pos (show (1:ℝ) < 4 by norm_num)
  refine ⟨log 4*2*(A+1:ℕ),overlapConstant A 1,2*((k:ℝ)+5),
    by positivity,overlap_pos A zero_le_one,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℕ),
    ht.eventually (eventually_ge_atTop (120:ℝ)),
    ht.eventually (eventually_ge_atTop (e:ℝ)),
    ht.eventually (eventually_ge_atTop ((K^4*16^3)*(4:ℕ).factorial))]
      with X hx hX he hroom
  have he' : (e:ℝ) ≤ 1*log X := by linarith
  obtain ⟨hΔ,hΔX,_⟩ := binary_width hx
  refine ⟨_,failed k A e,prime_budget (A+1) X,fun _ hn => failed_subset hn,?_,
    failed_overlap hA hx (by linarith) zero_le_one he'⟩
  intro n hn
  exact ⟨Rat.den_pos _,center_pos (by omega) _ _,
    horders X hx hX _ hΔ hΔX (binary_room hK hx hroom) e he' n hn (a n)⟩

/-- The same witness interface for the actual signed phases. It may be
instantiated with round of the phase or any other integer-valued function. -/
theorem signed_orders {k A : ℕ} (hk : 0 < k) (hA : 0 < A) (e : ℕ) (a : ℕ → ℤ) :
    Witness.OrderInputs (fun n => (R k (A*n+e) n + (a n : ℚ) / Witness.signedGrid A n).den)
      (center (k+3) (A+1)) := by
  simpa only [corrected_signed] using (row_orders hk hA e (fun n => (-1)^n*a n))

/-- The original s=7, B=2 grid, with arbitrary fixed displacement. -/
theorem point_orders (e : ℕ) (a : ℕ → ℤ) :
    Witness.OrderInputs (fun n => (point n e (a n)).den) (center 7 2) := by
  simpa only [corrected_one] using (row_orders (by decide : 0 < 4) one_pos e a)

end OddZeta.SingleRow

#lint+ docBlameThm

