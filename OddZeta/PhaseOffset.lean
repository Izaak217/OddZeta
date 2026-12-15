module

import Batteries.Tactic.Lint
public import OddZeta.PhaseMeasure
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseOffset · v0.3.1

Separation of restored offsets by the cubic coefficient.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Search.Phase

open Filter Finset Real Asym Asym.Ray SingleRow
open scoped Topology


open Polynomial

/-- Integral fourth-degree coefficient of the difference of offsets. -/
def drift (e : ℕ) : ℤ := 45*(e:ℤ)^2-99*e

set_option maxHeartbeats 1000000 in
/-- The constant of the restored phase, with its delay dependence made explicit. -/
theorem lambda_drift (e : ℕ) :
    Ray.lambda 1 e 4 - Ray.lambda 1 0 4 =
    (e:ℝ)*((-256/225)*(Real.log 2)^3) +
    (drift e:ℝ)*((4096/324000)*(Real.log 2)^4) := by
  have ha : 0 < (1:ℕ) := by decide
  have hq (a : ℚ) : algebraMap ℚ ℝ a = (a:ℝ) := rfl
  simp only [Ray.lambda]
  rw [← eval_shifted ha e 4 1 (by decide), ← eval_shifted ha e 4 2 (by decide),
      ← eval_shifted ha 0 4 1 (by decide), ← eval_shifted ha 0 4 2 (by decide)]
  norm_num [shiftedPoly,sum_range_succ,entry,ratio,point,Nat.descFactorial,
    Nat.factorial,Nat.choose,hq,drift,map_ofNat]
  ring

/-- The small linear form arising from two different offsets at the same order. -/
theorem exclude_offsets (h : LogTwoMeasure) :
    ∀ᶠ M : ℕ in atTop, ∀ᶠ Z : ℝ in atTop, ∀ (e j : ℕ) (m : ℤ),
      (e:ℝ) ≤ Z → (j:ℝ) ≤ Z → |(m:ℝ)| ≤ Z^4 →
      |(m:ℝ) + Ray.lambda 1 e 4 - Ray.lambda 1 j 4| ≤ Z^4 / Z^M → e = j := by
  let g : Fin 3 → ℕ := ![0,3,4]
  let q : Fin 3 → ℚ := ![1,-256/225,4096/324000]
  have hg : Function.Injective g := by decide
  have hq : ∀ i, q i ≠ 0 := by intro i; fin_cases i <;> norm_num [q]
  filter_upwards [exclude_forms h hg hq 4 4] with M hm
  filter_upwards [hm,eventually_ge_atTop (300:ℝ)] with Z hz h1
  intro e j m he hj hH hu
  have hp : 1 ≤ Z := by linarith
  have h₀ : 0 < Z := by linarith
  have hD (i : ℕ) (hi : (i:ℝ) ≤ Z) : |(drift i:ℝ)| ≤ 144*Z^2 := by
    unfold drift
    push_cast
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    have hv : (i:ℝ) ≤ Z^2 := hi.trans (le_self_pow₀ hp (by decide))
    linarith [pow_le_pow_left₀ (Nat.cast_nonneg i) hi 2]
  have hm' : 300 * Z^2 ≤ Z^4 := by
    have hw := mul_le_mul_of_nonneg_right (h1.trans (le_self_pow₀ hp (by decide : 2 ≠ 0)))
      (sq_nonneg Z)
    nlinarith only [hw]
  let v : Fin 3 → ℤ := ![m,(e:ℤ)-j,drift e-drift j]
  have hv : ∀ i, |(v i:ℝ)| ≤ Z^4 := by
    intro i
    fin_cases i
    · exact hH
    · change |(((e:ℤ)-j:ℤ):ℝ)| ≤ _
      push_cast
      rw [abs_le]
      have hle : Z ≤ Z^4 := le_self_pow₀ hp (by decide)
      constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) e,Nat.cast_nonneg (α:=ℝ) j]
    · change |((drift e-drift j:ℤ):ℝ)| ≤ _
      rw [Int.cast_sub]
      exact (abs_sub _ _).trans (by linarith [hD e he,hD j hj,sq_nonneg Z])
  have hf : (∑ i, (v i:ℝ) * ((q i:ℝ) * Real.log 2 ^ g i)) =
      (m:ℝ) + Ray.lambda 1 e 4 - Ray.lambda 1 j 4 := by
    norm_num [v,q,g,Fin.sum_univ_succ]
    linarith only [lambda_drift e,lambda_drift j]
  have h0 := hz v hv (by rw [hf]; exact hu)
  have : (e:ℤ) - j = 0 := congrFun h0 1
  exact_mod_cast sub_eq_zero.mp this

end OddZeta.Search.Phase
end

#lint+ docBlameThm
