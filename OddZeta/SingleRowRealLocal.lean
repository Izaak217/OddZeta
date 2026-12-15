module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowRealWidth
public import OddZeta.SingleRowRealMean
public import OddZeta.SingleRowMovingMean
/-! # OddZeta.SingleRowRealLocal · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Filter

/-- The local mean scale at the rounded endpoint is bounded by twice
the scale at the real endpoint. -/
theorem local_scale {X : ℝ} (hx : 1≤X) (hl : 120≤log X) :
    (⌈X⌉₊:ℝ)^((2:ℝ)/3)*(log ⌈X⌉₊)^((1:ℝ)/3) ≤
      2*(X^((2:ℝ)/3)*(log X)^((1:ℝ)/3)) := by
  have hp : 0<X := by linarith
  have ht : 0<log X := by linarith
  have h₀ : (⌈X⌉₊:ℝ) ≤ 2*X := by linarith only [hx,Nat.ceil_lt_add_one hp.le]
  have h₁ := log_le_log hp (Nat.le_ceil X)
  have h₂ := log_le_log (hp.trans_le (Nat.le_ceil X)) h₀
  rw [log_mul (by norm_num) hp.ne'] at h₂
  have h₃ : log ⌈X⌉₊ ≤ 2*log X := by linarith only [hl,h₂,log_two_lt_d9]
  refine (mul_le_mul (Real.rpow_le_rpow (by positivity) h₀ (by norm_num : (0:ℝ)≤2/3))
    (Real.rpow_le_rpow (ht.le.trans h₁) h₃ (by norm_num : (0:ℝ)≤1/3))
    (Real.rpow_nonneg (ht.le.trans h₁) _) (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) hp.le,Real.mul_rpow (by norm_num) ht.le,
    mul_mul_mul_comm,← Real.rpow_add (by norm_num : (0:ℝ)<2),
    show (2:ℝ)/3+1/3=1 by norm_num,Real.rpow_one]

/-- Local mean bounds for arbitrary real half-open subintervals.
Both normalizations are included, by the number of orders and by the
geometric length. -/
theorem diagonal_local_real {k : ℕ} (hk : 0<k) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℝ in atTop, ∀ e : ℕ, e≤1 →
      ∀ a L : ℝ, X≤a → a+L≤2*X → (X/log X)^((1:ℝ)/3)≤L →
        let I := realInterval a (a+L)
        0<I.card ∧ (∑ n ∈ I, diagDeviation k e n)/I.card ≤
          C*X^((2:ℝ)/3)*(log X)^((1:ℝ)/3) ∧
          (∑ n ∈ I, diagDeviation k e n)/L ≤ C*X^((2:ℝ)/3)*(log X)^((1:ℝ)/3) := by
  obtain ⟨U,hU,h⟩ := diagonal_local hk
  refine ⟨16*U,by positivity,?_⟩
  filter_upwards [eventually_ceiling h,eventually_ge_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (120:ℝ))] with X hX hx hlog
  intro e he a L ha hl hh
  change meanWidth X ≤ L at hh
  let I := realInterval a (a+L)
  obtain ⟨b,r,hb,hr,hw,hc,hL,hi⟩ := real_pad hx hlog ha hl hh
  have hp : (0:ℝ)<r := zero_lt_one.trans_le ((ceil_width hx hlog).1.trans hw)
  have hp' := Nat.cast_pos.mp hp
  have hc' : 0<I.card := by change r≤4*I.card at hc; omega
  have h₀ := (div_le_iff₀ hp).mp (hX e he b r hb hr hw)
  have h₁ : (∑ n ∈ I, diagDeviation k e n) ≤
      U*(⌈X⌉₊:ℝ)^((2:ℝ)/3)*(log ⌈X⌉₊)^((1:ℝ)/3)*r :=
    (sum_le_sum_of_subset_of_nonneg hi (fun n _ _ => diag_nonneg k e n)).trans h₀
  have h₂ {t : ℝ} (ht : 0<t) (hm : (r:ℝ)≤8*t) :
      (∑ n ∈ I, diagDeviation k e n)/t ≤ 16*U*X^((2:ℝ)/3)*(log X)^((1:ℝ)/3) := by
    rw [div_le_iff₀ ht]
    have hx' : 0<X := by linarith
    have hl' : 0<log X := by linarith
    rw [mul_assoc U] at h₁
    refine h₁.trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (local_scale hx hlog) hU.le) hp.le).trans ?_
    refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq ?_
    ring
  have h₃ : (r:ℝ) ≤ 4*I.card := by exact_mod_cast hc
  exact ⟨hc',h₂ (Nat.cast_pos.mpr hc') (by linarith [Nat.cast_nonneg (α:=ℝ) I.card]),
    h₂ (by linarith only [hp,hL]) hL⟩

/-- The logarithmic supremum against any fixed real center is a maximum.
Every reduced denominator divides the same positive clearing integer. -/
theorem center_max {A n : ℕ} (hA : 0<A) (hn : 0<n) (k e : ℕ) (c : ℝ) :
    ∃ a : ℤ, (⨆ z : ℤ, |log (corrected k A e n z).den-c|) =
      |log (corrected k A e n a).den-c| ∧
      ∀ z : ℤ, |log (corrected k A e n z).den-c| ≤ |log (corrected k A e n a).den-c| := by
  let f := fun z : ℤ => |log (corrected k A e n z).den-c|
  let N := (A+1)*n+e
  have hf : (Set.range f).Finite := by
    apply ((Set.finite_Iic (sharp k N n)).image (fun q : ℕ => |log q-c|)).subset
    rintro _ ⟨a,rfl⟩
    exact ⟨(corrected k A e n a).den,Nat.le_of_dvd (sharp_pos _ _ _)
      (sharp_corrected hA hn le_rfl k a),rfl⟩
  obtain ⟨x,hx,hm⟩ := hf.toFinset.exists_max_image id
    (hf.toFinset_nonempty.mpr (Set.range_nonempty _))
  obtain ⟨a,rfl⟩ := hf.mem_toFinset.mp hx
  have hs : IsGreatest (Set.range f) (f a) :=
    ⟨⟨a,rfl⟩,fun _ h => hm _ (hf.mem_toFinset.mpr h)⟩
  exact ⟨a,hs.isLUB.ciSup_eq,fun z => hs.2 ⟨z,rfl⟩⟩

/-- The quantity D(n) of the diagonal bounds is attained at an integer
correction on every positive row. -/
theorem diag_max {n : ℕ} (hn : 0<n) (k e : ℕ) :
    ∃ a : ℤ, diagDeviation k e n = |log (corrected k 1 e n a).den-diagCenter (k+3) n| ∧
      ∀ z : ℤ, |log (corrected k 1 e n z).den-diagCenter (k+3) n| ≤
        |log (corrected k 1 e n a).den-diagCenter (k+3) n| :=
  center_max one_pos hn k e _

/-- The free-start mean also uses an attained maximum, including starts
beyond the strip. -/
theorem moving_max {n N : ℕ} (hn : 0<n) (hl : n≤N) (k : ℕ) :
    ∃ a : ℤ, movingDeviation k n N = |log (moving k n N a).den-movingCenter (k+3) n N| ∧
      ∀ z : ℤ, |log (moving k n N z).den-movingCenter (k+3) n N| ≤
        |log (moving k n N a).den-movingCenter (k+3) n N| := by
  simp only [movingDeviation,moving_eq hl]
  exact center_max one_pos hn k _ _

end OddZeta.SingleRow

#lint+ docBlameThm

