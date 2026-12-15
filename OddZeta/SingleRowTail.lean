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
/-! # OddZeta.SingleRowTail · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel Filter

/-- The absolute log ratio in the individual-row theorem. -/
noncomputable def deviation (k A e n : ℕ) (a : ℤ) : ℝ :=
  |log (((corrected k A e n a).den:ℝ) / center (k+3) (A+1) n)|

/-- The ratio is a difference of logarithms, since both denominators
have positive integral representatives. -/
theorem deviation_eq (k A e n : ℕ) (a : ℤ) :
    deviation k A e n a = |log (corrected k A e n a).den - log (center (k+3) (A+1) n)| := by
  rw [deviation,log_div (Nat.cast_ne_zero.mpr (Rat.den_ne_zero _))
    (Nat.cast_ne_zero.mpr (center_pos (by omega) _ _).ne')]

/-- Among all integer corrections the supremum is attained. In particular
there is no strictness loss when the supremum equals the threshold. -/
theorem deviation_max {A n : ℕ} (hA : 0 < A) (hn : 0 < n) (k e : ℕ) :
    ∃ a : ℤ, (⨆ z : ℤ, deviation k A e n z) = deviation k A e n a ∧
      ∀ z : ℤ, deviation k A e n z ≤ deviation k A e n a := by
  let N := (A+1)*n+e
  let f := fun q : ℕ => |log ((q:ℝ) / center (k+3) (A+1) n)|
  have hf : (Set.range (deviation k A e n)).Finite := by
    apply ((Set.finite_Iic (sharp k N n)).image f).subset
    rintro _ ⟨a,rfl⟩
    exact ⟨(corrected k A e n a).den,Nat.le_of_dvd (sharp_pos _ _ _)
      (sharp_corrected hA hn le_rfl k a),rfl⟩
  obtain ⟨x,hx,hm⟩ := hf.toFinset.exists_max_image id
    (hf.toFinset_nonempty.mpr (Set.range_nonempty _))
  obtain ⟨a,rfl⟩ := hf.mem_toFinset.mp hx
  have hs : IsGreatest (Set.range (deviation k A e n)) (deviation k A e n a) :=
    ⟨⟨a,rfl⟩,fun _ h => hm _ (hf.mem_toFinset.mpr h)⟩
  exact ⟨a,hs.isLUB.ciSup_eq,fun z => hs.2 ⟨z,rfl⟩⟩

/-- The actual exceptional set, defined using the full supremum. -/
noncomputable def badRows (k A e X : ℕ) (Δ : ℝ) : Finset ℕ := by
  classical
  exact (Ico X (2*X)).filter fun n => Δ ≤ ⨆ a : ℤ, deviation k A e n a

/-- The exceptional rows lie in the specified block. -/
theorem bad_subset (k A e X : ℕ) (Δ : ℝ) : badRows k A e X Δ ⊆ Ico X (2*X) := by
  classical
  exact filter_subset _ _

/-- An exact integer test for membership, valid on every positive block. -/
theorem mem_badRows {k A e X n : ℕ} {Δ : ℝ} (hA : 0 < A) (hx : 0 < X) :
    n ∈ badRows k A e X Δ ↔ n ∈ Ico X (2*X) ∧ ∃ a : ℤ, Δ ≤ deviation k A e n a := by
  classical
  rw [badRows,mem_filter]
  constructor
  · rintro ⟨hn,ht⟩
    obtain ⟨a,ha,_⟩ := deviation_max hA (hx.trans_le (mem_Ico.mp hn).1) k e
    exact ⟨hn,a,ht.trans_eq ha⟩
  · rintro ⟨hn,a,ha⟩
    obtain ⟨b,hb,hm⟩ := deviation_max hA (hx.trans_le (mem_Ico.mp hn).1) k e
    exact ⟨hn,(ha.trans (hm a)).trans_eq hb.symm⟩

/-- The complete uniform individual-row tail estimate for the actual
reduced denominator and its actual center. This includes the whole
nontrivial range X^(2/3) ≤ Δ ≤ X and extends down to any positive
threshold via the elementary block bound. -/
theorem individual_rows {k A : ℕ} {C : ℝ} (hk : 0 < k) (hA : 0 < A) (hC : 0 ≤ C) :
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ X : ℕ in atTop, ∀ e : ℕ, (e:ℝ) ≤ C * log X →
      ∀ Δ : ℝ, 0 < Δ → Δ ≤ X →
        ((badRows k A e X Δ).card:ℝ) ≤ T*(X/Δ)^3*(1+log (X/Δ)) := by
  obtain ⟨K,hK,hord⟩ := actual_orders hk hA hC
  let U : ℝ := log 4 * 2 * (A+1:ℕ)
  let V := overlapConstant A C
  let D : ℝ := 2*((k:ℝ)+5)
  let T := max (K^4) (4*U*D*shrink U V D)
  have hlog := log_pos (show (1:ℝ) < 4 by norm_num)
  have hU : 0 < U := by unfold U; positivity
  have hV : 0 < V := overlap_pos A hC
  have hD : 0 < D := by unfold D; positivity
  have hK' : 1 ≤ K^4 := one_le_pow₀ (by linarith)
  have hT : 0 < T := (zero_lt_one.trans_le hK').trans_le (le_max_left _ _)
  have ht : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨T,hT,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℕ),ht.eventually (eventually_ge_atTop (120:ℝ)),
    ht.eventually (eventually_ge_atTop ((4*U*V*D^2)^3*(7:ℕ).factorial))]
    with X hx hX hlarge
  intro e he Δ hΔ hΔX
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hI := bad_subset k A e X Δ
  have hR := (one_le_div hΔ).mpr hΔX
  have hL := log_nonneg hR
  by_cases hfit : K^4*((X:ℝ)/Δ)^3 ≤ X
  · have hrange : ((X:ℝ)/Δ)^3 ≤ X :=
      (le_mul_of_one_le_left (by positivity) hK').trans hfit
    have hbad : ∀ n ∈ badRows k A e X Δ, ∃ q W : ℕ, 0 < q ∧ 0 < W ∧
        LocalOrders q W (failed k A e n) D Δ ∧ Δ ≤ |log q - log W| := by
      intro n hn
      obtain ⟨hn',a,ha⟩ := (mem_badRows hA (by omega)).mp hn
      rw [deviation_eq] at ha
      exact ⟨_,_,Rat.den_pos _,center_pos (by omega) _ _,
        hord X hx hX Δ hΔ hΔX hfit e he n hn' a,ha⟩
    have hp := failed_overlap (k:=k) hA hx (by linarith) hC he
    have hh := ray_tail hI _ (failed k A e) hx' hU hV hD hΔ hΔX hrange hlarge
      (prime_budget (A+1) X) (fun _ hn => failed_subset (hI hn)) hbad
      (fun n hn m hm => hp n (hI hn) m (hI hm))
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by linarith))
  · have hc := card_le_card hI
    rw [Nat.card_Ico,show 2*X-X=X by omega] at hc
    exact (Nat.cast_le.mpr hc).trans ((le_of_not_ge hfit).trans
      ((mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
        (le_mul_of_one_le_right (by positivity) (by linarith))))

end OddZeta.SingleRow

#lint+ docBlameThm

