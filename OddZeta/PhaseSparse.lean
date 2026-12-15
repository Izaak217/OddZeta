module

import Batteries.Tactic.Lint
public import OddZeta.PhaseAccuracy
public import OddZeta.PhaseJet
public import OddZeta.PhaseCoefficients
public import OddZeta.PhaseConic
public import OddZeta.PhaseCount
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseSparse · v0.3.1

The integral conic test for the actual rational phase list.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Search.Phase

open Filter Finset Real Asym Asym.Ray SingleRow
open scoped Topology


private theorem close_of_error {a b m Z x : ℝ} (hz : 4 ≤ Z) (hx : 0 < x)
    (h : |a-m| ≤ 2/x^3) (h' : |2*(a-b)| ≤ Z/x^3) : |m-b| ≤ Z/x^3 := by
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h'
  have ha : 2/x^3 + Z/x^3/2 ≤ Z/x^3 := by field_simp; linarith
  have hb := abs_sub_le m a b
  rw [abs_sub_comm m a] at hb
  linarith

set_option maxHeartbeats 800000 in
/-- The finite test admits at most four distinct orders per common delay
in every sufficiently late power window of a fixed exponent. -/
theorem sparse (h : LogTwoMeasure) :
    ∃ M : ℕ, 0 < M ∧ ∀ᶠ Z : ℝ in atTop, ∀ e : ℕ, ∀ f : Fin 5 → ℕ,
      (∀ i, Z^M ≤ (f i:ℝ) ∧ (f i:ℝ) ≤ Z^(M+1) ∧ Pass (f i) e) →
      ¬ Function.Injective f := by
  obtain ⟨M,hm,hc⟩ := ((eventually_gt_atTop (0:ℕ)).and (no_five h)).exists
  obtain ⟨K,_,hK⟩ := reciprocal_lower
  obtain ⟨d,hd,hr⟩ := ray_control (by decide : 0 < (1:ℕ))
    (by decide : 0 < (4:ℕ)) (by decide : 0 < (8:ℕ))
  obtain ⟨N,hN⟩ := eventually_atTop.1 pass_near
  refine ⟨M,hm,?_⟩
  filter_upwards [hc,in_window hd hm,in_window (hr.scale 2) hm,
    in_window reciprocal_cost hm,eventually_ge_atTop (720:ℝ),eventually_ge_atTop K,
    eventually_ge_atTop (N:ℝ),eventually_ge_atTop |Ray.slope 1 4|] with
    Z hcon hd' hr' ht hZ hK' hn hs
  intro e f hf hinj
  have hz : 1 ≤ Z := by linarith
  have hx : Z ≤ Z^M := le_self_pow₀ hz hm.ne'
  have hp (i : Fin 5) := (hf i).2.2
  have he (i : Fin 5) := (hp i).1
  have hnear (i : Fin 5) :=
    hN (f i) (Nat.cast_le.mp (hn.trans (hx.trans (hf i).1))) e (hp i)
  choose m hm' using hnear
  have hsz : Sizes Z (Z^M) (Ray.slope 1 4) (Ray.rho 1 e 4) (d e) := by
    refine ⟨hZ,hz.trans hx,hs,?_,?_,?_⟩
    · simpa using ht _ (hf 0).1 (hf 0).2.1 e (he 0)
    · exact (hK e).trans (mul_le_mul_of_nonneg_right hK' (abs_nonneg _))
    · simpa using hd' _ (hf 0).1 (hf 0).2.1 e (he 0)
  have hcl (i : Fin 5) :
      Close Z (Z^M) (Ray.slope 1 4) (Ray.lambda 1 e 4) (Ray.rho 1 e 4) (d e)
        (f i:ℤ) (m i) := by
    have ha := (hf i).1
    have hb := (hf i).2.1
    refine ⟨?_,?_,?_⟩
    · simpa using ha
    · rw [pow_succ'] at hb
      simpa using hb
    · rw [Int.cast_natCast]
      exact close_of_error (by linarith) (zero_lt_one.trans_le (hz.trans (hx.trans ha)))
        (hm' i) (hr' _ ha hb e (he i))
  exact (hcon hsz hcl) (fun i j hij => hinj (Int.ofNat_injective hij))

/-- The phase condition alone has logarithmic total output. -/
theorem total (h : LogTwoMeasure) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℕ, 2 ≤ Y → ∀ S : Finset (ℕ × ℕ),
      (∀ x ∈ S, x.1 ≤ Y ∧ Pass x.1 x.2) → (S.card:ℝ) ≤ C*Real.log Y :=
  count_power_windows (sparse h) fun _ _ hp => hp.1

end OddZeta.Search.Phase
end

#lint+ docBlameThm
