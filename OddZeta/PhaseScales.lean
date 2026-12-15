module

import Batteries.Tactic.Lint
public import OddZeta.PhaseSignal
public import OddZeta.PhaseCountBlocks
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! # OddZeta.PhaseScales · v0.3.1

Uniform conversion from polynomial delay costs to subpower bounds.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Search.Phase

open Filter Finset Real Asym Asym.Ray
open scoped Topology


/-- The dyadic delay window is a polynomial multiplier window. -/
theorem included {n e : ℕ} (hn : 2 ≤ n) (he : e ≤ E n) :
    multiplier 1 e ≤ (n:ℝ)^8 := by
  have hN : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < E n := Nat.clog_pos (by decide : 1 < 2) (by omega)
  have hb : (2:ℝ)^(E n).pred < n := by
    exact_mod_cast Nat.pow_pred_clog_lt_self 2 (by omega : 1 < n)
  have hv : (2:ℝ)^e ≤ (n:ℝ)^2 := by
    refine (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) he).trans ?_
    rw [← Nat.succ_pred_eq_of_pos hp,pow_succ,sq (n:ℝ)]
    gcongr
  rw [multiplier_eq (by decide)]
  norm_num
  calc
    _ = ((2:ℝ)^e)^4 := by rw [←pow_mul,mul_comm,pow_mul]; norm_num
    _ ≤ ((n:ℝ)^2)^4 := pow_le_pow_left₀ (by positivity) hv 4
    _ = _ := by rw [← pow_mul]

/-- A fixed power of the dyadic exponent is smaller than every positive power of the row. -/
theorem absorb (K : ℝ) (b : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ e, e ≤ E n → K * (1+(e:ℝ))^b ≤ (n:ℝ)^a := by
  let L := 3 / log 2
  have hl : 0 < log 2 := log_pos (by norm_num)
  have ht := (isLittleO_log_rpow_rpow_atTop b ha).const_mul_left (|K| * L^b)
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [hn.eventually (ht.def one_pos),eventually_ge_atTop (2:ℕ)] with n hh hn'
  have hb := PowerWindows.offset_log hn'
  have hv : 1 + (E n:ℝ) ≤ L * log n := by
    unfold L
    rw [div_mul_eq_mul_div,le_div_iff₀ hl,add_comm]
    exact hb
  simp only [rpow_natCast,Real.norm_eq_abs,one_mul,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) a)] at hh
  intro e he
  have hu : 1+(e:ℝ) ≤ L * log n :=
    (add_le_add_right (Nat.cast_le.mpr he) 1).trans hv
  calc
    _ ≤ |K| * (L * log n)^b :=
      mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (by positivity) hu _) (by positivity)
        (abs_nonneg _)
    _ = |K| * L^b * log n ^ b := by rw [mul_pow,mul_assoc]
    _ ≤ _ := (le_abs_self _).trans hh

/-- Remove the polynomial delay loss on the full dyadic window. -/
theorem dyadic {f : ℕ → ℕ → ℝ} {d : ℕ} (h : WindowErr 1 8 d f)
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ e, e ≤ E n → |f n e| ≤ (n:ℝ)^a / (n:ℝ)^d := by
  obtain ⟨K,b,hk⟩ := h.bound
  filter_upwards [eventually_ge_atTop (2:ℕ),hk,absorb K b ha] with n hn h1 h2
  intro e he
  refine (h1 e (included hn he)).trans ?_
  rw [eps,div_pow,one_pow,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (h2 e he) (by positivity)

/-- A fixed power window absorbs all polynomial delay losses into one short scale Z. -/
theorem in_window {f : ℕ → ℕ → ℝ} {d : ℕ} (h : WindowErr 1 8 d f)
    {M : ℕ} (hM : 0 < M) :
    ∀ᶠ Z : ℝ in atTop, ∀ n : ℕ, Z^M ≤ (n:ℝ) → (n:ℝ) ≤ Z^(M+1) →
      ∀ e, e ≤ E n → |f n e| ≤ Z/(n:ℝ)^d := by
  let a : ℝ := 1/((M:ℝ)+1)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.1 (dyadic h ha)
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (N:ℝ)] with Z hz hn
  intro n hl hu e he
  have h₀ := hn.trans ((le_self_pow₀ hz hM.ne').trans hl)
  refine (hN n (Nat.cast_le.mp h₀) e he).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  refine (rpow_le_rpow (Nat.cast_nonneg _) hu ha.le).trans_eq ?_
  rw [← Real.rpow_natCast_mul (zero_le_one.trans hz),Nat.cast_add,Nat.cast_one]
  unfold a
  rw [mul_one_div_cancel (by positivity : (M:ℝ)+1 ≠ 0),Real.rpow_one]

end OddZeta.Search.Phase
end

#lint+ docBlameThm
