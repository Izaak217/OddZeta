module

import Batteries.Tactic.Lint
public import OddZeta.GraphSieveLattice
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.GraphSieveAnalytic · v0.3.1

Uniform estimates for the perturbation, packing and determinant budget.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Finset


open Asym Curve Witness Filter
open scoped Topology

/-- The logarithmic determinant budget and the fixed Euler factors
are smaller than every given positive power. -/
theorem cost_power (g s : ℕ) (M : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ X : ℕ in atTop, 1 + 2*(tailCost g s (OddZeta.GraphSieve.budget (X^2:ℝ)):ℝ) + M ≤ (X:ℝ)^a := by
  let W := 8/Real.log 2
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B := 2*((g:ℝ)*s^2)*(2:ℝ)^s
  have hb : 0 ≤ B := by unfold B; positivity
  let F := 1 + B*(W+4) + |M|
  have hlim := (isLittleO_log_rpow_rpow_atTop ((1:ℕ):ℝ) ha).const_mul_left F
  filter_upwards [eventually_gt_atTop (0:ℕ),
    tendsto_natCast_atTop_atTop.eventually (Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop 1)), tendsto_natCast_atTop_atTop.eventually (hlim.def one_pos)]
    with X hx hl he
  have hx' := Nat.cast_pos (α := ℝ) |>.mpr hx
  have hl' := zero_lt_one.trans_le hl
  simp only [Real.rpow_natCast, Real.norm_eq_abs, pow_one,
    abs_of_nonneg (Real.rpow_nonneg hx'.le a),one_mul] at he
  have h₁ : (budget (X^2:ℝ):ℝ) + 1 ≤ (W+4)*Real.log X := by
    have h : 4 * Real.log (X^2:ℝ) / Real.log 2 = W * Real.log X := by
      unfold W
      rw [Real.log_pow]
      push_cast
      ring
    have hw : 0 < W := by unfold W; positivity
    have ht := Nat.ceil_lt_add_one (by positivity : 0 ≤ W * Real.log X)
    rw [budget,Nat.cast_add,h]
    push_cast
    linarith
  have h₂' : 2*(tailCost g s (OddZeta.GraphSieve.budget (X^2:ℝ)):ℝ) =
      B*((budget (X^2:ℝ):ℝ)+1) := by
    unfold B tailCost
    push_cast
    ring
  refine le_trans ?_ ((le_abs_self _).trans he)
  rw [h₂']
  unfold F
  linarith only [hl,mul_le_mul_of_nonneg_left h₁ hb,le_abs_self M,
    le_mul_of_one_le_right (abs_nonneg M) hl]

variable {ι : Type} [Fintype ι] {α β : ι → ℝ} {u : ℕ → ι → ℝ}

/-- Rational independence and an affine approximation of order one
already suffice for nonvanishing. -/
theorem nonzero (hi : LinearIndependent ℚ (fun j : Option ι => j.elim 1 α))
    (hu : ∀ i, Err 1 (fun n => u n i - (α i*n + β i))) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, X ≤ n → ∀ i, round (u n i) ≠ 0 := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ i, round (u n i) ≠ 0 := by
    apply eventually_all.mpr
    intro i
    have hα : α i ≠ 0 := hi.ne_zero (some i)
    have ha := abs_pos.mpr hα
    filter_upwards [displacement hu one_pos, eventually_gt_atTop (0:ℕ),
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ((|β i|+2)/|α i|))]
      with n he hn ht
    intro hz
    have hm := abs_sub_round (u n i)
    rw [hz,Int.cast_zero,sub_zero] at hm
    have he' := he i n le_rfl
    rw [Real.rpow_one,div_self (by positivity)] at he'
    have hp := (div_lt_iff₀ ha).mp ht
    have hh := abs_sub_abs_le_abs_sub (α i*n+β i) (u n i)
    have hk := abs_sub_abs_le_abs_sub (α i*n) (-(β i))
    rw [sub_neg_eq_add,abs_neg,abs_mul,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)] at hk
    linarith
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  exact (eventually_ge_atTop N).mono fun _ hx n hn => hN n (hx.trans hn)

/-- At the large-volume scale every narrower box can be packed with
a uniform additive loss of one boundary layer. -/
theorem packing_uniform (S : Finset Nat.Primes)
    (hr : ResidueDiscrepancy S (fun n i => α i*n)) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 0 < X → ∀ D : ℕ, sPart S D = D →
      ∀ P : ι → ℕ, (∀ i, sPart S (P i) = P i) → ∀ h : ι → ℝ,
        (∀ i, h i ≤ 1/2) → ∀ L : ℕ, (X:ℝ)^a ≤ volume X D P h/L →
        Packing α D P (widths X h) L C := by
  obtain ⟨C,hC,hp⟩ := pack hr ha
  refine ⟨C,hC,?_⟩
  intro X hx D hD P hP h hh L hL w b hw hw' T ht hT
  have h₁ := hp X (by exact_mod_cast hx) D hD P hP w b hw (hw' none)
    (fun i => (hw' (some i)).trans (hh i)) T ht hT
  exact h₁.trans (mul_le_mul_of_nonneg_left (add_le_add_right hL _) hC.le)

end OddZeta.GraphSieve
end

#lint+ docBlameThm
