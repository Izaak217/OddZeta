module

import Batteries.Tactic.Lint
public import OddZeta.RaysCount
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysVolume · v0.3.1

Volume comparison with freely decided boundary rows.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Filter Finset Curve Topology


open Asym Real


variable {ι : Type} [Fintype ι] {α : ι → ℝ} {r lo hi : Option ι → ℝ}
    {D L : ℕ} {P : ι → ℕ} {T : Finset (Option ι → ℤ)} {m : Option ι → ℕ}

/-- A uniform bound for the volume change under perturbation of all faces. -/
def volumeCost (ι : Type) [Fintype ι] : ℝ :=
  7*(Fintype.card (Option ι):ℝ)*2^(Fintype.card (Option ι)-1)

/-- The volume comparison constant is positive. -/
theorem volumeCost_pos (ι : Type) [Fintype ι] : 0 < volumeCost ι := by
  have := Fintype.card_pos (α:=Option ι)
  unfold volumeCost
  positivity

/-- Raising a side distortion to the dimension still costs only a constant times 1/L. -/
theorem radius_power (ι : Type) [Fintype ι] (hL : 8 ≤ L) {z : ℝ}
    (hz : |z-1| ≤ 7/(L:ℝ)) :
    |z^Fintype.card (Option ι)-1| ≤ volumeCost ι / L := by
  have hL' : (8:ℝ) ≤ L := by exact_mod_cast hL
  have h₁ : (7:ℝ)/L ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hm : max |z| |(1:ℝ)| ≤ 2 :=
    max_le (abs_le.mpr (by constructor <;> linarith only [abs_le.mp (hz.trans h₁)]))
      (by norm_num)
  have hh := abs_pow_sub_pow_le z 1 (Fintype.card (Option ι))
  rw [one_pow] at hh
  refine hh.trans ?_
  unfold volumeCost
  calc
    _ ≤ 7/(L:ℝ) * Fintype.card (Option ι)*2^(Fintype.card (Option ι)-1) := by
      gcongr
    _ = _ := by ring

variable [DecidableEq ι]

/-- An upper cap and a complete strict interior determine the volume
up to a first-order error. No graph condition enters this estimate. -/
theorem Covers.volume (hc : Covers α D P L r) (hL : 8 ≤ L)
    (hr : ∀ l, 0 < r l) (hd : ∀ l : Option ι, 0 < l.elim D P)
    (hw : Window T α D P m L r lo hi) (hlen : ∀ l, r l ≤ hi l-lo l)
    (hfill : ∀ z, dividesRow D P z →
      (∀ l, lo l + r l/L < linear α z l ∧ linear α z l < hi l - r l/L) → z ∈ T) :
    |(T.card:ℝ) - ∏ l : Option ι, (hi l-lo l)/l.elim D P| ≤
      volumeCost ι * (∏ l : Option ι, (hi l-lo l)/l.elim D P) / L := by
  let w := fun l : Option ι => (hi l-lo l)/l.elim D P
  let c := 7/(L:ℝ)
  have hL' : (8:ℝ) ≤ L := by exact_mod_cast hL
  have hLp : 0 < L := by omega
  have hcp : 0 < c := by unfold c; positivity
  have hc₁ : c ≤ 1 := (div_le_one (by positivity : (0:ℝ) < L)).mpr (by linarith)
  have h₀ l := (hr l).trans_le (hlen l)
  have hw₀ l : 0 ≤ w l := div_nonneg (h₀ l).le (Nat.cast_nonneg _)
  have hv : 0 ≤ ∏ l, w l := prod_nonneg (fun l _ => hw₀ l)
  have h₁ l : 7*(r l/L) ≤ c*(hi l-lo l) := by
    rw [show 7*(r l/L)=c*r l by unfold c;ring]
    exact mul_le_mul_of_nonneg_left (hlen l) hcp.le
  have h₂ l := mul_le_of_le_one_left (h₀ l).le hc₁
  have h₃ l := div_pos (hr l) (by positivity : (0:ℝ) < L)
  have houter : (T.card:ℝ) ≤ (1+c)^Fintype.card (Option ι) * ∏ l, w l := by
    refine (Mesh.outer hc hLp hr hd
      (lo:=fun l => lo l - r l/L) (hi:=fun l => hi l+r l/L)
      (fun l => by linarith only [h₀ l,h₃ l]) hw.div hw.cap).trans ?_
    calc
      _ ≤ ∏ l, (1+c)*w l := by
        apply prod_le_prod₀
        · intro l _
          exact div_nonneg (by linarith only [h₀ l,h₃ l]) (Nat.cast_nonneg _)
        · intro l _
          unfold w
          rw [← mul_div_assoc (1+c)]
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
          linarith only [h₁ l,h₃ l]
      _ = _ := by rw [prod_mul_distrib,prod_const,card_univ]
  have hinner : (1-c)^Fintype.card (Option ι) * (∏ l, w l) ≤ (T.card:ℝ) := by
    refine le_trans ?_ (Mesh.inner hc hLp hr hd
      (lo:=fun l => lo l + r l/L) (hi:=fun l => hi l-r l/L)
      (fun l => by linarith only [h₁ l,h₂ l]) hfill)
    calc
      _ = ∏ l, (1-c)*w l := by rw [prod_mul_distrib,prod_const,card_univ]
      _ ≤ _ := by
        apply prod_le_prod₀ (fun l _ => mul_nonneg (sub_nonneg.mpr hc₁) (hw₀ l))
        intro l _
        unfold w
        rw [← mul_div_assoc (1-c)]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        linarith only [h₁ l]
  have ha := (abs_le.mp (radius_power ι hL (z:=1+c) (by
    rw [add_sub_cancel_left,abs_of_pos hcp]))).2
  have hb := (abs_le.mp (radius_power ι hL (z:=1-c) (by
    rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos hcp]))).1
  change |(T.card:ℝ) - ∏ l, w l| ≤ volumeCost ι * (∏ l, w l) / L
  rw [mul_div_right_comm]
  exact abs_le.mpr ⟨by linarith only [hinner,mul_le_mul_of_nonneg_right hb hv],
    by linarith only [houter,mul_le_mul_of_nonneg_right ha hv]⟩

end OddZeta.GraphSieve
end

#lint+ docBlameThm
