module

import Batteries.Tactic.Lint
public import OddZeta.RaysCount
public import OddZeta.GraphSieveLattice
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysPacking · v0.3.1

Uniform counting on thin translated strips from finite-type covering.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Filter Finset Curve Topology


open Asym Real


variable {ι : Type} [Fintype ι] {α : ι → ℝ} {r : Option ι → ℝ}
    {D L : ℕ} {P : ι → ℕ}

/-- A uniform packing factor depending only on the dimension. -/
def packCost (ι : Type) [Fintype ι] : ℝ := 19^Fintype.card (Option ι)

/-- The packing factor is positive. -/
theorem packCost_pos (ι : Type) [Fintype ι] : 0 < packCost ι := by
  unfold packCost
  positivity

/-- Ignoring factors of two on the error axes gives a lower bound for the volume. -/
theorem divisibility_volume (D : ℕ) (P : ι → ℕ) {w : Option ι → ℝ}
    (hw : ∀ l, 0 < w l) :
    (∏ l : Option ι, w l / l.elim D P) ≤ boxVolume D P w := by
  rw [Fintype.prod_option,boxVolume]
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀
    (fun i _ => div_nonneg (hw (some i)).le (Nat.cast_nonneg _)) ?_)
    (div_nonneg (hw none).le (Nat.cast_nonneg _))
  intro i _
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith only [hw (some i)]

variable [DecidableEq ι]

/-- Each translated window has its expected upper bound up to the
volume of one boundary layer, even when some widths are very small. -/
theorem Covers.packing (hc : Covers α D P L r) (hL : 0 < L)
    (hr : ∀ l, 0 < r l) (hd : ∀ l : Option ι, 0 < l.elim D P) :
    Packing α D P r L (packCost ι) := by
  intro w b hw hw' T ht hbox
  let lo := fun l => b l - 8*w l
  let hi := fun l => b l + 8*w l
  have hlen l : lo l ≤ hi l := by unfold lo hi; linarith only [hw l]
  have hout := Mesh.outer hc hL hr hd hlen ht (by
    intro z hz l
    unfold lo hi
    constructor <;> linarith only [abs_le.mp (hbox z hz l)])
  have bound (y : Option ι → ℝ) (hy : ∀ l, 0 < y l)
      (hye : ∀ l, 16*w l+3*(r l/L) ≤ 19*y l) :
      (T.card:ℝ) ≤ packCost ι * boxVolume D P y := by
    refine hout.trans ?_
    calc
      _ ≤ ∏ l : Option ι, (19:ℝ)*(y l/l.elim D P) := by
        apply prod_le_prod₀
        · intro l _
          exact div_nonneg (add_nonneg (sub_nonneg.mpr (hlen l))
            (mul_nonneg (by norm_num) (div_nonneg (hr l).le (Nat.cast_nonneg _))))
            (Nat.cast_nonneg _)
        · intro l _
          rw [← mul_div_assoc (19:ℝ)]
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
          unfold lo hi
          linarith only [hye l]
      _ = packCost ι * ∏ l : Option ι, y l/l.elim D P := by
        rw [prod_mul_distrib,prod_const,card_univ,packCost]
      _ ≤ _ := mul_le_mul_of_nonneg_left (divisibility_volume D P hy) (packCost_pos ι).le
  by_cases h : ∀ l, r l/L ≤ w l
  · refine (bound w hw (fun l => by linarith only [h l])).trans ?_
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (div_nonneg (boxVolume_nonneg D P hr) (Nat.cast_nonneg _)))
      (packCost_pos ι).le
  push Not at h
  obtain ⟨i,hi'⟩ := h
  have hh := bound (narrow r i (1/L)) (by
    intro l
    unfold narrow
    have := hr l
    split <;> positivity) (by
    intro l
    unfold narrow
    split
    · next he =>
        subst l
        rw [one_div,inv_mul_eq_div]
        linarith only [hi']
    · rw [one_mul]
      linarith only [hw' l,div_le_self (hr l).le (by exact_mod_cast hL : (1:ℝ) ≤ L)])
  rw [boxVolume_narrow,one_div,inv_mul_eq_div] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (boxVolume_nonneg D P hw)) (packCost_pos ι).le)

end OddZeta.GraphSieve
end

#lint+ docBlameThm
