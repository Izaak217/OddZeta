module

import Batteries.Tactic.Lint
public import OddZeta.GraphSieveFaces
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.GraphSieveBoundary · v0.3.1

Cover boundary rows by one thin strip for each oriented face.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Finset


variable {ι ξ : Type} [Fintype ι] {D : ℕ} {P : ι → ℕ} {α : ι → ℝ}
    {T : Finset (Option ι → ℤ)} {A : ξ → Option ι → ℤ} {L q : ℕ}
    {r lo hi : Option ι → ℝ} {m : Option ι → ℕ} {C : ℝ}

/-- Uniform upper counting estimate, needed only at side scales no
larger than the original radii. -/
def Packing (α : ι → ℝ) (D : ℕ) (P : ι → ℕ) (r : Option ι → ℝ) (L : ℕ) (C : ℝ) :
    Prop := ∀ w b : Option ι → ℝ, (∀ l, 0 < w l) → (∀ l, w l ≤ r l) →
      ∀ T : Finset (Option ι → ℤ), (∀ z ∈ T, dividesRow D P z) →
      (∀ z ∈ T, Within α w b z) →
      (T.card:ℝ) ≤ C * (boxVolume D P w + boxVolume D P r / L)

/-- Nonnegativity of the relevant box volume. -/
theorem boxVolume_nonneg (D : ℕ) (P : ι → ℕ) (hr : ∀ l, 0 < r l) :
    0 ≤ boxVolume D P r := mul_nonneg (div_nonneg (hr none).le (Nat.cast_nonneg _))
  (prod_nonneg fun i _ => div_nonneg (mul_nonneg (by norm_num) (hr (some i)).le)
    (Nat.cast_nonneg _))

/-- Scaling the axes separately multiplies the volume by the product
of their scale factors. -/
theorem boxVolume_mul (D : ℕ) (P : ι → ℕ) (w r : Option ι → ℝ) :
    boxVolume D P (fun l => w l*r l) = (∏ l, w l) * boxVolume D P r := by
  unfold boxVolume
  have he (i : ι) : 2*(w (some i)*r (some i))/P i =
      w (some i)*(2*r (some i)/P i) := by ring
  simp only [he,prod_mul_distrib,Fintype.prod_option]
  ring

variable [DecidableEq ι]

/-- Scaling just one coordinate cuts out a face strip. -/
def narrow (r : Option ι → ℝ) (l : Option ι) (t : ℝ) (j : Option ι) : ℝ :=
  (if j = l then t else 1)*r j

/-- The volume loss for a strip is linear in its relative thickness. -/
theorem boxVolume_narrow (D : ℕ) (P : ι → ℕ) (r : Option ι → ℝ)
    (l : Option ι) (t : ℝ) :
    boxVolume D P (narrow r l t) = t * boxVolume D P r := by
  unfold narrow
  rw [boxVolume_mul]
  simp

/-- Packaging a general window estimate and two possible face estimates
as an estimate on the number of boundary rows. -/
theorem strip_card (hC : 0 < C) (hL : 0 < L)
    (hq : 0 < q) (hql : q ≤ L) (hr : ∀ l, 0 < r l)
    (hp : Packing α D P r L C) (hd : ∀ z ∈ T, dividesRow D P z)
    (ht : ∀ z ∈ T, Within α r lo z)
    (hface : ∀ z ∈ T, ∃ l : Option ι, ∃ c : Bool,
      |linear α z l - (if c then hi l else lo l)| ≤ 8*(q/(L:ℝ)*r l)) :
    (T.card:ℝ) * L ≤ (Fintype.card (Option ι × Bool):ℝ) * (2*C) * boxVolume D P r * q := by
  classical
  let t := q/(L:ℝ)
  have ht' : 0 < t := by unfold t; positivity
  have ht₁ : t ≤ 1 := (div_le_one (by positivity : (0:ℝ) < L)).mpr (by exact_mod_cast hql)
  let U := fun e : Option ι × Bool => T.filter fun z =>
    |linear α z e.1 - (if e.2 then hi e.1 else lo e.1)| ≤ 8*(t*r e.1)
  have hu (e : Option ι × Bool) : ((U e).card:ℝ) * L ≤ 2*C*boxVolume D P r*q := by
    let b := Function.update lo e.1 (if e.2 then hi e.1 else lo e.1)
    have h₁ l : 0 < narrow r e.1 t l := mul_pos (by split_ifs <;> positivity) (hr l)
    have h₂ l : narrow r e.1 t l ≤ r l := mul_le_of_le_one_left
      (hr l).le (by split_ifs <;> first | exact ht₁ | exact le_rfl)
    have h₃ : ∀ z ∈ U e, Within α (narrow r e.1 t) b z := by
      intro z hz l
      obtain ⟨hz',he⟩ := mem_filter.mp hz
      by_cases h : l = e.1
      · subst l
        simpa only [b,Function.update_self,narrow,ite_true] using he
      · simpa only [b,Function.update_of_ne h,narrow,ite_eq_right h,one_mul] using ht z hz' l
    have h := hp _ b h₁ h₂ (U e) (fun z hz => hd z (mem_filter.mp hz).1) h₃
    rw [boxVolume_narrow] at h
    refine (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg L)).trans ?_
    have he : C*(t*boxVolume D P r + boxVolume D P r / L)*L =
        C*boxVolume D P r*(q+1) := by unfold t; field_simp
    rw [he]
    have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
    linarith only [mul_le_mul_of_nonneg_left hq' (mul_nonneg hC.le (boxVolume_nonneg D P hr))]
  have hsub : T ⊆ univ.biUnion U := by
    intro z hz
    obtain ⟨l,c,he⟩ := hface z hz
    exact mem_biUnion.mpr ⟨(l,c),mem_univ _,mem_filter.mpr ⟨hz,he⟩⟩
  have hc := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card hsub).trans card_biUnion_le)
  rw [Nat.cast_sum] at hc
  refine (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg L)).trans ?_
  rw [sum_mul]
  refine (sum_le_sum (fun e _ => hu e)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  ring

end OddZeta.GraphSieve
end

#lint+ docBlameThm
