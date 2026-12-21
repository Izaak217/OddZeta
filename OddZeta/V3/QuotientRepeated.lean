module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientSecond
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientRepeated · v3.0.0

A single proper numerator realizes the tailored count in weight
two for every origin divisible by four at step one when K(1) vanishes.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window

open Polynomial Finset Filter Topology EulerWindow

variable {ι : Type*} {S : Finset ι} {r d : ι → ℕ} {x : ι → ℚ}

/-- The weight-two target list is recovered at infinitely many origins
by a fixed multiplier, using d+3 coefficients each time. -/
theorem repeated_second (hr : ∀ i ∈ S, 0 < r i) (hx : ∀ i ∈ S, x i ≠ 0)
    (hd : 0 < ∑ i ∈ S, r i * d i) (hsep : Separated S r x 1)
    (hk : ∀ i ∈ S, d i ≤ 2) (hdisk : ∀ i ∈ S, ‖(x i : ℂ)‖ < 1)
    (K : ℚ[X]) (ha : K.eval 1 = 0) :
    let D := circle ℚ 2 * grid S r d x
    ∃ B : ℚ[X], B.natDegree < D.natDegree ∧ ∀ m : ℕ, ∃ Y : ℕ → ℂ,
      Actual D K B 2 (4*m) 1 Y ∧
      Targets (generated Y (2 + (∑ i ∈ S, r i * d i) + 1)) S r d x 2 := by
  intro D
  let L := project ℚ ((0,1) : Coord 2)
  let H := grid S r d x
  let W := gridWeights S r d x 1
  have hc (i : ι) (hi : i ∈ S) := disk_circle (hdisk i hi) (by decide : 0 < 1) (r i)
  obtain ⟨U,_,hdeg,he⟩ := prescribed_samples (by decide : 0 < 2) hr hx hd hc 0 K L
  refine ⟨H*U + circle ℚ 2,hdeg,fun m => ?_⟩
  obtain ⟨Y,ht⟩ := actual_exists hr hx hsep hk hdisk (by decide : 1 < 2) K U (4*m) 1
  refine ⟨Y,ht,?_⟩
  let E := generated Y (2 + (∑ i ∈ S, r i * d i) + 1)
  have hy (j : ℕ) (hj : j < 2 + W.natDegree + 1) : Y j ∈ E := by
    rw [show W.natDegree = _ from grid_order hr d x 1] at hj
    exact sample_mem Y hj
  have hv (j : ℕ) (hj : j ≤ 2) : Visible E fun M => move 2 (4*m+j) (slots 2 M) (0,1) := by
    have hm := ht.linear_visible (by decide) hy hj (L.comp (move 2 (4*m+j))) (by
      intro M hM
      simpa only [Nat.mul_one, Nat.zero_add, W, LinearMap.comp_apply, slots] using he (4*m+j) M (by simpa using hM))
    simpa only [weight, ha, mul_zero, zero_mul, zero_add, LinearMap.comp_apply,
      L, project, LinearMap.proj_apply] using hm
  obtain ⟨hp,hcircle⟩ := second_visible m hv
  exact interior_targets hr hx hd (by decide) hsep hsep (fun _ _ => Nat.coprime_one_left _)
    hk hdisk (by decide) ht (fun j hj => sample_mem Y (by omega)) hp hcircle


end OddZeta.V3.Quotient.Window

#lint+ docBlameThm
