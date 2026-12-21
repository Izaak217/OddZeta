module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientWeighted
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientTailoredUpper · v3.0.0

A multiplier for a prescribed progression. The count is d+s+1,
including the cost of filtering out every interior multiplicity.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window

open Polynomial Finset Filter Topology EulerWindow



variable {ι : Type*} {S : Finset ι} {r d : ι → ℕ} {x : ι → ℚ}
variable {s h : ℕ}

/-- The smallest subfield containing exactly the requested initial segment.
Membership expresses recovery by rational functions over ℚ. -/
def generated (Y : ℕ → ℂ) (n : ℕ) : Subfield ℂ :=
  Subfield.closure (Set.range (fun j : Fin n => Y j.val))

/-- Every available output belongs to its generated field. -/
theorem sample_mem (Y : ℕ → ℂ) {n j : ℕ} (hj : j < n) : Y j ∈ generated Y n :=
  Subfield.subset_closure ⟨⟨j, hj⟩, rfl⟩

/-- A rational multiplier of the stated degree exists for each admissible
prescribed pair. The same K is kept, without any condition on K(1). -/
theorem tailored_upper (hr : ∀ i ∈ S, 0 < r i) (hx : ∀ i ∈ S, x i ≠ 0)
    (hd : 0 < ∑ i ∈ S, r i * d i) (hh : Odd h) (hsep : Separated S r x h)
    (hs1 : Separated S r x 1) (hcop : ∀ i ∈ S, h.Coprime (r i))
    (hk : ∀ i ∈ S, d i ≤ s) (hdisk : ∀ i ∈ S, ‖(x i : ℂ)‖ < 1) (hs : 1 < s)
    (K : ℚ[X]) (b : ℕ) :
    let D := circle ℚ s * grid S r d x
    ∃ (B : ℚ[X]) (Y : ℕ → ℂ), B.natDegree < D.natDegree ∧ Actual D K B s b h Y ∧
      Targets (generated Y (s + (∑ i ∈ S, r i * d i) + 1)) S r d x s := by
  intro D
  let H := grid S r d x
  let W := gridWeights S r d x h
  let μ := weight s W K
  have hs' : 0 < s := by omega
  have ho := grid_order hr d x h
  have hc (i : ι) (hi : i ∈ S) := disk_circle (hdisk i hi) hh.pos (r i)
  obtain ⟨U, κ, L, hk', _, hdeg, _, hl, he⟩ :=
    tailored_realization hs' hh hr hx hd hc b K μ
  obtain ⟨Y, ha⟩ := actual_exists hr hx hs1 hk hdisk hs K U b h
  refine ⟨H*U + circle ℚ s, Y, hdeg, ha, ?_⟩
  let E := generated Y (s + (∑ i ∈ S, r i * d i) + 1)
  have hy (j : ℕ) (hj : j < s + W.natDegree + 1) : Y j ∈ E := by
    rw [show W.natDegree = _ from ho] at hj
    exact sample_mem Y hj
  have hv (j : ℕ) (hj : j ≤ s) : Visible E fun M =>
      measured hs' h κ μ j (slots s M) :=
    ha.linear_visible hs hy hj ((design hs' κ μ).comp (move s (j*h))) (he j)
  have hκ : κ ≠ 0 := by rcases hk' with rfl|rfl <;> norm_num
  obtain ⟨hp, hcircle⟩ := resolve hs' hκ L hl hv
  exact interior_targets hr hx hd hh.pos hsep hs1 hcop hk hdisk hs ha
    (fun j hj => sample_mem Y (by omega)) hp hcircle


end OddZeta.V3.Quotient.Window

#lint+ docBlameThm
