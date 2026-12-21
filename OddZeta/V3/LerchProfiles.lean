module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchAlgebraic
public import OddZeta.V3.LerchBlocks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Profile ranks under independence of the input coordinates · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open Finset ZMod Submodule

variable {N : ℕ} [NeZero N] {z : ℂ} {a : ℝ}

variable {K : IntermediateField ℚ ℂ}

/-- Nonzero diagonal factors preserve the actual span of shifted values. -/
theorem span_residue_eq_grid (N : ℕ) [NeZero N] (hzK : z ∈ K) (hz0 : z ≠ 0)
    (k : ℕ) (a : ℝ) :
    span K (Set.range (residue N z k a)) = span K (Set.range (grid N z k a)) := by
  have hb (j : ZMod N) : z ^ j.val / (N : ℂ) ^ k ∈ K :=
    div_mem (pow_mem hzK _) (pow_mem (K.natCast_mem N) _)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    rw [residue]
    exact mul_mem_space (hb j) (subset_span ⟨j, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    have hc : z ^ j.val / (N : ℂ) ^ k ≠ 0 :=
      div_ne_zero (pow_ne_zero _ hz0) (pow_ne_zero _ (NeZero.ne _))
    have he : grid N z k a j = (z ^ j.val / (N : ℂ) ^ k)⁻¹ * residue N z k a j := by
      rw [residue, inv_mul_cancel_left₀ hc]
    rw [he]
    exact mul_mem_space (inv_mem (hb j)) (subset_span ⟨j, rfl⟩)

/-- View the series as a linear form over the comparison field. -/
theorem twist_eq_row (c : ZMod N → K) (hz : ‖z‖ < 1) (k : ℕ) (ha : 0 < a) :
    twist (fun j => (c j : ℂ)) z k a = ∑ j, c j • residue N z k a j :=
  twist_eq_sum_residue _ hz k ha

/-- Weighted residues and additive phases have the same independence status. -/
theorem algebraicIndependent_residue_iff (N : ℕ) [NeZero N]
    (hK : algebraicClosure ℚ ℂ ≤ K) (hzK : z ∈ K) (hz : ‖z‖ < 1) (hz0 : z ≠ 0)
    (k : ℕ) (ha : 0 < a) :
    AlgebraicIndependent K (residue N z k a) ↔ AlgebraicIndependent K (modes N z k a) :=
  algebraicIndependent_iff_of_span_eq ((span_residue_eq_grid N hzK hz0 k a).trans
    (span_modes_eq_grid N hK hzK hz hz0 k ha).symm) rfl

/-- At a given damping, weight and shift, the exact criterion for the chosen twists
is linear independence of profile rows when the input phases are independent. -/
theorem algebraicIndependent_profiles_iff {I : Type*} (C : I → ZMod N → K)
    (hK : algebraicClosure ℚ ℂ ≤ K) (hzK : z ∈ K) (hz : ‖z‖ < 1) (hz0 : z ≠ 0)
    {k : ℕ} (ha : 0 < a) (hx : AlgebraicIndependent K (modes N z k a)) :
    AlgebraicIndependent K (fun i => twist (fun j => (C i j : ℂ)) z k a) ↔
      LinearIndependent K C := by
  have hr := (algebraicIndependent_residue_iff N hK hzK hz hz0 k ha).mpr hx
  simp only [twist_eq_row _ hz k ha]
  exact algebraicIndependent_rows_iff hr

/-- The actual value span has dimension equal to the profile rank under the same input. -/
theorem finrank_profiles {I : Type*} (C : I → ZMod N → K)
    (hK : algebraicClosure ℚ ℂ ≤ K) (hzK : z ∈ K) (hz : ‖z‖ < 1) (hz0 : z ≠ 0)
    {k : ℕ} (ha : 0 < a) (hx : AlgebraicIndependent K (modes N z k a)) :
    Module.finrank K (span K (Set.range (fun i => twist (fun j => (C i j : ℂ)) z k a))) =
      Module.finrank K (span K (Set.range C)) := by
  have hr := (algebraicIndependent_residue_iff N hK hzK hz hz0 k ha).mpr hx
  have he : (fun i => twist (fun j => (C i j : ℂ)) z k a) =
      (fun i => ∑ j, C i j • residue N z k a j) :=
    funext fun i => twist_eq_row (C i) hz k ha
  rw [he]
  exact finrank_rows (M := C) hr

/-- Joining block spans with different periods in different blocks. -/
theorem span_sigma_le {B : Type*} {J : B → Type*} {v w : ∀ b, J b → ℂ}
    (h : ∀ b, span K (Set.range (v b)) ≤ span K (Set.range (w b))) :
    span K (Set.range (fun i : Σ b, J b => v i.1 i.2)) ≤
      span K (Set.range (fun i : Σ b, J b => w i.1 i.2)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨b, j⟩, rfl⟩
  have hsub : span K (Set.range (w b)) ≤
      span K (Set.range (fun i : Σ b, J b => w i.1 i.2)) := by
    apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨b, j⟩, rfl⟩
  exact hsub (h b (subset_span ⟨j, rfl⟩))

/-- Given joint independence of all additive phases, the exact criterion for joint
independence of periodic twists is the separate row rank test in every block. The
periods, damping values, orders and shifts can vary across a finite list of blocks. -/
theorem algebraicIndependent_profile_blocks_iff {B : Type*} [Fintype B] {I : B → Type*}
    [∀ b, Fintype (I b)] (P : B → ℕ) [∀ b, NeZero (P b)] (C : ∀ b, I b → ZMod (P b) → K)
    (z : B → ℂ) (k : B → ℕ) (a : B → ℝ) (hK : algebraicClosure ℚ ℂ ≤ K)
    (hzK : ∀ b, z b ∈ K) (hz : ∀ b, ‖z b‖ < 1) (hz0 : ∀ b, z b ≠ 0)
    (ha : ∀ b, 0 < a b)
    (hx : AlgebraicIndependent K
      (fun j : Σ b, ZMod (P b) => modes (P j.1) (z j.1) (k j.1) (a j.1) j.2)) :
    AlgebraicIndependent K (fun i : Σ b, I b =>
      twist (fun j => (C i.1 i.2 j : ℂ)) (z i.1) (k i.1) (a i.1)) ↔
      ∀ b, LinearIndependent K (C b) := by
  let r := fun b => residue (P b) (z b) (k b) (a b)
  let m := fun b => modes (P b) (z b) (k b) (a b)
  have he (b : B) : span K (Set.range (r b)) = span K (Set.range (m b)) :=
    (span_residue_eq_grid (P b) (hzK b) (hz0 b) (k b) (a b)).trans
      (span_modes_eq_grid (P b) hK (hzK b) (hz b) (hz0 b) (k b) (ha b)).symm
  have hspan := le_antisymm
    (span_sigma_le (K := K) (J := fun b => ZMod (P b)) (v := r) (w := m) (fun b => (he b).le))
    (span_sigma_le (K := K) (J := fun b => ZMod (P b)) (v := m) (w := r) (fun b => (he b).ge))
  have hr := (algebraicIndependent_iff_of_span_eq hspan rfl).mpr hx
  have hv : (fun i : Σ b, I b =>
      twist (fun j => (C i.1 i.2 j : ℂ)) (z i.1) (k i.1) (a i.1)) =
      (fun i : Σ b, I b => ∑ j, C i.1 i.2 j • r i.1 j) :=
    funext fun i => twist_eq_row (C i.1 i.2) (hz i.1) (k i.1) (ha i.1)
  rw [hv]
  exact algebraicIndependent_blocks_iff (J := fun b => ZMod (P b))
    (x := fun j : Σ b, ZMod (P b) => r j.1 j.2) C hr

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
