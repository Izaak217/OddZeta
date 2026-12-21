module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchAlgebraic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Full rational-shift grids, all profiles and all interior roots · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open Finset ZMod Submodule

variable {N Q : ℕ} [NeZero N] [NeZero Q] {z : ℂ} {K : IntermediateField ℚ ℂ}

/-- The Q canonical positive shifts, terminating at one. -/
def shift {Q : ℕ} (u : ZMod Q) : ℝ := ((u.val : ℝ) + 1) / Q

/-- Positivity is needed when grouping a shifted series. -/
theorem shift_pos (u : ZMod Q) : 0 < shift u := by
  have hQ := Nat.pos_of_ne_zero (NeZero.ne Q)
  unfold shift
  positivity

/-- The last positive residue corresponds to the endpoint shift one. -/
theorem shift_le_one (u : ZMod Q) : shift u ≤ 1 := by
  have hQ := Nat.pos_of_ne_zero (NeZero.ne Q)
  rw [shift, div_le_one (by positivity)]
  exact_mod_cast u.val_lt

/-- The complete set of phase values for Q shifts, period N and damping z to the power Q. -/
def phaseGrid (Q N : ℕ) [NeZero N] (z : ℂ) (k : ℕ) (b : ZMod Q × ZMod N) : ℂ :=
  modes N (z ^ Q) k (shift b.1) b.2

/-- The N residue coordinates for each of the Q shifts, before flattening. -/
def splitGrid (Q N : ℕ) (z : ℂ) (k : ℕ) (b : ZMod Q × ZMod N) : ℂ :=
  grid N (z ^ Q) k (shift b.1) b.2

/-- A residue j at the shift (u+1)/Q has positive index u+1+Qj on the long grid. -/
theorem splitGrid_apply (u : ZMod Q) (j : ZMod N) (z : ℂ) (k : ℕ) :
    splitGrid Q N z k (u, j) =
      grid (Q * N) z k 1 ((u.val + Q * j.val : ℕ) : ZMod (Q * N)) := by
  have hQ := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hN := Nat.pos_of_ne_zero (NeZero.ne N)
  have hlt : u.val + Q * j.val < Q * N := calc
    _ < Q + Q * j.val := Nat.add_lt_add_right u.val_lt _
    _ = Q * (j.val + 1) := by ring
    _ ≤ Q * N := Nat.mul_le_mul_left _ j.val_lt
  simp only [splitGrid, shift, grid, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, pow_mul]
  simp only [Nat.cast_add, Nat.cast_mul]
  congr 1
  field_simp
  ring

/-- Division by Q gives the inverse indexing. This includes both singleton dimensions. -/
theorem splitGrid_range (Q N : ℕ) [NeZero Q] [NeZero N] (z : ℂ) (k : ℕ) :
    Set.range (splitGrid Q N z k) = Set.range (grid (Q * N) z k 1) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨u, j⟩, rfl⟩
    exact ⟨_, (splitGrid_apply u j z k).symm⟩
  · rintro _ ⟨t, rfl⟩
    have hQ := Nat.pos_of_ne_zero (NeZero.ne Q)
    have ht : t.val / Q < N := (Nat.div_lt_iff_lt_mul hQ).mpr (by
      rw [Nat.mul_comm N Q]
      exact t.val_lt)
    refine ⟨((t.val : ZMod Q), ((t.val / Q : ℕ) : ZMod N)), ?_⟩
    rw [splitGrid_apply, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ht,
      Nat.mod_add_div, ZMod.natCast_zmod_val]

/-- Shift windows (2) and (3) span the same vector space over the algebraic numbers
and over any comparison field containing them and the damping factor. -/
theorem span_phaseGrid_eq_grid (Q N : ℕ) [NeZero Q] [NeZero N]
    (hK : algebraicClosure ℚ ℂ ≤ K) (hzK : z ^ Q ∈ K)
    (hz : ‖z‖ < 1) (hz0 : z ≠ 0) (k : ℕ) :
    span K (Set.range (phaseGrid Q N z k)) = span K (Set.range (grid (Q * N) z k 1)) := by
  rw [← splitGrid_range Q N z k]
  have hnorm : ‖z ^ Q‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz (NeZero.ne Q)
  exact span_blocks (v := fun u : ZMod Q => modes N (z ^ Q) k (shift u))
    (w := fun u : ZMod Q => grid N (z ^ Q) k (shift u))
    fun u => span_modes_eq_grid N hK hzK hnorm (pow_ne_zero _ hz0) k (shift_pos u)

/-- The complete phase grid and the positive-index polylogarithms at all QN roots
have the same span, for any algebraic damping root or one in the base field. -/
theorem span_phaseGrid_eq_li (Q N : ℕ) [NeZero Q] [NeZero N]
    (hK : algebraicClosure ℚ ℂ ≤ K) (hzK : z ∈ K)
    (hz : ‖z‖ < 1) (hz0 : z ≠ 0) (k : ℕ) :
    span K (Set.range (phaseGrid Q N z k)) =
      span K (Set.range (fun i : ZMod (Q * N) => li (z * stdAddChar i) k)) :=
  (span_phaseGrid_eq_grid Q N hK (pow_mem hzK Q) hz hz0 k).trans
    (span_li_eq_grid (Q * N) hK hzK hz hz0 k).symm

/-- The full matrices preserve polynomial independence jointly with an arbitrary
finite list of benchmark values. No independence between blocks is presumed. -/
theorem algebraicIndependent_phaseGrid_joint_iff {B : Type*} [Fintype B] (b : B → ℂ)
    (Q N : ℕ) [NeZero Q] [NeZero N] (hK : algebraicClosure ℚ ℂ ≤ K) (hzK : z ∈ K)
    (hz : ‖z‖ < 1) (hz0 : z ≠ 0) (k : ℕ) :
    AlgebraicIndependent K (Sum.elim b (phaseGrid Q N z k)) ↔
      AlgebraicIndependent K
        (Sum.elim b (fun i : ZMod (Q * N) => li (z * stdAddChar i) k)) := by
  apply algebraicIndependent_joint_of_span_eq b (span_phaseGrid_eq_li Q N hK hzK hz hz0 k)
  rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card]

/-- For the actual damping 1/p, every phase at every rational grid shift can be
replaced by the complete p to the power -N shift grid without changing dependence. -/
theorem algebraicIndependent_primeGrid_iff (Q N : ℕ) [NeZero Q] [NeZero N]
    (hK : algebraicClosure ℚ ℂ ≤ K) {p : ℕ} (hp : 1 < p) (k : ℕ) :
    AlgebraicIndependent K
      (fun b : ZMod Q × ZMod N => phi ((p : ℂ)⁻¹ * stdAddChar b.2) k (shift b.1)) ↔
    AlgebraicIndependent K
      (fun t : ZMod (Q * N) => phi ((p : ℂ)⁻¹ ^ N) k (shift t)) := by
  have hs := span_phaseGrid_eq_grid Q N hK (pow_mem (hK (radial_mem p Q)) Q)
    (radial_norm_lt_one hp Q) (radial_ne_zero hp Q) k
  have he := algebraicIndependent_iff_of_span_eq hs
    (by rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card])
  unfold phaseGrid modes grid at he
  simpa only [shift, pow_mul, radial_pow] using he

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
