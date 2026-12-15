module

import Batteries.Tactic.Lint
public import OddZeta.PhaseColumns
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseMinors · v0.3.1

Height and small-value estimates for a single integral quadratic.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Search.Phase

open Finset Matrix
open scoped Topology


variable {Z X k b c d : ℝ} {n m : Fin 5 → ℤ}

/-- The signed maximal minors, as an integral linear functional on the first row. -/
def minor (n m : Fin 5 → ℤ) (j : Fin 6) : ℤ :=
  (sixRows n m (Pi.single j 1)).det

/-- A real first row, with five fixed integral evaluation rows. -/
def bordered (n m : Fin 5 → ℤ) (v : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  ((sixRows n m 0).map (Int.cast : ℤ → ℝ)).updateRow 0 v

/-- Casting commutes with the integral determinant. -/
theorem cast_minor (n m : Fin 5 → ℤ) (j : Fin 6) :
    (minor n m j:ℝ) = (bordered n m (Pi.single j 1)).det := by
  rw [minor, Int.cast_det]
  congr 1
  ext i t
  cases i using Fin.cases with
  | zero => simp [bordered,Pi.single_apply]
  | succ i => simp [bordered]

/-- The integral monomial rows of the bordered matrix. -/
theorem bordered_succ (n m : Fin 5 → ℤ) (v : Fin 6 → ℝ) (i : Fin 5) :
    bordered n m v i.succ = feature (n i) (m i) := by
  funext j
  fin_cases j <;> simp [bordered, feature, evalRow]

/-- Only the free row changes in the estimate. All five remaining rows use
the same column bounds. -/
theorem border_bound (s : Sizes Z X k c d)
    (p : ∀ i, Close Z X k b c d (n i) (m i)) (v : Fin 6 → ℝ) (S : ℝ)
    (ht : ∀ j, |(v ᵥ* shear k b c (d/c)) j| ≤ S * widths Z X j) :
    |(bordered n m v).det| ≤ 720 * (S * (Z^13/X^2)) := by
  let u : Fin 6 → ℝ := Fin.cases S (fun _ => 1)
  have hb (i j : Fin 6) :
      |(bordered n m v * shear k b c (d/c)) i j| ≤ u i * widths Z X j := by
    change |((bordered n m v i) ᵥ* shear k b c (d/c)) j| ≤ _
    cases i using Fin.cases with
    | zero =>
      rw [show bordered n m v 0 = v from Matrix.updateRow_self]
      exact ht j
    | succ i =>
      rw [bordered_succ, show u i.succ = 1 by simp [u],one_mul]
      exact ordinary s (p i) j
  have h := det_bound _ _ _ hb
  have hc : (Fintype.card (Equiv.Perm (Fin 6)):ℝ) = 720 := by
    rw [Fintype.card_perm,Fintype.card_fin]
    norm_num [Nat.factorial]
  rw [det_mul,shear_det,mul_one,hc,widths_prod _ _ (zero_lt_one.trans_le s.start),
    Fin.prod_univ_succ] at h
  simpa [u] using h

/-- A unit row in one of the three highest-degree slots. -/
theorem top_row (k b c q : ℝ) (j : Fin 6) :
    (Pi.single j (1:ℝ)) ᵥ* shear k b c q = shear k b c q j := by
  funext t
  simp [vecMul,dotProduct,Pi.single_apply]

/-- The leading form is evaluated at (1,k) by a row killing the last two
columns of the shear. -/
def direction (k : ℝ) : Fin 6 → ℝ :=
  Pi.single 3 1 + k • Pi.single 4 (1:ℝ) + k^2 • Pi.single 5 (1:ℝ)

/-- The leading form as a scalar polynomial in k. -/
theorem eval_direction (n m : Fin 5 → ℤ) (k : ℝ) :
    (bordered n m (direction k)).det =
      (minor n m 3:ℝ) + k * minor n m 4 + k^2 * minor n m 5 := by
  simp only [cast_minor,bordered,direction,det_updateRow_add,det_updateRow_smul]

end OddZeta.Search.Phase
end

#lint+ docBlameThm
