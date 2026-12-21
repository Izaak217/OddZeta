module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEulerInverse
public import OddZeta.V3.BetaEulerReduction
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEulerReconstruct · v3.0.0

Recovery of the individual products by linear combinations over
the prescribed coefficient field.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.LevelMotion

open Beta Beta.Euler Finset

variable {n : ℕ} {D : Type} [LinearOrder D]
variable {R W : Type*} [Field R] [CharZero R] [AddCommGroup W] [Module R W]

variable {ι : Type} {q : ι → ℕ} {J : ι → Type}
    {t : ∀ i, J i → ℝ} {B : IntermediateField ℚ ℂ}

variable {H : Ground B q t} {M : Submodule B ℂ}

/-- The displayed operations on actual entries all give zero. -/
theorem actual_zero {z : ℂ} (hz : Relation H (readAll q t) z) : z = 0 := by
  cases hz with
  | middle => exact sub_self _
  | oddSum => exact sub_self _
  | reversal i j l k =>
    exact sub_eq_zero.mpr (reciprocity k (H.interval i j) (H.interval i l))

/-- The inverse transform takes place inside the coefficient field. -/
theorem inverse_mem (hB : algebraicClosure ℚ ℂ ≤ B) (a k : Slot n) :
    inverseRow a k ∈ B :=
  B.sub_mem (B.pow_mem (hB (root_mem k)) (index (Beta.opposite a))) B.one_mem

/-- The scalar for a nonmiddle column and its inverse are in the base. -/
theorem scalar_mem (B : IntermediateField ℚ ℂ) (a : Slot n) :
    (n:ℂ) * ((index a:ℂ) - n/2) ∈ B :=
  B.mul_mem (B.natCast_mem n) (B.sub_mem (B.natCast_mem (index a))
    (B.div_mem (B.natCast_mem n) (by exact_mod_cast B.natCast_mem 2)))

/-- An arbitrary subspace containing all weighted sums contains each
nonmiddle coordinate. -/
theorem inverse_mem_of_rows (hB : algebraicClosure ℚ ℂ ≤ B) (v : Slot n → ℂ)
    (hv : ∀ k, (∑ a : Slot n, weight k a * v a) ∈ M)
    (a : Slot n) (ha : 2*index a ≠ n) : v a ∈ M := by
  have h : ∑ k : Slot n, inverseRow a k * (∑ b : Slot n, weight k b * v b) ∈ M :=
    M.sum_mem (fun k _ => M.smul_mem (⟨_,inverse_mem hB a k⟩ : B) (hv k))
  rw [inverse_weight] at h
  have he : ((n:ℂ)*((index a:ℂ)-n/2))⁻¹ * (((n:ℂ)*((index a:ℂ)-n/2)) * v a) ∈ M :=
    M.smul_mem (⟨_,B.inv_mem (scalar_mem B a)⟩ : B) h
  rwa [inv_mul_cancel_left₀ (column_ne_zero a ha)] at he

/-- Every quadratic product of complementary nonmiddle exponents is
in the linear span of the full array and constants, including diagonals. -/
theorem quadratic_mem (H : Ground B q t) (hC : ∀ c : B, algebraMap B ℂ c ∈ M)
    (hall : ∀ u, readAll q t u ∈ M) (i : ι) (j l : J i)
    (a : Slot (q i)) (ha : 2*index a ≠ q i) :
    firstAt (readAll q t) i j (Beta.opposite a) * firstAt (readAll q t) i l a ∈ M := by
  refine inverse_mem_of_rows H.roots
    (fun b => firstAt (readAll q t) i j (Beta.opposite b) * firstAt (readAll q t) i l b)
    ?_ a ha
  intro k
  have hr := M.sub_mem
    (M.sub_mem (hall (.inr ⟨i,j,l,k⟩)) (hall (.inr ⟨i,l,j,Beta.opposite k⟩)))
    (hC (H.constant i j l k))
  change poleAt (readAll q t) i j l k - poleAt (readAll q t) i l j (Beta.opposite k)
    - algebraMap B ℂ (H.constant i j l k) ∈ M at hr
  have he := sub_eq_zero.mp (actual_zero (H := H) (.reversal i j l k))
  rw [he,correctionAt,add_sub_cancel_left] at hr
  exact hr


end OddZeta.V3.LevelMotion

#lint+ docBlameThm
