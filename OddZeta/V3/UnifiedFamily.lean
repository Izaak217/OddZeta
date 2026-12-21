module

import Batteries.Tactic.Lint
public import OddZeta.V3.UnifiedLog
public import OddZeta.V3.LerchCriterion

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One ordered series for the full independence test · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Unified


open Finset Filter
open scoped Topology Classical

open Lerch

/-- All four specializations use the same ordered partial sums. -/
structure Series where
  /-- Periodic coefficient, with index starting at zero. -/
  c : ℕ → ℂ
  /-- Ratio of successive geometric factors. -/
  z : ℂ
  /-- Positive order. -/
  k : ℕ
  /-- Real shift, rational in each specialization. -/
  a : ℝ

/-- Partial sums in increasing order. -/
def Series.truncate (s : Series) (N : ℕ) : ℂ :=
  ∑ n ∈ range N, s.c n * (s.z^n / ((n : ℂ) + s.a)^s.k)

/-- The ordered limit. Existence is proved for every label below. -/
def Series.value (s : Series) : ℂ := limUnder atTop s.truncate

/-- Boundary indices include all primes and all eligible primitive characters. -/
abbrev Base := Option (Nat.Primes ⊕ Character.Index)

/-- Boundary profiles. The factor four is placed in the coefficient of π. -/
def edge : Base → Series
  | none => ⟨fun n => 4 * chiFour (n+1), 1, 1, 1⟩
  | some (.inl p) => ⟨fun n => logProfile p.val n, 1, 1, 1⟩
  | some (.inr i) => ⟨fun n => i.χ (n+1), 1, i.j, 1⟩

/-- A character at position zero uses its periodic continuation. -/
def inside (i : Lerch.Index) : Series :=
  ⟨fun n => i.χ n, (i.p : ℂ)⁻¹, i.k, i.a⟩

/-- Ordinary limit of each boundary row, including all weight-one cases. -/
theorem edge_limit (b : Base) :
    Tendsto (edge b).truncate atTop (𝓝 (Character.values b)) := by
  unfold Series.truncate
  rcases b with _ | p | i
  · have h := Character.chiFour_boundary
    unfold Character.HasBoundarySum at h
    have ht := h.const_mul (4 : ℂ)
    rw [mul_div_cancel₀ _ (by norm_num : (4 : ℂ) ≠ 0)] at ht
    simpa [edge, Character.values, Finset.mul_sum, div_eq_mul_inv, mul_assoc] using ht
  · simpa [Character.HasBoundarySum, edge, div_eq_mul_inv, mul_assoc, Character.values,
      Character.primeLog] using log_boundary p.prop.pos
  · simpa [Character.HasBoundarySum, edge, div_eq_mul_inv, mul_assoc, Character.values] using i.boundary

/-- Absolute convergence on every interior row gives the required ordered limit. -/
theorem inside_limit (i : Lerch.Index) :
    Tendsto (inside i).truncate atTop (𝓝 i.value) :=
  (summable_twist i.χ (norm_reciprocal_lt_one i.hp.one_lt) i.k
    (show 0 < (i.a : ℝ) by exact_mod_cast i.ha)).hasSum.tendsto_sum_nat

/-- One index type for the original infinite list and any desired new rows. -/
def series (J : Finset Lerch.Index) : (↥J ⊕ Base) → Series :=
  Sum.elim (fun i => inside i.val) edge

/-- Every value represented by the ordered convention actually converges. -/
theorem series_limit {J : Finset Lerch.Index} (i : ↥J ⊕ Base) :
    Tendsto (series J i).truncate atTop (𝓝 (Sum.elim (entries J) Character.values i)) := by
  cases i with
  | inl v => exact inside_limit v.val
  | inr b => exact edge_limit b

/-- Identifying functions keeps all labels, including possible dependencies. -/
theorem evaluations (J : Finset Lerch.Index) :
    (fun i => (series J i).value) = Sum.elim (entries J) Character.values :=
  funext fun i => (series_limit i).limUnder_eq

variable {J : Finset Lerch.Index}
  {X P Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {D : Places X P} {E : D.Exterior Y}
  {A : Selection (matrixOne J (D.diff ∘ D.v))}
  {B : Selection (matrixTwo J D.v E.pair)}

/-- The criterion applied to one family of convergent series. The probes and
comparisons are explicit arguments, including the two stages for products. -/
theorem independence (C : Character.Systems) (tc : ∀ p s, (C.rows p s).FixedLine)
    (Z : ExteriorCoordinates E) (T : Rotation.Action J D) (L : Rotation.Local J D)
    (H : Boundary.Inputs J D)
    (rows : Products.Stages ((T.arithmetic L H).toClassRanks Z A B)) :
    AlgebraicIndependent AlgNumbers (fun i => (series J i).value) ↔
      (∀ i ∈ J, ¬i.Cubic) ∧
      LinearIndependent AlgNumbers (matrixOne J (D.diff ∘ D.v)) ∧
      LinearIndependent AlgNumbers (matrixTwo J D.v E.pair) := by
  rw [evaluations]
  exact joint_criterion C tc Z T L H rows

end OddZeta.V3.Unified

#lint+ docBlameThm
