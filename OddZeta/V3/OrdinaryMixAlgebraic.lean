module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixSlopes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixAlgebraic · v3.0.0

Algebraic ordinary coefficients and a freely chosen prime grid.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

open Asym.Ray

variable {ι : Type} [Fintype ι] {l : ι → Coordinate}

/-- Adjoin a new freely specified coordinate to any existing family. -/
def extend (c : Coordinate) (l : ι → Coordinate) (i : Option ι) : Coordinate :=
  i.elim c l

/-- One new slope outside the rational affine span preserves precisely
the initial linear independence. -/
theorem InitialLI.extend (hl : InitialLI l) {c : Coordinate}
    (ho : ∀ (a : ℚ) (b : ι → ℚ),
      alpha c ≠ (a:ℝ) + ∑ i, (b i:ℝ) * alpha (l i)) :
    InitialLI (OrdinaryMix.extend c l) := by
  rw [initialLI_iff]
  intro a b he
  rw [Fintype.sum_option] at he
  simp only [OrdinaryMix.extend,Option.elim_none,Option.elim_some] at he
  have hz : b none = 0 := by
    by_contra hn
    apply ho (-a/b none) (fun i => -(b (some i))/b none)
    have hp : (b none:ℝ) ≠ 0 := by exact_mod_cast hn
    push_cast
    simp_rw [div_mul_eq_mul_div,neg_mul]
    rw [← Finset.sum_div,Finset.sum_neg_distrib,← add_div,eq_div_iff hp]
    linarith only [he]
  rw [hz,Rat.cast_zero,zero_mul,zero_add] at he
  obtain ⟨ha,hb⟩ := initialLI_iff.mp hl a (fun i => b (some i)) he
  refine ⟨ha,?_⟩
  rintro (_|i)
  · exact hz
  · exact hb i

/-- Every real algebraic number lies in the complex coefficient field. -/
theorem algebraic_mem {x : ℝ} (hx : IsAlgebraic ℚ x) : (x:ℂ) ∈ curvePeriodField := by
  have he : IsAlgebraic ℚ (algebraMap ℝ ℂ x) := hx.algebraMap
  exact curvePeriodField.algebraMap_mem ⟨_,mem_algebraicClosure_iff.mpr he⟩

omit [Fintype ι] in
/-- All real algebraic ordinary coefficients meet the membership test. -/
theorem algebraic_periods {x : ι → ℝ} (ha : ∀ i, IsAlgebraic ℚ (x i)) :
    Periods (fun i => .inr (x i)) := by
  rintro i _ he
  cases he
  exact algebraic_mem (ha i)

/-- Adding a polynomial grid to algebraic ordinary coefficients costs no
additional independence hypothesis. -/
theorem algebraic_grid {x : ι → ℝ} (ha : ∀ i, IsAlgebraic ℚ (x i))
    (hl : InitialLI (fun i => .inr (x i))) (p : Nat.Primes) (k : {k : ℕ // 0 < k}) :
    Periods (extend (.inl (p,k)) (fun i => .inr (x i))) ∧
      InitialLI (extend (.inl (p,k)) (fun i => .inr (x i))) := by
  constructor
  · rintro (_|i) y he
    · cases he
    · exact algebraic_periods ha i y he
  apply hl.extend
  intro a b he
  apply slope_transcendental (prev_pos p) k.property
  change slope (p.val-1) k.val = (a:ℝ) + ∑ i, (b i:ℝ)*x i at he
  rw [he]
  let A := algebraicClosure ℚ ℝ
  apply mem_algebraicClosure_iff.mp
  apply A.add_mem (SubfieldClass.ratCast_mem A a)
  exact A.sum_mem fun i _ => A.mul_mem (SubfieldClass.ratCast_mem A _) (mem_algebraicClosure_iff.mpr (ha i))

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
