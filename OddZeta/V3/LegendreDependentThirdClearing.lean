module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreDependentThirdDifferential
public import OddZeta.V3.LegendreSaturation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Dependent third-kind values · v3.0.2

Existence of positive denominator clearings in the actual arithmetic
group. A valid clearing need only kill the relation after doubling.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Third.Dependent

open Forms Forms.Abel Beta
open scoped Classical

open TensorProduct

variable {I : Type} {J : I → Type} {D : Samples J} [∀ i, Fintype (J i)] {s : D.Selection}

/-- Actual endpoint displacement on the given elliptic curve. -/
def point (D : Samples J) (i : I) (j : J i) : RealPoints (D.m i) :=
  Forms.Abel.marked (D.hm i) (D.t i j)

/-- The coefficient and torsion conditions for the principal divisor.
The factor two comes from the class of (R) minus (−R). -/
structure Clearing (s : D.Selection) (i : I) (k : J i) where
  /-- A positive clearing integer. -/
  N : ℕ
  /-- Positivity allows division in the differential comparison. -/
  positive : 0 < N
  /-- The integral coefficients of the basis divisors. -/
  coeff : Fiber s i → ℤ
  /-- These are exactly the rational marked-point coordinates times N. -/
  integral : ∀ b, (coeff b:ℚ) = N * coord s i k b
  /-- The residual divisor has trivial class in the elliptic group. -/
  relation : (2:ℕ) • (N • point D i k - ∑ b, coeff b • point D i b) = 0

/-- Saturation gives an actual integral relation even before doubling.
Uniqueness of the coordinates identifies the coefficients. -/
theorem clearing_exists (s : D.Selection) (i : I) (k : J i) :
    Nonempty (Clearing s i k) := by
  let v : Fiber s i → RealPoints (D.m i) := fun b => point D i b
  let M := Submodule.span ℤ (Set.range v)
  obtain ⟨n,hn,hm⟩ := saturation M.toAddSubgroup v
    (fun b => Submodule.subset_span ⟨b,rfl⟩) (P := point D i k) (s.spans i k)
  obtain ⟨d,hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp
    (show n • point D i k ∈ Submodule.span ℤ (Set.range v) from hm)
  refine ⟨⟨n,hn,d,?_,?_⟩⟩
  · let f : Fiber s i → ℚ := fun b => (d b:ℚ) - n * coord s i k b
    have hz : ∑ b : Fiber s i, f b • rationalPoint (D.hm i) (D.t i b) = 0 := by
      have he := congrArg (TensorProduct.mk ℤ ℚ (RealPoints (D.m i)) 1) hd
      rw [map_sum,map_nsmul] at he
      simp only [map_zsmul] at he
      simp only [f,sub_smul,Finset.sum_sub_distrib,mul_smul,← Finset.smul_sum,coord_eq,
        Int.cast_smul_eq_zsmul,Nat.cast_smul_eq_nsmul]
      exact sub_eq_zero.mpr he
    exact fun b => sub_eq_zero.mp (Fintype.linearIndependent_iff.mp (s.independent i) f hz b)
  change (2:ℕ) • (n • point D i k - ∑ b, d b • v b) = 0
  rw [hd,sub_self,smul_zero]

variable [∀ i, LinearOrder (J i)]

/-- At a basis endpoint one can use N = 1 and the identity coefficient. -/
def basisClearing (s : D.Selection) (i : I) (a : Fiber s i) : Clearing s i a where
  N := 1
  positive := one_pos
  coeff b := if a = b then 1 else 0
  integral b := by simp [coord_basis]
  relation := by simp [ite_smul]

end OddZeta.V3.Legendre.Third.Dependent
end

#lint+ docBlameThm
