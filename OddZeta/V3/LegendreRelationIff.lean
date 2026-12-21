module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreLinearRelation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreRelationIff · v3.0.0

Exact characterization of torsion sums by the two integral readings.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Forms.Abel

open Real Set MeasureTheory Filter Topology

variable {m s t a b x y u v : ℝ}


/-- A complete winding always returns to the marked point. -/
theorem period_disp (hm : m ∈ Ioo (0:ℝ) 1) (n : ℤ) :
    parameterHom hm (n*(2*K m)) = 0 := by
  change disp hm (n*(2*K m)) = 0
  rw [← U_period hm,disp,sub_eq_zero,position,affine,origin,
    WeierstrassCurve.Affine.Point.some.injEq]
  simp [absc,ord,amp_U hm,X,Y,Real.sin_int_mul_pi]

/-- Every rational multiple of the real half-period represents torsion. -/
theorem rational_torsion (hm : m ∈ Ioo (0:ℝ) 1) (r : ℚ) :
    IsOfFinAddOrder (parameterHom hm ((r:ℝ)*K m)) := by
  have hn : (r.den:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2*r.den,mul_pos (by decide) (Nat.pos_of_ne_zero r.den_nz),?_⟩
  rw [← map_nsmul,nsmul_eq_mul]
  have he : ((2*r.den:ℕ):ℝ) * ((r:ℝ)*K m) = (r.num:ℝ)*(2*K m) := by
    rw [Rat.cast_def]
    push_cast
    field_simp
  rw [he,period_disp]

/-- Equivalence between integral point relations modulo torsion and
rational period relations, with simultaneous control of the second
primitive. This also rules out spurious first-kind relations. -/
theorem relation_iff {J : Type*} (hm : m ∈ Ioo (0:ℝ) 1) (ha : m ∈ Alg)
    {v : J → ℝ} (hv : ∀ j, v j ∈ Ioo (0:ℝ) 1) (hb : ∀ j, v j ∈ Alg)
    (s : Finset J) (c : J → ℤ) :
    IsOfFinAddOrder (∑ j ∈ s, c j • marked hm (v j)) ↔
      ∃ r : ℚ, (∑ j ∈ s, c j • F m (v j)) = (r:ℝ)*K m ∧
        (∑ j ∈ s, c j • G m (v j)) - (r:ℝ)*E m ∈ Alg := by
  refine ⟨linear_relation hm ha hv hb s c,?_⟩
  rintro ⟨r,h,_⟩
  have ht := rational_torsion hm r
  rw [← h,map_sum] at ht
  simp_rw [map_zsmul] at ht
  exact ht


end OddZeta.V3.Legendre.Forms.Abel

#lint+ docBlameThm
