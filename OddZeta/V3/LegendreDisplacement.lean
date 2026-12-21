module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreModel
public import OddZeta.V3.LegendreChord
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreDisplacement · v3.0.0

The elliptic group law from the analytic addition formulas in the
ordinary chord case.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Forms.Abel

open Real Set MeasureTheory Filter Topology

variable {m s t a b x y u v : ℝ}


open WeierstrassCurve

/-- Exact affine coordinates of the sum of two distinct-abscissa
positions in the actual group law. -/
theorem chord_sum (hm : m ∈ Ioo (0:ℝ) 1) (h : absc hm u ≠ absc hm v) :
    let M := (realCurve m).toAffine
    let x := m*absc hm u
    let a := m*absc hm v
    let y := m*ord hm u
    let b := m*ord hm v
    let r := M.slope x a y b
    M.addX x a r = (absc hm (u+v))⁻¹ ∧
      M.addY x a y r = -ord hm (u+v) / absc hm (u+v)^2 := by
  have hd := (den_pos hm (absc_mem hm v) u).ne'
  have hn : absc hm (u+v) ≠ 0 := fun hz => h (absc_eq_of_add_zero hm hz)
  obtain ⟨hx,hy⟩ := chord_coords hm h (ord hm u) (ord hm v)
  obtain ⟨h₁,h₂⟩ := addition hm u v
  rw [h₁] at hn
  dsimp only
  rw [hy,hx,chord_X (ord_sq hm u) (ord_sq hm v) h hd,h₁,h₂]
  exact ⟨rfl,chord_Y (ord_sq hm u) (ord_sq hm v) h hd hn⟩

/-- Chord addition gives the parameter translate plus the marked
two-torsion point. -/
theorem position_add (hm : m ∈ Ioo (0:ℝ) 1) (h : absc hm u ≠ absc hm v) :
    position hm u + position hm v = position hm (u+v) + origin hm := by
  have hn : absc hm (u+v) ≠ absc hm 0 := by
    rw [(at_zero hm).1]
    exact fun hz => h (absc_eq_of_add_zero hm hz)
  rw [← position_zero hm]
  unfold position affine
  rw [Affine.Point.add_of_X_ne (mul_right_injective₀ hm.1.ne' |>.ne h),
    Affine.Point.add_of_X_ne (mul_right_injective₀ hm.1.ne' |>.ne hn),Affine.Point.some.injEq]
  obtain ⟨hx,hy⟩ := chord_sum hm h
  obtain ⟨hx',hy'⟩ := chord_sum hm hn
  rw [add_zero] at hx' hy'
  exact ⟨hx.trans hx'.symm,hy.trans hy'.symm⟩

/-- Additivity of the marked displacement at distinct abscissae. -/
theorem disp_chord (hm : m ∈ Ioo (0:ℝ) 1) (h : absc hm u ≠ absc hm v) :
    disp hm (u+v) = disp hm u + disp hm v := by
  unfold disp
  rw [sub_add_sub_comm,position_add hm h]
  abel


end OddZeta.V3.Legendre.Forms.Abel

#lint+ docBlameThm
