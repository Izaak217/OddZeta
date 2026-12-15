module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowPhase
/-! # OddZeta.SingleRowChord · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

/-- The undivided chord discrepancy on an ordered triple of nodes. -/
noncomputable def chord (x y z u v w : ℝ) : ℝ :=
  (z-y)*u+(y-x)*w-(z-x)*v

/-- Exact chord identity through the inverse-square term. -/
theorem chord_model {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (a b c d : ℝ) :
    chord x y z (model a b c d x) (model a b c d y) (model a b c d z) =
      (y-x)*(z-y)*(z-x)/(x*y*z) * (c+d*(1/x+1/y+1/z)) := by
  unfold chord model
  field_simp
  ring

/-- Stability of the chord under three componentwise rounding errors. -/
theorem chord_error {x y z u v w a b c t : ℝ} (hxy : x < y) (hyz : y < z)
    (hu : |u-a| ≤ t) (hv : |v-b| ≤ t) (hw : |w-c| ≤ t) :
    |chord x y z u v w - chord x y z a b c| ≤ 2*(z-x)*t := by
  have h1 := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hyz.le)
  have h2 := mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hxy.le)
  have h3 := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr (hxy.trans hyz).le)
  rw [show chord x y z u v w - chord x y z a b c =
    ((z-y)*(u-a)+(y-x)*(w-c))-(z-x)*(v-b) by unfold chord; ring]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (sub_pos.mpr hyz),
    abs_of_pos (sub_pos.mpr hxy),abs_of_pos (sub_pos.mpr (hxy.trans hyz))]
  linarith only [h1,h2,h3]

/-- At a sufficiently large scale the inverse-square term can absorb
at most half the absolute inverse-linear coefficient. -/
theorem chord_factor {X x y z c d : ℝ} (hX : 0 < X) (hx : X ≤ x) (hy : X ≤ y)
    (hz : X ≤ z) (h : 6*|d| ≤ |c| * X) :
    |c| / 2 ≤ |c+d*(1/x+1/y+1/z)| ∧ |c+d*(1/x+1/y+1/z)| ≤ 2*|c| := by
  have hx' := hX.trans_le hx
  have hy' := hX.trans_le hy
  have hz' := hX.trans_le hz
  have h1 : 1/x+1/y+1/z ≤ 3/X := by
    rw [show 3/X=1/X+1/X+1/X by ring]
    linarith only [one_div_le_one_div_of_le hX hx,one_div_le_one_div_of_le hX hy,
      one_div_le_one_div_of_le hX hz]
  have ht : |d*(1/x+1/y+1/z)| ≤ |c| / 2 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/x+1/y+1/z)]
    refine (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ hX]
    linarith only [h]
  constructor
  · have h2 := abs_sub (c+d*(1/x+1/y+1/z)) (d*(1/x+1/y+1/z))
    rw [add_sub_cancel_right] at h2
    linarith only [ht,h2]
  · exact (abs_add_le _ _).trans (by linarith [abs_nonneg c])

/-- The nonzero chord is larger than all rounding errors, while its sum
with those errors remains below one. The lower gap D is fixed, so an
O(X⁻³) remainder suffices without computing a cubic reciprocal term. -/
theorem chord_bounds {X x y z D L E a b c d : ℝ} (hX : 1 ≤ X)
    (hx : X ≤ x) (hxy : x < y) (hyz : y < z) (hz : z ≤ 2*X)
    (hD : 0 < D) (hD' : 32*E < |c| * D^2) (he : 0 < E)
    (hl : 2*|c| + 2*E < L) (h : 6*|d| ≤ |c| * X)
    (h1 : D ≤ y-x) (h2 : D ≤ z-y) (h3 : L*(z-x) < X) :
    let V := |chord x y z (model a b c d x) (model a b c d y) (model a b c d z)|
    2*(z-x)*(E/X^3) < V ∧ V + 2*(z-x)*(E/X^3) < 1 := by
  have hp := zero_lt_one.trans_le hX
  have hxp := hp.trans_le hx
  have hyp := hxp.trans hxy
  have hzp := hyp.trans hyz
  have hxy' := sub_pos.mpr hxy
  have hyz' := sub_pos.mpr hyz
  have hxz := sub_pos.mpr (hxy.trans hyz)
  obtain ⟨hlo,hhi⟩ := chord_factor hp hx (hx.trans hxy.le) (hx.trans (hxy.trans hyz).le) h
  dsimp only
  rw [chord_model hxp hyp hzp,abs_mul,abs_of_pos
    (by positivity : 0 < (y-x)*(z-y)*(z-x)/(x*y*z))]
  constructor
  · calc
      _ < D*D*(z-x)/((2*X)*(2*X)*(2*X)) * (|c| / 2) := by
        field_simp
        linarith only [hD']
      _ ≤ _ := by
        have hx2 : x ≤ 2*X := by linarith
        have hy2 : y ≤ 2*X := by linarith
        gcongr
  · have hu : (y-x)*(z-y)*(z-x)/(x*y*z)*|c+d*(1/x+1/y+1/z)| ≤
        X*X*(z-x)/(X*X*X)*(2*|c|) := by
      have ha : y-x ≤ X := by linarith
      have hb : z-y ≤ X := by linarith
      have hy : X ≤ y := by linarith
      have hz' : X ≤ z := by linarith
      gcongr
    have hv : E/X^3 ≤ E/X := by
      exact div_le_div_of_nonneg_left he.le hp (by simpa using pow_le_pow_right₀ hX (by decide : 1 ≤ 3))
    refine (add_le_add hu (mul_le_mul_of_nonneg_left hv (by positivity))).trans_lt ?_
    have ht := mul_lt_mul_of_pos_right hl hxz
    field_simp
    linarith only [ht,h3]

/-- A triple of integer approximants at well-separated nodes in a short
interval contradicts the strict chord bounds. -/
theorem no_integer_chord {X D L E a b c d : ℝ} {x y z : ℕ} {u v w : ℤ} (hX : 1 ≤ X)
    (hx : X ≤ x) (hxy : x < y) (hyz : y < z) (hz : (z:ℝ) ≤ 2*X)
    (hD : 0 < D) (hD' : 32*E < |c| * D^2) (he : 0 < E)
    (hl : 2*|c| + 2*E < L) (h : 6*|d| ≤ |c| * X)
    (h1 : D ≤ (y:ℝ)-x) (h2 : D ≤ (z:ℝ)-y) (h3 : L*((z:ℝ)-x) < X)
    (hu : |(u:ℝ)-model a b c d x| ≤ E/X^3) (hv : |(v:ℝ)-model a b c d y| ≤ E/X^3)
    (hw : |(w:ℝ)-model a b c d z| ≤ E/X^3) : False := by
  have hx' := Nat.cast_lt (α:=ℝ) |>.mpr hxy
  have hy' := Nat.cast_lt (α:=ℝ) |>.mpr hyz
  obtain ⟨hlo,hhi⟩ := chord_bounds (a:=a) (b:=b) hX hx hx' hy' hz hD hD' he hl h h1 h2 h3
  let m : ℤ := ((z:ℤ)-y)*u+((y:ℤ)-x)*w-((z:ℤ)-x)*v
  let r := chord x y z (model a b c d x) (model a b c d y) (model a b c d z)
  have hm : (m:ℝ) = chord x y z u v w := by unfold m chord; push_cast; rfl
  have herr : |(m:ℝ)-r| ≤ 2*((z:ℝ)-x)*(E/X^3) := by
    rw [hm]
    exact chord_error hx' hy' hu hv hw
  have hlt : |(m:ℝ)| < 1 := by
    have hh := abs_sub_le (m:ℝ) r 0
    rw [sub_zero,sub_zero] at hh
    exact hh.trans_lt (by change |r| + _ < 1 at hhi; linarith only [hhi,herr])
  have hz' : m = 0 := by
    have h' : |m| < 1 := by exact_mod_cast hlt
    have := abs_lt.mp h'
    omega
  rw [hz',Int.cast_zero,zero_sub,abs_neg] at herr
  exact hlo.not_ge herr

end OddZeta.SingleRow

#lint+ docBlameThm

