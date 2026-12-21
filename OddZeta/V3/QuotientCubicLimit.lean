module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientCubicSystem
public import OddZeta.V3.QuotientOrigin
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientCubicLimit · v3.0.0

At a bounded ratio N/h, scaling layer j by h^(-j) gives a
continuous five-column determinant. We use the extreme bases from
both ends of the damping product.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Obstruction.Cubic

open Polynomial Finset

open Filter

open Topology Minor

/-- Scaling factor at each of the three derivative levels. -/
def layer (ε : ℂ) : Five := ![1,1,ε,ε,ε^2]

/-- The sampling variable in a monomial column scales homogeneously. -/
theorem scale_pulse (D : Data) (p : ℕ) (z ε : ℂ) (i : Fin 5) :
    pulse D p (ε*z) i = layer ε i * pulse D p z i := by
  by_cases hp : p%2 = 0 <;> fin_cases i <;> simp [pulse,layer,hp] <;> ring

/-- Vanishing survives division of the rows by successive powers of h. -/
theorem scale_system (D : Data) (k : ℕ) {N h : ℂ} (hh : h ≠ 0)
    (he : (system D k N h 1).det = 0) :
    (system D k (N/h) 1 h⁻¹).det = 0 := by
  have hs : system D k (N/h) 1 h⁻¹ = Matrix.of
      (fun i j => layer h⁻¹ i * system D k N h 1 i j) := by
    ext i j
    simp only [Matrix.of_apply,system]
    split
    · rw [show N/h + 1*↑(k+j.val) = h⁻¹ * (N+h*↑(k+j.val)) by
        rw [mul_add,inv_mul_cancel_left₀ hh,div_eq_mul_inv,one_mul,mul_comm h⁻¹ N], scale_pulse]
    fin_cases i <;> simp [layer]
  rw [hs,Matrix.det_mul_column,he,mul_zero]

/-- Continuous dependence on the ratio and inverse step. -/
theorem continuous_system (D : Data) (k : ℕ) :
    Continuous (fun p : ℂ × ℂ => (system D k p.1 1 p.2).det) := by
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  by_cases hj : j.val < 4
  · by_cases he : (k+j.val)%2 = 0 <;> fin_cases i <;>
      simp only [system,Matrix.of_apply,hj,ite_true,pulse,he,ite_false] <;> simp <;> fun_prop
  fin_cases i <;> simp [system,hj] <;> fun_prop

variable {N h : ℕ → ℕ} {y : ℂ}

/-- A continuous function on the ratio and inverse step preserves
eventual zeros in the limit. -/
theorem limit_of_zeros (G : ℂ × ℂ → ℂ) (hg : Continuous G)
    (hh : Tendsto h atTop atTop)
    (hy : Tendsto (fun n => (N n:ℂ)/h n) atTop (𝓝 y))
    (hz : ∀ᶠ n in atTop, G ((N n:ℂ)/h n,(h n:ℂ)⁻¹) = 0) : G (y,0) = 0 := by
  have ht := (hg.tendsto (y,0)).comp (hy.prodMk_nhds (inv_limit hh))
  exact tendsto_nhds_unique (ht.congr' hz) tendsto_const_nhds

/-- The limiting determinant for any fixed extreme exponent vanishes. -/
theorem system_limit (D : Data) (k : ℕ) (hp : ∀ n, 0 < h n) (hh : Tendsto h atTop atTop)
    (hy : Tendsto (fun n => (N n:ℂ)/h n) atTop (𝓝 y))
    (he : ∀ᶠ n in atTop, (system D k (N n) (h n) 1).det = 0) :
    (system D k y 1 0).det = 0 := by
  refine limit_of_zeros (fun p => (system D k p.1 1 p.2).det)
    (continuous_system D k) hh hy ?_
  filter_upwards [he] with n hn
  exact scale_system D k (N := (N n : ℂ)) (h := (h n : ℂ))
    (Nat.cast_ne_zero.mpr (hp n).ne') hn

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → ℚ}
  {D : Source ℂ} {b : ℂ} {χ : Bool → ℂ}

/-- Rational separation at the largest and smallest subset products
forces both limiting determinants to vanish. -/
theorem extreme_limits (r : ι → ℕ) (hx : ∀ i, 0 < x i) (hx' : ∀ i, x i < 1)
    (hc : ∀ t, χ t ≠ 0) (hb : b ≠ 0)
    (hp : ∀ n, 0 < h n) (hh : Tendsto h atTop atTop)
    (hN : Slow h (fun n => (N n:ℚ)))
    (hy : Tendsto (fun n => (N n:ℂ)/h n) atTop (𝓝 y))
    (hχ : ∀ n t, point D.a t ^ N n = χ t)
    (hstep : ∀ n t, point D.a t ^ h n = point b t)
    (he : ∀ n, Selects D 3 (N n) (h n) (product r (fun i => (x i : ℂ)^h n))) :
    let d := coordinates D χ (hc false)
    (system d 0 y 1 0).det = 0 ∧ (system d (∑ i, r i) y 1 0).det = 0 := by
  intro d
  let A := fun S : Finset ι => fun n =>
    tap d χ b ((-1)^S.card) (∑ i ∈ S, r i) (N n) (h n)
  have hsing := extreme hh (positive hx) A
    (fun S => tap_moving hN d χ b _ _) (fun n => singular (hc false) (hχ n) (hstep n) x r (he n))
  have hmax (S : Finset ι) (he : S ≠ ∅) : damping x S < damping x ∅ :=
    decrease hx hx' (empty_subset _) (Ne.symm he)
  have hmin (S : Finset ι) (he : S ≠ univ) : damping x univ < damping x S :=
    decrease hx hx' (subset_univ _) he
  have hm := hsing ∅ (fun i hi => Classical.byContradiction fun hn => (hmax i hn).ne hi)
    (Or.inl fun i => le_of_not_gt fun hlt =>
      (hmax i (by rintro rfl; exact lt_irrefl _ hlt)).asymm hlt)
  have hn := hsing univ (fun i hi => Classical.byContradiction fun hn => (hmin i hn).ne hi.symm)
    (Or.inr fun i => le_of_not_gt fun hlt =>
      (hmin i (by rintro rfl; exact lt_irrefl _ hlt)).asymm hlt)
  constructor
  · apply system_limit d 0 hp hh hy
    filter_upwards [hm] with n he'
    simpa only [sum_empty] using
      tap_det (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hc hb he'
  · apply system_limit d _ hp hh hy
    exact hn.mono (fun _ ht => tap_det (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hc hb ht)


end OddZeta.V3.Quotient.Obstruction.Cubic

#lint+ docBlameThm
