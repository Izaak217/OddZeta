module

import Batteries.Tactic.Lint
public import OddZeta.FreeStartsGrowth
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.FreeStartsForms · v0.3.1

The weighted fourteen-dimensional and fixed six-dimensional systems in Section 6.
-/

@[expose] public section

noncomputable section
namespace OddZeta.FreeStarts

open Filter Finset Curve Topology


/-- Coefficients of the affine and inverse-linear terms on one ray. -/
structure Jet where
  /-- Transcendental limiting slope. -/
  a : ℝ
  /-- Coefficients of the degree-two offset, in ascending order. -/
  b : Fin 3 → ℝ
  /-- Coefficients of the degree-four correction, in ascending order. -/
  c : Fin 5 → ℝ
  /-- The slope is a curve period. -/
  ha : (a:ℂ) ∈ curvePeriodField
  /-- The offset coefficients are curve periods. -/
  hb : ∀ i, (b i:ℂ) ∈ curvePeriodField
  /-- The correction coefficients are curve periods. -/
  hc : ∀ i, (c i:ℂ) ∈ curvePeriodField
  /-- The homogeneous part is tested at a transcendental number. -/
  ht : Transcendental ℚ a

namespace Jet

variable (J : Jet)

/-- Quadratic offset. -/
def offset (e : ℝ) : ℝ := J.b 0 + J.b 1*e + J.b 2*e^2

/-- Quartic inverse-linear coefficient. -/
def corr (e : ℝ) : ℝ := J.c 0 + J.c 1*e + J.c 2*e^2 + J.c 3*e^3 + J.c 4*e^4

/-- Affine deviation, with a rational rescaled correction. -/
def dev (n e : ℕ) (m : ℚ) : ℝ := (m:ℝ) - (J.a*n + J.offset e)

/-- The integer specializations of the offset lie in the field. -/
theorem offset_mem (e : ℕ) : (J.offset e:ℂ) ∈ curvePeriodField := by
  have he : (e:ℂ) ∈ curvePeriodField := by simp
  simp only [offset, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_pow]
  exact curvePeriodField.add_mem (curvePeriodField.add_mem (J.hb _)
    (curvePeriodField.mul_mem (J.hb _) he))
    (curvePeriodField.mul_mem (J.hb _) (pow_mem he _))

/-- The integer specializations of the correction lie in the field. -/
theorem corr_mem (e : ℕ) : (J.corr e:ℂ) ∈ curvePeriodField := by
  have he : (e:ℂ) ∈ curvePeriodField := by simp
  simp only [corr, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_pow]
  exact curvePeriodField.add_mem (curvePeriodField.add_mem (curvePeriodField.add_mem
    (curvePeriodField.add_mem (J.hc _) (curvePeriodField.mul_mem (J.hc _) he))
    (curvePeriodField.mul_mem (J.hc _) (pow_mem he _)))
    (curvePeriodField.mul_mem (J.hc _) (pow_mem he _)))
    (curvePeriodField.mul_mem (J.hc _) (pow_mem he _))

/-- The offset has subpolynomial growth whenever the delay does. -/
theorem offset_slow {u : Filter ℕ} (hu : u ≤ atTop) {e : ℕ → ℕ}
    (he : Slow u (fun n => (e n:ℝ))) : Slow u (fun n => J.offset (e n)) :=
  ((Slow.const hu _).add ((Slow.const hu _).mul he hu) hu).add
    ((Slow.const hu _).mul (he.pow hu 2) hu) hu

/-- The inverse-linear coefficient also grows subpolynomially. -/
theorem corr_slow {u : Filter ℕ} (hu : u ≤ atTop) {e : ℕ → ℕ}
    (he : Slow u (fun n => (e n:ℝ))) : Slow u (fun n => J.corr (e n)) :=
  ((((Slow.const hu _).add ((Slow.const hu _).mul he hu) hu).add
    ((Slow.const hu _).mul (he.pow hu 2) hu) hu).add
    ((Slow.const hu _).mul (he.pow hu 3) hu) hu).add
    ((Slow.const hu _).mul (he.pow hu 4) hu) hu

/-- The lower-left block gives the translation terms in the five moving forms. -/
def translation : Matrix (Fin 5) (Fin 9) ℂ :=
  let a : ℂ := J.a
  let b : Fin 3 → ℂ := fun i => J.b i
  let c : Fin 5 → ℂ := fun i => J.c i
  !![-b 0, -b 1, -b 2, 0, 0, -a, 0, 0, 0;
     0, -b 0, -b 1, -b 2, 0, 0, -a, 0, 0;
     0, 0, -b 0, -b 1, -b 2, 0, 0, -a, 0;
     -c 0, -c 1, -c 2, -c 3, -c 4, -b 0, -b 1, -b 2, -a;
     b 0^2, 2*b 0*b 1, b 1^2+2*b 0*b 2, 2*b 1*b 2, b 2^2,
     2*a*b 0, 2*a*b 1, 2*a*b 2, a^2]

/-- Only the final square changes within the block containing the correction. -/
def triangular : Matrix (Fin 5) (Fin 5) ℂ :=
  !![1, 0, 0, 0, 0;
     0, 1, 0, 0, 0;
     0, 0, 1, 0, 0;
     0, 0, 0, 1, 0;
     -2*(J.b 0:ℂ), -2*(J.b 1:ℂ), -2*(J.b 2:ℂ), -2*(J.a:ℂ), 1]

/-- The weighted system. The first nine coordinates contain no correction. -/
def forms : Matrix (Fin 9 ⊕ Fin 5) (Fin 9 ⊕ Fin 5) ℂ :=
  Matrix.fromBlocks 1 0 J.translation J.triangular

/-- The determinant is one since the diagonal blocks are unit triangular. -/
theorem independent : LinearIndependent ℂ J.forms.row := by
  apply Matrix.linearIndependent_rows_of_det_ne_zero
  rw [forms, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
  have h : J.triangular.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (by revert hij; decide)
  exact h.det_ne_zero_iff.mpr (by intro i; fin_cases i <;> exact one_ne_zero)

set_option maxHeartbeats 1000000 in
/-- All fourteen forms have coefficients in the specified curve-period field. -/
theorem mem : ∀ i j, J.forms i j ∈ curvePeriodField := by
  have h2 : (2:ℂ) ∈ curvePeriodField := by simp
  have ha := J.ha
  have hb := J.hb
  have hc := J.hc
  have hm {x y : ℂ} (h : x ∈ curvePeriodField) (k : y ∈ curvePeriodField) :=
    curvePeriodField.mul_mem h k
  have hn {x : ℂ} (h : x ∈ curvePeriodField) := curvePeriodField.neg_mem h
  have hp {x : ℂ} (h : x ∈ curvePeriodField) := curvePeriodField.pow_mem h 2
  rintro (i | i) (j | j)
  · simp only [forms, Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
    split <;> simp
  · exact curvePeriodField.zero_mem
  · fin_cases i <;> fin_cases j <;> first
      | exact curvePeriodField.zero_mem
      | exact hn ha
      | exact hn (hb _)
      | exact hn (hc _)
      | exact hp ha
      | exact hp (hb _)
      | exact hm (hm h2 ha) (hb _)
      | exact hm (hm h2 (hb _)) (hb _)
      | exact curvePeriodField.add_mem (hp (hb _)) (hm (hm h2 (hb _)) (hb _))
  · fin_cases i <;> fin_cases j <;> first
      | exact curvePeriodField.zero_mem
      | exact curvePeriodField.one_mem
      | exact hm (hn h2) ha
      | exact hm (hn h2) (hb _)

/-- The fourteen rational coordinates in the same order as the two blocks. -/
def weighted (n e : ℕ) (m : ℚ) : Fin 9 ⊕ Fin 5 → ℚ :=
  Sum.elim ![1,e,(e:ℚ)^2,(e:ℚ)^3,(e:ℚ)^4,n,(n:ℚ)*e,(n:ℚ)*e^2,(n:ℚ)^2]
    ![m,m*e,m*e^2,n*m,m^2]

set_option maxHeartbeats 1200000 in
/-- The translation sends the three moving linear coordinates to the deviations,
then sends the last two to the corrected mixed term and the squared deviation. -/
theorem evaluate (n e : ℕ) (m : ℚ) :
    J.forms.mulVec (fun j => weighted n e m j) =
      Sum.elim (fun i => (weighted n e m (.inl i):ℂ))
        (fun i => ((![J.dev n e m, J.dev n e m * e, J.dev n e m * (e:ℝ)^2,
          n * J.dev n e m - J.corr e, J.dev n e m ^ 2] i : ℝ) : ℂ)) := by
  rw [forms, Matrix.fromBlocks_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]
  funext i
  rcases i with i | i
  · rfl
  fin_cases i <;>
    simp [dotProduct, Fin.sum_univ_succ, translation, triangular, weighted,
      dev, offset, corr] <;> ring

set_option maxHeartbeats 800000 in
/-- Exact real-place product, including the sixteenth power of the delay. -/
theorem arch (n e : ℕ) (m : ℚ) :
    (∏ i, ‖J.forms.mulVec (fun j => weighted n e m j) i‖) =
      (e:ℝ)^16 * |(n:ℝ) * J.dev n e m|^5 * |(n:ℝ) * J.dev n e m - J.corr e| := by
  rw [J.evaluate, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Fin.prod_univ_succ, Fin.prod_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, weighted, Rat.cast_one, Rat.cast_natCast,
    Rat.cast_mul, Rat.cast_pow, Complex.norm_natCast, norm_pow, norm_mul, norm_one,
    Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_mul, abs_of_nonneg (Nat.cast_nonneg e : (0:ℝ) ≤ e),
    abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  ring

/-- The finite-place product counts six powers each of the index and the
rational correction. No estimate at a prime has yet been discarded. -/
theorem finite (S : Finset Nat.Primes) (n e : ℕ) (m : ℚ) :
    (∏ i, localWeight S (weighted n e m i)) =
      localWeight S e ^ 16 * (localWeight S n * localWeight S m)^6 := by
  have h : localWeight S 1 = 1 := by simp [localWeight]
  rw [Fintype.prod_sum_type]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, weighted, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_succ, weight_mul, weight_pow, h]
  ring

/-- Polynomial heights and common clearing follow from subpolynomial delay
and an admissible correction. -/
theorem admissible {u : Filter ℕ} (hu : u ≤ atTop) {S : Finset Nat.Primes}
    {m : ℕ → ℚ} (hm : Admissible u S m) {e : ℕ → ℕ} (he : Slow u (fun n => (e n:ℝ))) :
    ∀ i, Admissible u S (fun n => weighted n (e n) (m n) i) := by
  have h : Admissible u S (fun n => e n) := by
    simpa using Slow.integer (z := fun n => e n) (by simpa using he) hu S
  have hn := Admissible.index (S := S) hu
  rintro (i | i)
  · fin_cases i
    · exact Admissible.one hu
    · exact h
    · exact h.pow hu 2
    · exact h.pow hu 3
    · exact h.pow hu 4
    · exact hn
    · exact hn.mul h
    · exact hn.mul (h.pow hu 2)
    · exact hn.pow hu 2
  · fin_cases i
    · exact hm
    · exact hm.mul h
    · exact hm.mul (h.pow hu 2)
    · exact hn.mul hm
    · exact hm.pow hu 2

/-- The six coordinates when the delay is constant. -/
def fixed (n : ℕ) (m : ℚ) : Fin 6 → ℚ := ![1,n,m,(n:ℚ)^2,n*m,m^2]

/-- The six-coordinate evaluations with a rational correction. -/
theorem fixed_arch (n e : ℕ) (m : ℚ) :
    (∏ i, ‖(Approx.quadMatrix J.a (J.offset e) (J.corr e)).mulVec
      (fun j => fixed n m j) i‖) =
      |(n:ℝ) * J.dev n e m|^3 * |(n:ℝ) * J.dev n e m - J.corr e| := by
  let L := J.dev n e m
  have hid : (Approx.quadMatrix J.a (J.offset e) (J.corr e)).mulVec (fun j => fixed n m j) =
      (fun i => ((![1,(n:ℝ),L,(n:ℝ)^2,(n:ℝ)*L-J.corr e,L^2] i : ℝ):ℂ)) := by
    funext i
    fin_cases i <;>
      simp [L, dev, fixed, Approx.quadMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring
  rw [hid]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Complex.norm_real, Real.norm_eq_abs, abs_one, abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    abs_pow, abs_mul, L]
  ring

/-- The six-coordinate finite product has four powers of each large factor. -/
theorem fixed_finite (S : Finset Nat.Primes) (n : ℕ) (m : ℚ) :
    (∏ i, localWeight S (fixed n m i)) = (localWeight S n * localWeight S m)^4 := by
  have h : localWeight S 1 = 1 := by simp [localWeight]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, fixed, Matrix.cons_val_zero,
    Matrix.cons_val_succ, weight_mul, weight_pow, h]
  ring

/-- Fixed systems require only admissibility of the correction. -/
theorem fixed_admissible {u : Filter ℕ} (hu : u ≤ atTop) {S : Finset Nat.Primes}
    {m : ℕ → ℚ} (hm : Admissible u S m) :
    ∀ i, Admissible u S (fun n => fixed n (m n) i) := by
  have hn := Admissible.index (S := S) hu
  intro i
  fin_cases i
  · exact Admissible.one hu
  · exact hn
  · exact hm
  · exact hn.pow hu 2
  · exact hn.mul hm
  · exact hm.pow hu 2

end Jet

end OddZeta.FreeStarts
end

#lint+ docBlameThm
