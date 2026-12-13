module

import Batteries.Tactic.Lint
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
public import OddZeta.Subspace
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
public import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! # OddZeta.Lattice · v0.2.0 -/

@[expose] public section

/-! ## Area of a union of translated lattice cells (§8) -/

noncomputable section
namespace OddZeta.Curve.Plane

open MeasureTheory
open scoped ENNReal Matrix

/-- The ambient plane with the coordinate sup norm. -/
abbrev R2 := Fin 2 → ℝ

/-- Integral coordinates in the plane. -/
abbrev Z2 := Fin 2 → ℤ

/-- Two by two real matrices. -/
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℝ

/-- Coordinatewise inclusion of the integer lattice. -/
def point (i : Z2) : R2 := fun j => i j

/-- The normalized half-open target rectangle. -/
def inside (x : R2) : Prop :=
  1 ≤ x 0 ∧ x 0 < 2 ∧ |x 1| < 1

/-- All lattice indices whose translated base points lie in the rectangle. -/
def hits (A : Mat2) (v : R2) : Set Z2 := {i | inside (v + A *ᵥ point i)}

/-- The half-open unit square based at an integer point. -/
def cell (i : Z2) : Set R2 :=
  Set.pi Set.univ (fun j => Set.Ico (point i j) (point i j + 1))

/-- The image of the half-open squares indexed by a set of lattice points. -/
def tiles (A : Mat2) (s : Set Z2) : Set R2 :=
  A.toLin' '' (⋃ i ∈ s, cell i)

/-- The floor selects the unique half-open square containing each point. -/
theorem mem_cell {i : Z2} {x : R2} :
    x ∈ cell i ↔ (fun j => ⌊x j⌋) = i := by
  constructor
  · intro h
    exact funext fun j => Int.floor_eq_iff.mpr (h j (Set.mem_univ _))
  · intro h j _
    exact Int.floor_eq_iff.mp (congrFun h j)

/-- The image of the cells has area equal to their number times the covolume. -/
theorem volume_tiles (A : Mat2) (s : Set Z2) :
    volume (tiles A s) = ENNReal.ofReal |A.det| * s.encard := by
  have hd : s.PairwiseDisjoint cell := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun _ hx hy =>
      hij ((mem_cell.mp hx).symm.trans (mem_cell.mp hy))
  have hm (i : Z2) : MeasurableSet (cell i) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Ico)
  have hu (i : Z2) : volume (cell i) = 1 := by
    unfold cell
    rw [Real.volume_pi_Ico (a := point i) (b := fun j => point i j + 1)]
    simp
  unfold tiles
  rw [Measure.addHaar_image_linearMap, LinearMap.det_toLin',
    measure_biUnion (Set.to_countable s) hd (fun i _ => hm i)]
  simp only [hu, ENNReal.tsum_set_one]

/-- A point of a cell moves by strictly less than twice the largest entry bound. -/
theorem cell_deviation {A : Mat2} {L : ℝ} (hL : 0 < L)
    (hA : ∀ j k, |A j k| ≤ L) {i : Z2} {x : R2} (hx : x ∈ cell i) (j : Fin 2) :
    |(A *ᵥ x) j - (A *ᵥ point i) j| < 2 * L := by
  have ht (k : Fin 2) : |A j k * (x k - point i k)| < L := by
    obtain ⟨ha, hb⟩ := hx k (Set.mem_univ _)
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ha)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hA j k) (sub_nonneg.mpr ha))
      (by nlinarith)
  rw [← Pi.sub_apply, ← Matrix.mulVec_sub]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.sub_apply]
  exact lt_of_le_of_lt (abs_add_le _ _) (by linarith [ht 0, ht 1])

end OddZeta.Curve.Plane
end

/-! ## Counting an arbitrary translate in the half-open rectangle (§8) -/

noncomputable section
namespace OddZeta.Curve.Plane

open MeasureTheory
open scoped ENNReal Matrix

/-- A closed bounding rectangle, also used with a negative margin. -/
def padded (v : R2) (r : ℝ) : Set R2 :=
  Set.Icc ![1 - v 0 - r, -1 - v 1 - r] ![2 - v 0 + r, 1 - v 1 + r]

/-- Volume after moving the four sides outwards by a signed distance. -/
theorem volume_padded (v : R2) {r : ℝ} (hr : -(1/2) ≤ r) :
    (volume (padded v r)).toReal = (1 + 2*r) * (2 + 2*r) := by
  have h : (![1 - v 0 - r, -1 - v 1 - r] : R2) ≤ ![2 - v 0 + r, 1 - v 1 + r] := by
    intro j
    fin_cases j <;> simp <;> linarith
  rw [padded, Real.volume_Icc_pi_toReal h, Fin.prod_univ_two]
  simp
  ring

/-- Every tile based in the target lies in its enlargement. -/
theorem tiles_outer (A : Mat2) (v : R2) {L : ℝ} (hL : 0 < L)
    (hA : ∀ j k, |A j k| ≤ L) :
    tiles A (hits A v) ⊆ padded v (2 * L) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx
  have h0 := abs_lt.mp (cell_deviation hL hA hxi 0)
  have h1 := abs_lt.mp (cell_deviation hL hA hxi 1)
  obtain ⟨ha, hb, hc⟩ := hi
  rw [abs_lt] at hc
  simp only [Pi.add_apply] at ha hb hc
  constructor <;> intro j <;> fin_cases j <;> simp [Matrix.toLin'_apply] <;> linarith

/-- Every point strictly clear of the sides comes from a counted tile. -/
theorem tiles_inner (A : Mat2) (v : R2) (hdet : A.det ≠ 0) {L : ℝ} (hL : 0 < L)
    (hA : ∀ j k, |A j k| ≤ L) :
    padded v (-(2 * L)) ⊆ tiles A (hits A v) := by
  intro y hy
  have hs : Function.Surjective A.toLin' :=
    (A.toLin'.equivOfDetNeZero (by rwa [LinearMap.det_toLin'])).surjective
  obtain ⟨x, rfl⟩ := hs y
  let i : Z2 := fun j => ⌊x j⌋
  have hx : x ∈ cell i := mem_cell.mpr rfl
  have h0 := abs_lt.mp (cell_deviation hL hA hx 0)
  have h1 := abs_lt.mp (cell_deviation hL hA hx 1)
  have hy0 := And.intro (hy.1 0) (hy.2 0)
  have hy1 := And.intro (hy.1 1) (hy.2 1)
  simp [Matrix.toLin'_apply] at hy0 hy1
  refine ⟨x, Set.mem_iUnion₂.mpr ⟨i, ?_, hx⟩, rfl⟩
  change inside _
  simp only [inside, Pi.add_apply, abs_lt]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- A nonsingular translated lattice has only finitely many points in the target. -/
theorem hits_finite (A : Mat2) (v : R2) (hdet : A.det ≠ 0) :
    (hits A v).Finite := by
  let L := 1 + |A 0 0| + |A 0 1| + |A 1 0| + |A 1 1|
  have hL : 0 < L := by unfold L; positivity
  have hA : ∀ j k, |A j k| ≤ L := by
    intro j k
    unfold L
    fin_cases j <;> fin_cases k <;> simp <;>
      linarith [abs_nonneg (A 0 0), abs_nonneg (A 0 1), abs_nonneg (A 1 0), abs_nonneg (A 1 1)]
  have ht : volume (tiles A (hits A v)) < ∞ :=
    (measure_mono (tiles_outer A v hL hA)).trans_lt measure_Icc_lt_top
  by_contra hinf
  have hi : (hits A v).Infinite := hinf
  rw [volume_tiles, hi.encard_eq, ENat.toENNReal_top,
    ENNReal.mul_top ((ENNReal.ofReal_pos.mpr (abs_pos.mpr hdet)).ne')] at ht
  exact lt_irrefl _ ht

/-- Uniform lattice point estimate including translates whose points meet a side. -/
theorem rectangle_estimate (A : Mat2) (v : R2) (hdet : A.det ≠ 0) {L : ℝ}
    (hL : 0 < L) (hA : ∀ j k, |A j k| ≤ L) :
    |(|A.det|) * (hits A v).ncard - 2| ≤ 12 * L + 16 * L^2 := by
  have hf := hits_finite A v hdet
  have hv : (volume (tiles A (hits A v))).toReal = |A.det| * (hits A v).ncard := by
    rw [volume_tiles, hf.encard_eq_coe_toFinset_card, ENat.toENNReal_coe,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_natCast,
      Set.ncard_eq_toFinset_card _ hf]
  have hout := measure_mono (μ := volume) (tiles_outer A v hL hA)
  have hfin : volume (padded v (2 * L)) < ∞ := measure_Icc_lt_top
  have hu := ENNReal.toReal_mono hfin.ne hout
  rw [volume_padded v (by linarith), hv] at hu
  rw [abs_le]
  refine ⟨?_, by nlinarith⟩
  by_cases h : -(1/2) ≤ -(2 * L)
  · have hi := ENNReal.toReal_mono (hout.trans_lt hfin).ne
      (measure_mono (tiles_inner A v hdet hL hA))
    rw [volume_padded v h, hv] at hi
    nlinarith [sq_nonneg L]
  · have hn : 0 ≤ |A.det| * (hits A v).ncard := by positivity
    nlinarith [sq_nonneg L]

end OddZeta.Curve.Plane
end

/-! ## Parameters and normalized lattice for prescribed parts (§8) -/

noncomputable section
namespace OddZeta.Curve.Plane

open Matrix

/-- Admissible scales and prescribed parts. The admissibility condition is
written without a division, so it also supplies positivity of the strip. -/
structure Window (S : Finset Nat.Primes) where
  /-- Numerator part. -/
  P : ℕ
  /-- Denominator part. -/
  D : ℕ
  /-- Lower endpoint of the denominator interval. -/
  X : ℝ
  /-- The rescaled area parameter. -/
  H : ℝ
  /-- The numerator part is supported on S. -/
  hP : sPart S P = P
  /-- The denominator part is supported on S. -/
  hD : sPart S D = D
  /-- No local obstruction. -/
  coprime : P.Coprime D
  /-- Domain for the denominator. -/
  hX : 2 ≤ X
  /-- Lower bound for the area. -/
  hH : 1 ≤ H
  /-- The strip has half-width at most one. -/
  admissible : P * (D : ℝ) * H ≤ X

variable {S : Finset Nat.Primes}

namespace Window

variable (w : Window S)

/-- Positivity follows from support. -/
theorem P_pos : 0 < w.P := w.hP ▸ sPart_pos S w.P

/-- Positivity follows from support. -/
theorem D_pos : 0 < w.D := w.hD ▸ sPart_pos S w.D

/-- The real numerator scale is at least one. -/
theorem P_one : 1 ≤ (w.P : ℝ) := by exact_mod_cast w.P_pos

/-- The real denominator scale is at least one. -/
theorem D_one : 1 ≤ (w.D : ℝ) := by exact_mod_cast w.D_pos

/-- The parameter is bounded away from zero. -/
theorem X_one : 1 ≤ w.X := le_trans (by norm_num) w.hX

/-- The parameter is positive. -/
theorem X_pos : 0 < w.X := zero_lt_one.trans_le w.X_one

/-- The area parameter is positive. -/
theorem H_pos : 0 < w.H := zero_lt_one.trans_le w.hH

/-- The square root of the area parameter is at least one. -/
theorem sqrt_one : 1 ≤ Real.sqrt w.H := Real.one_le_sqrt.mpr w.hH

/-- The area parameter is at most X. -/
theorem H_le : w.H ≤ w.X := by
  refine le_trans ?_ w.admissible
  simpa using mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le w.P_one w.D_one)
    w.H_pos.le

/-- Size of the Dirichlet approximation problem. -/
theorem root_le : w.D * Real.sqrt w.H ≤ w.X := by
  have hs : Real.sqrt w.H ≤ w.H := by
    nlinarith [w.sqrt_one, Real.sq_sqrt w.H_pos.le]
  exact le_trans (mul_le_mul (le_mul_of_one_le_left (by positivity) w.P_one)
    hs (Real.sqrt_nonneg _) (by positivity)) w.admissible

/-- Half-width before normalization. -/
def delta : ℝ := w.P * (w.D : ℝ) * w.H / w.X

/-- Positivity of the half-width. -/
theorem delta_pos : 0 < w.delta := by
  have hp := w.P_pos
  have hd := w.D_pos
  have hx := w.X_pos
  have hh := w.H_pos
  unfold delta
  positivity

/-- Upper endpoint of the allowed half-width. -/
theorem delta_le : w.delta ≤ 1 := (div_le_one w.X_pos).mpr w.admissible

/-- The covolume identity in undivided form. -/
theorem scale : w.X * w.delta = w.P * (w.D : ℝ) * w.H := by
  rw [delta, mul_div_cancel₀ _ w.X_pos.ne']

/-- Matrix taking the integer coordinates b,a to the normalized strip. -/
def lattice (ξ : ℝ) : Mat2 :=
  !![(w.D : ℝ) / w.X, 0; (w.D : ℝ) * ξ / w.delta, -(w.P : ℝ) / w.delta]

/-- The denominator coordinate. -/
theorem fst (ξ : ℝ) (i : Z2) :
    (w.lattice ξ *ᵥ point i) 0 = (w.D : ℝ) * i 0 / w.X := by
  simp [lattice, point, mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- The normalized error. -/
theorem snd (ξ : ℝ) (i : Z2) :
    (w.lattice ξ *ᵥ point i) 1 =
      ((w.D : ℝ) * i 0 * ξ - w.P * (i 1 : ℝ)) / w.delta := by
  simp [lattice, point, mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- Covolume in the normalized coordinates. -/
theorem det (ξ : ℝ) : (w.lattice ξ).det = -(1 / w.H) := by
  have hp := w.P_pos
  have hd := w.D_pos
  have hx := w.X_pos
  have hh := w.H_pos
  simp [lattice, Matrix.det_fin_two, delta]
  field_simp

/-- Nonsingularity in every admissible window. -/
theorem nonsingular (ξ : ℝ) : (w.lattice ξ).det ≠ 0 := by
  rw [w.det]
  exact neg_ne_zero.mpr (one_div_ne_zero w.H_pos.ne')

end Window

/-- Sup length, expressed with coordinates to simplify the reduction argument. -/
def size (x : R2) : ℝ := max |x 0| |x 1|

/-- Each absolute coordinate is dominated by the sup length. -/
theorem abs_le_size (x : R2) (j : Fin 2) : |x j| ≤ size x := by
  fin_cases j
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- Every sup length is nonnegative. -/
theorem size_nonneg (x : R2) : 0 ≤ size x :=
  (abs_nonneg _).trans (abs_le_size x 0)

/-- Bounding both coordinates suffices. -/
theorem size_le {x : R2} {r : ℝ} (h : ∀ j, |x j| ≤ r) : size x ≤ r :=
  max_le (h 0) (h 1)

/-- The target lies in the ball of radius two. -/
theorem size_inside {x : R2} (h : inside x) : size x < 2 := by
  refine max_lt ?_ (h.2.2.trans (by norm_num))
  rw [abs_of_pos (by linarith [h.1] : 0 < x 0)]
  exact h.2.1

/-- Homogeneity for positive scalar multiples. -/
theorem size_smul (x : R2) {c : ℝ} (hc : 0 ≤ c) : size (c • x) = c * size x := by
  simp only [size, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc,
    mul_max_of_nonneg _ _ hc]

end OddZeta.Curve.Plane
end

/-! ## A uniform lower bound for all nonzero lattice vectors (§8) -/

noncomputable section
namespace OddZeta.Curve.Plane

open Matrix

variable {S : Finset Nat.Primes}

namespace Window

variable (w : Window S)

/-- A nonzero product of the two prescribed coordinates contains the two parts. -/
theorem product_part {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (w.P : ℝ) * w.D ≤ (sPart S ((w.P * a) * (w.D * b)).natAbs : ℝ) := by
  have hp := w.P_pos.ne'
  have hd := w.D_pos.ne'
  have hn := Int.natAbs_ne_zero.mpr ha
  have hm := Int.natAbs_ne_zero.mpr hb
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
    sPart_mul S (mul_ne_zero hp hn) (mul_ne_zero hd hm), sPart_mul S hp hn, sPart_mul S hd hm,
    w.hP, w.hD]
  exact_mod_cast Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (sPart_pos S _))
    (Nat.le_mul_of_pos_right _ (sPart_pos S _))

/-- The absolute denominator is bounded by X times the normalized length. -/
theorem den_bound (ξ : ℝ) (i : Z2) :
    |(w.D : ℝ) * i 0| ≤ size (w.lattice ξ *ᵥ point i) * w.X := by
  have ht := abs_le_size (w.lattice ξ *ᵥ point i) 0
  rw [w.fst, abs_div, abs_of_pos w.X_pos] at ht
  exact (div_le_iff₀ w.X_pos).mp ht

/-- The residual is bounded by the half-width times the normalized length. -/
theorem err_bound (ξ : ℝ) (i : Z2) :
    |(w.D : ℝ) * i 0 * ξ - w.P * (i 1 : ℝ)| ≤ size (w.lattice ξ *ᵥ point i) * w.delta := by
  have ht := abs_le_size (w.lattice ξ *ᵥ point i) 1
  rw [w.snd, abs_div, abs_of_pos w.delta_pos] at ht
  exact (div_le_iff₀ w.delta_pos).mp ht

end Window

/-- Uniform lower estimate in the normalized plane. The source inequality is
applied with exponent twice the desired loss, before taking a square root. -/
theorem short_bound {ξ : ℝ} (hξ : 0 < ξ) (hr : RidoutStrip S ξ)
    {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (w : Window S) (i : Z2), i ≠ 0 →
      c ≤ size (w.lattice ξ *ᵥ point i) * (w.X ^ η) * Real.sqrt w.H := by
  obtain ⟨C, hC, h⟩ := hr (η+η) (by positivity)
  refine ⟨min 1 (min ξ (Real.sqrt C)), by positivity, min_le_left _ _, ?_⟩
  intro w i hi
  let r := size (w.lattice ξ *ᵥ point i)
  have hr0 : 0 ≤ r := size_nonneg _
  have ht : 1 ≤ w.X ^ η := Real.one_le_rpow w.X_one hη.le
  have hg : r ≤ r * w.X ^ η * Real.sqrt w.H :=
    (le_mul_of_one_le_right hr0 ht).trans
      (le_mul_of_one_le_right (mul_nonneg hr0 (zero_le_one.trans ht)) w.sqrt_one)
  by_cases hsmall : r < 1
  · have hd := w.den_bound ξ i
    have he := w.err_bound ξ i
    have her := he.trans (mul_le_of_le_one_right hr0 w.delta_le)
    have hq : |(w.D : ℝ) * i 0| ≤ w.X :=
      hd.trans (mul_le_of_le_one_left w.X_pos.le hsmall.le)
    by_cases hb : i 0 = 0
    · have ha : i 1 ≠ 0 := by
        intro hz
        exact hi (funext (by intro j; fin_cases j <;> assumption))
      have h1 : 1 ≤ |(i 1 : ℝ)| := by exact_mod_cast Int.one_le_abs ha
      simp only [hb, Int.cast_zero, mul_zero, zero_mul, zero_sub, abs_neg, abs_mul,
        Nat.abs_cast] at her
      exact (min_le_left _ _).trans
        ((one_le_mul_of_one_le_of_one_le w.P_one h1).trans (her.trans hg))
    by_cases ha : i 1 = 0
    · have h1 : 1 ≤ |(i 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hb
      simp only [ha, Int.cast_zero, mul_zero, sub_zero, abs_mul, abs_of_pos hξ,
        Nat.abs_cast] at her
      exact (min_le_of_right_le (min_le_left _ _)).trans
        ((le_mul_of_one_le_left hξ.le (one_le_mul_of_one_le_of_one_le w.D_one h1)).trans
          (her.trans hg))
    have hp' : (w.P : ℤ) * i 1 ≠ 0 :=
      mul_ne_zero (by exact_mod_cast w.P_pos.ne') ha
    have hq' : (w.D : ℤ) * i 0 ≠ 0 :=
      mul_ne_zero (by exact_mod_cast w.D_pos.ne') hb
    have hpq := h _ _ hp' hq' (by push_cast; exact her.trans (hsmall.le.trans (by norm_num)))
    push_cast at hpq
    have hqp : 0 < |(w.D : ℝ) * i 0| :=
      abs_pos.mpr (mul_ne_zero (by exact_mod_cast w.D_pos.ne') (Int.cast_ne_zero.mpr hb))
    have hl := Real.rpow_le_rpow_of_nonpos hqp hq (by linarith : -(η+η) ≤ 0)
    have hs : C * ((w.P : ℝ) * w.D) * w.X ^ (-(η+η)) ≤ r*w.X * (r*w.delta) := by
      refine le_trans ?_ (hpq.trans (mul_le_mul hd he (abs_nonneg _) (le_trans (abs_nonneg _) hd)))
      exact mul_le_mul (mul_le_mul_of_nonneg_left (w.product_part ha hb) hC.le) hl
        (Real.rpow_nonneg w.X_pos.le _) (by positivity)
    rw [Real.rpow_neg w.X_pos.le, ← div_eq_mul_inv, Real.rpow_add w.X_pos,
      div_le_iff₀ (by positivity : 0 < w.X ^ η * w.X ^ η)] at hs
    refine min_le_of_right_le (min_le_of_right_le (Real.sqrt_le_iff.mpr ⟨?_, ?_⟩))
    · exact hr0.trans hg
    have hpd : 0 < (w.P : ℝ) * w.D := by
      exact mul_pos (by exact_mod_cast w.P_pos) (by exact_mod_cast w.D_pos)
    refine (mul_le_mul_iff_left₀ hpd).mp (le_trans hs ?_)
    change r*w.X * (r*w.delta) * _ ≤ (r * w.X ^ η * Real.sqrt w.H)^2 * _
    rw [mul_pow, Real.sq_sqrt w.H_pos.le]
    apply le_of_eq
    calc
      _ = r^2 * (w.X * w.delta) * (w.X ^ η)^2 := by ring
      _ = _ := by rw [w.scale]; ring
  · exact (min_le_left _ _).trans ((le_of_not_gt hsmall).trans hg)

end OddZeta.Curve.Plane
end

/-! ## Unimodular change of coordinates and determinant identities (§8) -/

noncomputable section
namespace OddZeta.Curve.Plane

open Matrix

/-- The signed area in integral coordinates. -/
def area (u v : Z2) : ℤ := u 0 * v 1 - u 1 * v 0

/-- Integer combination with prescribed columns. -/
def combo (u v z : Z2) : Z2 := fun j => u j * z 0 + v j * z 1

/-- A primitive first column admits an oriented completion. -/
theorem complete {u : Z2} (hu : IsCoprime (u 0) (u 1)) :
    ∃ v, area u v = 1 := by
  obtain ⟨a,b,h⟩ := hu
  refine ⟨![-b,a], ?_⟩
  simp [area]
  linarith

/-- The orientation identity gives an explicit integral inverse. -/
theorem combo_bijective {u v : Z2} (h : area u v = 1) :
    Function.Bijective (combo u v) := by
  unfold area at h
  let f : Z2 → Z2 := fun z => ![area z v, area u z]
  have hg : Function.LeftInverse f (combo u v) := by
    intro z
    ext j
    fin_cases j <;> simp [f, combo, area] <;>
      first | linear_combination z 0 * h | linear_combination z 1 * h
  have hf : Function.RightInverse f (combo u v) := by
    intro z
    ext j
    simp [f, combo]
    fin_cases j <;> simp [area] <;>
      first | linear_combination z 0 * h | linear_combination z 1 * h
  exact ⟨hg.injective,hf.surjective⟩

/-- Two lattice vectors as columns in real coordinates. -/
def columns (x y : R2) : Mat2 := !![x 0, y 0; x 1, y 1]

/-- First column. -/
@[simp] theorem columns_fst (x y : R2) (j : Fin 2) : columns x y j 0 = x j := by
  fin_cases j <;> simp [columns]

/-- Second column. -/
@[simp] theorem columns_snd (x y : R2) (j : Fin 2) : columns x y j 1 = y j := by
  fin_cases j <;> simp [columns]

/-- Multiplication by the matrix with these columns. -/
theorem columns_mul (A : Mat2) (u v : Z2) :
    columns (A *ᵥ point u) (A *ᵥ point v) = A * columns (point u) (point v) := by
  ext i j
  fin_cases j <;> simp [Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two]

/-- A unimodular change does not alter determinant. -/
theorem det_columns (A : Mat2) {u v : Z2} (h : area u v = 1) :
    (columns (A *ᵥ point u) (A *ᵥ point v)).det = A.det := by
  rw [columns_mul, det_mul, det_fin_two (columns _ _)]
  have he : (u 0 : ℝ) * v 1 - u 1 * (v 0 : ℝ) = 1 := by
    exact_mod_cast (show u 0 * v 1 - u 1 * v 0 = 1 from h)
  rw [mul_comm (u 1 : ℝ)] at he
  simp only [columns_fst, columns_snd, point, he, mul_one]

/-- Integral reindexing gives the same geometric points. -/
theorem combo_point (A : Mat2) (u v z : Z2) :
    A *ᵥ point (combo u v z) = columns (A *ᵥ point u) (A *ᵥ point v) *ᵥ point z := by
  rw [columns_mul, ← mulVec_mulVec]
  congr 1
  ext j
  simp [mulVec, dotProduct, Fin.sum_univ_two, point, combo]

end OddZeta.Curve.Plane
end

/-! ## A short primitive first column by Dirichlet approximation (§8) -/

noncomputable section
namespace OddZeta.Curve.Plane

open Matrix

/-- Reduced rational approximants yield primitive integer columns. -/
theorem dirichlet_column (α T : ℝ) (hT : 1 ≤ T) :
    ∃ u : Z2, u ≠ 0 ∧ IsCoprime (u 0) (u 1) ∧ 0 < (u 0 : ℝ) ∧
      (u 0 : ℝ) ≤ T ∧ |(u 0 : ℝ)*α - u 1| ≤ 1 / T := by
  obtain ⟨q,hq,hden⟩ :=
    Real.exists_rat_abs_sub_le_and_den_le α (Nat.floor_pos.mpr hT)
  have hp : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hd : (q.den : ℝ) ≤ T := (Nat.cast_le.mpr hden).trans
    (Nat.floor_le (zero_le_one.trans hT))
  refine ⟨![(q.den : ℤ),q.num], ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hf := congrFun h 0
    simp at hf
  · rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def]
    simpa using q.reduced.symm
  · simpa using hp
  · simpa using hd
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_natCast]
    have ht : 0 < T := zero_lt_one.trans_le hT
    calc
      _ = (q.den : ℝ) * |α - (q : ℝ)| := by
        conv_rhs => lhs; rw [← abs_of_pos hp]
        rw [Rat.cast_def, ← abs_mul, mul_sub, mul_div_cancel₀ _ hp.ne']
      _ ≤ (q.den : ℝ) * (1 / ((⌊T⌋₊ + 1 : ℝ) * q.den)) :=
        mul_le_mul_of_nonneg_left hq hp.le
      _ = 1 / (⌊T⌋₊ + 1 : ℝ) := by field_simp
      _ ≤ 1 / T := one_div_le_one_div_of_le ht (Nat.lt_floor_add_one T).le

/-- Dirichlet approximation gives an actual primitive vector at the area scale. -/
theorem Window.primitive {S : Finset Nat.Primes} (w : Window S) (ξ : ℝ) :
    ∃ u : Z2, u ≠ 0 ∧ IsCoprime (u 0) (u 1) ∧
      size (w.lattice ξ *ᵥ point u) ≤ 1 / Real.sqrt w.H := by
  have hd : 0 < (w.D : ℝ) := by exact_mod_cast w.D_pos
  have hp : 0 < (w.P : ℝ) := by exact_mod_cast w.P_pos
  have hx := w.X_pos
  have hs : 0 < Real.sqrt w.H := zero_lt_one.trans_le w.sqrt_one
  have ht := (one_le_div (mul_pos hd hs)).mpr w.root_le
  obtain ⟨u,hu,hc,h0,h1,h2⟩ := dirichlet_column (w.D * ξ / w.P) _ ht
  refine ⟨u,hu,hc,max_le ?_ ?_⟩
  · rw [w.fst, abs_of_pos (by positivity), div_le_div_iff₀ hx hs]
    rw [le_div_iff₀ (mul_pos hd hs)] at h1
    linarith
  · rw [w.snd, abs_div, abs_of_pos w.delta_pos, div_le_iff₀ w.delta_pos]
    calc
      _ = (w.P : ℝ) * |(u 0 : ℝ) * (w.D * ξ / w.P) - u 1| := by
        conv_rhs => lhs; rw [← abs_of_pos hp]
        rw [← abs_mul]
        congr 1
        field_simp
      _ ≤ (w.P : ℝ) * (1 / (w.X / (w.D * Real.sqrt w.H))) :=
        mul_le_mul_of_nonneg_left h2 hp.le
      _ = _ := by
        unfold Window.delta
        field_simp
        rw [Real.sq_sqrt w.H_pos.le]

end OddZeta.Curve.Plane
end

/-! ## Reduction of the second column in the sup norm (§8) -/

noncomputable section
namespace OddZeta.Curve.Plane

open Matrix

/-- A pivot attaining the larger of the two absolute coordinates. -/
theorem size_pivot (x : R2) : ∃ k, |x k| = size x := by
  rcases le_total |x 0| |x 1| with h|h
  · exact ⟨1,(max_eq_right h).symm⟩
  · exact ⟨0,(max_eq_left h).symm⟩

/-- Every two-coordinate minor is zero or agrees with the determinant up to sign. -/
theorem minor_le (x y : R2) (j k : Fin 2) :
    |x k * y j - x j * y k| ≤ |(columns x y).det| := by
  rw [det_fin_two]
  simp only [columns_fst, columns_snd]
  rw [mul_comm (y 0)]
  fin_cases j <;> fin_cases k <;> simp [abs_sub_comm]

/-- A controlled pivot and the determinant control the full second column. -/
theorem size_second {x y : R2} {k : Fin 2} (hx : 0 < size x)
    (hk : |x k| = size x) (hy : |y k| ≤ size x) :
    size y ≤ size x + |(columns x y).det| / size x := by
  refine size_le (fun j => ?_)
  apply (mul_le_mul_iff_right₀ hx).mp
  rw [mul_add, mul_div_cancel₀ _ hx.ne']
  calc
    _ = |x k * y j| := by rw [abs_mul,hk]
    _ ≤ |x j * y k| + |x k * y j - x j * y k| := by
      simpa using abs_add_le (x j * y k) (x k * y j - x j * y k)
    _ ≤ _ := by
      rw [abs_mul]
      exact add_le_add (mul_le_mul (abs_le_size x j) hy (abs_nonneg _) hx.le) (minor_le x y j k)

/-- The integral shift making the pivot of the second column small. -/
theorem pivot_shift {x y : ℝ} (hx : x ≠ 0) : ∃ t : ℤ, |y - t*x| ≤ |x| := by
  refine ⟨⌊y / x⌋, ?_⟩
  rw [show y - ⌊y / x⌋ * x = (y / x - ⌊y / x⌋) * x by
    rw [sub_mul, div_mul_cancel₀ _ hx], abs_mul, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [Int.lt_floor_add_one (y / x)])

/-- A primitive vector may be completed with controlled size of the second vector. -/
theorem reduced_completion (A : Mat2) (u : Z2) (hu : IsCoprime (u 0) (u 1))
    (hx : 0 < size (A *ᵥ point u)) :
    ∃ v : Z2, area u v = 1 ∧
      size (A *ᵥ point v) ≤ size (A *ᵥ point u) + |A.det| / size (A *ᵥ point u) := by
  obtain ⟨b,hb⟩ := complete hu
  obtain ⟨k,hk⟩ := size_pivot (A *ᵥ point u)
  obtain ⟨t,ht⟩ := pivot_shift (y := (A *ᵥ point b) k)
    (abs_pos.mp (hk.symm ▸ hx : 0 < |(A *ᵥ point u) k|))
  let v : Z2 := fun j => b j - t * u j
  have hv : area u v = 1 := by
    unfold area at hb ⊢
    unfold v
    linear_combination hb
  refine ⟨v,hv,?_⟩
  rw [← det_columns A hv]
  refine size_second hx hk ?_
  have hp : point v = point b - (t : ℝ) • point u := by
    ext j
    simp [v,point]
  rw [hp, mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  exact ht.trans_eq hk

end OddZeta.Curve.Plane
end

/-! ## Uniform control of the two basis vectors and common divisors (§8) -/

noncomputable section
namespace OddZeta.Curve.Plane

open Matrix

/-- Quantitative information needed from the Diophantine inequality. -/
structure Control (S : Finset Nat.Primes) (ξ η K : ℝ) : Prop where
  /-- Positive loss parameter. -/
  loss : 0 < η
  /-- The constant absorbs the radius of the normalized rectangle. -/
  large : 2 ≤ K
  /-- The same lower bound works for the whole family. -/
  shortest : ∀ (w : Window S) (i : Z2), i ≠ 0 →
    2 ≤ K * w.X ^ η * Real.sqrt w.H * size (w.lattice ξ *ᵥ point i)

variable {S : Finset Nat.Primes} {ξ η K : ℝ}

/-- The constant is independent of all four window parameters. -/
theorem exists_control (hξ : 0 < ξ) (hr : RidoutStrip S ξ) (hη : 0 < η) :
    ∃ K, Control S ξ η K := by
  obtain ⟨c,hc,h1,h⟩ := short_bound hξ hr hη
  refine ⟨2/c,hη,(le_div_iff₀ hc).mpr (by linarith),fun w i hi => ?_⟩
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith [h w i hi]

namespace Control

variable (h : Control S ξ η K)

include h

/-- Positivity of the fixed constant. -/
theorem pos : 0 < K := lt_of_lt_of_le (by norm_num) h.large

/-- Loss factor at any admissible X. -/
theorem loss_one (w : Window S) : 1 ≤ w.X ^ η := Real.one_le_rpow w.X_one h.loss.le

/-- A lower bound useful both for floors and the basis estimate. -/
theorem bound_two (w : Window S) : 2 ≤ K * w.X ^ η :=
  h.large.trans (le_mul_of_one_le_right h.pos.le (h.loss_one w))

/-- The reciprocal-size contribution to the reduced second column. -/
theorem det_term (w : Window S) {r : ℝ} (hr : 0 < r)
    (hl : 2 ≤ K * w.X ^ η * Real.sqrt w.H * r) :
    1 / Real.sqrt w.H + |(w.lattice ξ).det| / r ≤ K * w.X ^ η / Real.sqrt w.H := by
  have hs : 0 < Real.sqrt w.H := zero_lt_one.trans_le w.sqrt_one
  have hx := h.bound_two w
  rw [w.det, abs_neg, abs_of_pos (one_div_pos.mpr w.H_pos)]
  have he : (1/w.H) / r ≤ (K * w.X ^ η / 2) / Real.sqrt w.H := by
    have hz : 1/w.H = 1/(Real.sqrt w.H)^2 := by rw [Real.sq_sqrt w.H_pos.le]
    rw [hz]
    field_simp
    linarith
  exact le_trans (add_le_add_right he _) (by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hs.le)

/-- Both columns admit an entrywise bound in a single unimodular basis. -/
theorem basis (w : Window S) :
    ∃ u v : Z2, area u v = 1 ∧ ∀ j k,
      |columns (w.lattice ξ *ᵥ point u) (w.lattice ξ *ᵥ point v) j k| ≤
        K * w.X ^ η / Real.sqrt w.H := by
  obtain ⟨u,hu,hc,hsize⟩ := w.primitive ξ
  have hl := h.shortest w u hu
  have hr : 0 < size (w.lattice ξ *ᵥ point u) := by
    by_contra! hn
    have hz := hn.antisymm (size_nonneg _)
    rw [hz, mul_zero] at hl
    norm_num at hl
  obtain ⟨v,hv,hv'⟩ := reduced_completion (w.lattice ξ) u hc hr
  have ht := h.det_term w hr hl
  refine ⟨u,v,hv,fun j k => ?_⟩
  fin_cases k
  · simp only [Fin.zero_eta, columns_fst]
    exact (abs_le_size _ j).trans (hsize.trans
      (div_le_div_of_nonneg_right (by linarith [h.bound_two w]) (Real.sqrt_nonneg _)))
  · simp only [Fin.mk_one, columns_snd]
    exact (abs_le_size _ j).trans (hv'.trans ((add_le_add_left hsize _).trans ht))

end Control

/-- Integral scaling of a pair of coordinates. -/
def scale (g : ℕ) (i : Z2) : Z2 := fun j => g * i j

/-- The embedding is compatible with natural dilations. -/
theorem point_scale (g : ℕ) (i : Z2) : point (scale g i) = (g : ℝ) • point i := by
  ext j
  simp [point,scale]

/-- Uniform cutoff for the common factors of counted points. -/
def cutoff (w : Window S) (η K : ℝ) : ℕ := ⌊K * w.X ^ η * Real.sqrt w.H⌋₊

/-- The cutoff is at least the square root scale even after taking the floor. -/
theorem Control.cutoff_lower (h : Control S ξ η K) (w : Window S) :
    Real.sqrt w.H ≤ (cutoff w η K : ℝ) := by
  have ht := mul_le_mul_of_nonneg_right (h.bound_two w) (Real.sqrt_nonneg w.H)
  unfold cutoff
  linarith [Nat.lt_floor_add_one (K * w.X ^ η * Real.sqrt w.H),w.sqrt_one]

/-- A dilation of a lattice point that meets the rectangle cannot exceed this cutoff. -/
theorem Control.scale_le (h : Control S ξ η K) (w : Window S) (g : ℕ) (i : Z2)
    (hi : inside (w.lattice ξ *ᵥ point (scale g i))) : g ≤ cutoff w η K := by
  have hn : i ≠ 0 := by
    rintro rfl
    have := hi.1
    norm_num [w.fst,scale] at this
  have hs := size_inside hi
  rw [point_scale, mulVec_smul, size_smul _ (Nat.cast_nonneg g)] at hs
  have hl := h.shortest w i hn
  have hp : 0 < size (w.lattice ξ *ᵥ point i) := by
    by_contra! hh
    rw [hh.antisymm (size_nonneg _), mul_zero] at hl
    norm_num at hl
  exact Nat.le_floor ((mul_le_mul_iff_left₀ hp).mp (hs.le.trans hl))

end OddZeta.Curve.Plane
end

#lint+ docBlameThm
