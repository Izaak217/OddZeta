module

import Batteries.Tactic.Lint
public import OddZeta.Subspace
public import OddZeta.Equidistribution
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
public import OddZeta.Moments
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
public import Mathlib.LinearAlgebra.Matrix.Block
public import OddZeta.GridPhase
public import OddZeta.Gap
import Mathlib.Tactic.IntervalCases
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import OddZeta.Expansion
public import Mathlib.Algebra.Order.Round
public import OddZeta.LogTwo

/-! # OddZeta.Quadratic · v0.2.0 -/

@[expose] public section

/-! ## Escape from rational subspaces and a height bound (§6) -/

noncomputable section
namespace OddZeta.Approx

open Filter Finset Curve

/-- An integer sequence leaves the kernel of each nonzero rational linear form. -/
def Escapes {d : Type} [Fintype d] (x : ℕ → d → ℤ) : Prop :=
  ∀ a : d → ℚ, a ≠ 0 → ∀ᶠ n : ℕ in atTop, (∑ i, a i * (x n i : ℝ)) ≠ 0

variable {d : Type} [Fintype d] {x : ℕ → d → ℤ}

/-- Rational separation yields eventual avoidance of the whole exceptional set. -/
theorem Escapes.avoid (h : Escapes x) (U : Finset (Submodule ℚ (d → ℚ)))
    (hu : ∀ W ∈ U, W ≠ ⊤) :
    ∀ᶠ n : ℕ in atTop, ∀ W ∈ U, (fun j => (x n j : ℚ)) ∉ W := by
  classical
  apply (eventually_all_finset U).mpr
  intro W hW
  obtain ⟨φ, hφ, hk⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr (hu W hW))
  let a := fun i => φ (Pi.single i 1)
  have hsum (y : d → ℚ) : φ y = ∑ i, a i * y i := by
    have hid : (∑ i, y i • (Pi.single i 1 : d → ℚ)) = y := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      φ y = φ (∑ i, y i • (Pi.single i 1 : d → ℚ)) := congrArg φ hid.symm
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, a, mul_comm]
  have ha : a ≠ 0 := by
    intro e
    apply hφ
    ext y
    simp [hsum, e]
  filter_upwards [h a ha] with n hn
  intro hp
  have he := LinearMap.mem_ker.mp (hk hp)
  rw [hsum] at he
  apply hn
  exact_mod_cast he

/-- Local coordinates use the primality of their indices. -/
local instance primeFactApprox (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩

/-- For polynomially bounded heights, the negative power may be taken in the row index. -/
theorem Escapes.product (h : Escapes x) (C : CoordinateSubspace)
    (hd : 2 ≤ Fintype.card d) (S : Finset Nat.Primes)
    (A : Matrix d d ℂ) (ha : LinearIndependent ℂ A.row)
    (hA : ∀ i j, A i j ∈ curvePeriodField) (k : ℕ) (hk : 0 < k)
    (hx : ∀ᶠ n : ℕ in atTop, x n ≠ 0 ∧ ‖x n‖ ≤ (n : ℝ)^k)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ)^(-ε) <
      (∏ i, ‖A.mulVec (fun j => x n j) i‖) *
        (∏ p : S, ∏ i, ‖(x n i : ℚ_[p.val.val])‖) := by
  obtain ⟨U,hu,he⟩ := C.coordinate S d hd A ha hA (ε / k) (by positivity)
  filter_upwards [h.avoid U hu, hx] with n hn hv
  have hl : ((n : ℝ)^k) ^ (-(ε / k)) ≤ ‖x n‖ ^ (-(ε / k)) :=
    Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hv.1) hv.2 (neg_nonpos.mpr (by positivity))
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show (k : ℝ) * -(ε / k) = -ε by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    field_simp] at hl
  apply lt_of_le_of_lt hl
  by_contra! hle
  obtain ⟨W,hw,hwx⟩ := he (x n) hv.1 hle
  exact hn W hw hwx

/-- Version with no finite places. -/
theorem Escapes.arch (h : Escapes x) (C : CoordinateSubspace)
    (hd : 2 ≤ Fintype.card d) (A : Matrix d d ℂ) (ha : LinearIndependent ℂ A.row)
    (hA : ∀ i j, A i j ∈ curvePeriodField) (k : ℕ) (hk : 0 < k)
    (hx : ∀ᶠ n : ℕ in atTop, x n ≠ 0 ∧ ‖x n‖ ≤ (n : ℝ)^k)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ)^(-ε) < (∏ i, ‖A.mulVec (fun j => x n j) i‖) := by
  simpa using h.product C hd ∅ A ha hA k hk hx ε hε

end OddZeta.Approx
end

/-! ## The second correction and nearest integers (§6) -/

noncomputable section
namespace OddZeta.Approx

open Filter Finset Curve

open Asymptotics Topology

/-- The error after extracting the second correction decays by a power. -/
def Expansion (y : ℕ → ℝ) (α β γ : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
    |(n : ℝ) * (y n - (α * n + β)) - γ| ≤ (n : ℝ) ^ (-δ)

/-- Absorb a fixed multiplicative factor by taking a smaller saving. -/
theorem absorb (c ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, c < (n : ℝ) ^ ε :=
  ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop c)

variable {y : ℕ → ℝ} {α β γ : ℝ}

/-- The usual power error in the expansion suffices, with arbitrary positive saving. -/
theorem Expansion.of_bigO {τ : ℝ} (hτ : 0 < τ)
    (h : (fun n : ℕ => y n - (α*n + β + γ/n)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^(-1-τ))) : Expansion y α β γ := by
  obtain ⟨c, hc⟩ := h.bound
  refine ⟨τ/2, by positivity, ?_⟩
  filter_upwards [hc, absorb c (τ/2) (by positivity), eventually_gt_atTop (0:ℕ)] with n hn ha hn0
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  simp only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hn' _)] at hn
  rw [show (n:ℝ) * (y n - (α * n + β)) - γ =
    (n:ℝ) * (y n - (α*n + β + γ/n)) by field_simp; ring, abs_mul, abs_of_pos hn']
  refine (mul_le_mul_of_nonneg_left hn hn'.le).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha.le
    (Real.rpow_nonneg hn'.le _)) hn'.le).trans_eq ?_
  rw [← Real.rpow_add hn', mul_comm, ← Real.rpow_add_one hn'.ne',
    show τ/2 + (-1-τ) + 1 = -(τ/2) by ring]

/-- The order-two bound used by the grid expansion. -/
theorem Expansion.of_err (h : Asym.Err 2 (fun n => y n - (α*n + β + γ/n))) :
    Expansion y α β γ := by
  apply Expansion.of_bigO (τ := 1) one_pos
  refine IsBigO.congr' h .rfl ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  change Asym.eps n ^ 2 = (n:ℝ)^(-(1:ℝ)-1)
  rw [show -(1:ℝ)-1 = -((2:ℕ):ℝ) by norm_num, Real.rpow_neg hn'.le, Real.rpow_natCast,
    Asym.eps, one_div, inv_pow]

/-- Eventual control by a fixed constant after multiplication by the index. -/
theorem Expansion.bound (h : Expansion y α β γ) :
    ∀ᶠ n : ℕ in atTop, |(n:ℝ) * (y n - (α*n + β))| ≤ 1 + |γ| := by
  obtain ⟨δ,hδ,he⟩ := h
  filter_upwards [he, eventually_ge_atTop (1:ℕ)] with n hn hn1
  have hle : (n:ℝ)^(-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast hn1) (neg_nonpos.mpr hδ.le)
  exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans (hn.trans hle))

/-- Nearest integers retain the same limiting slope. -/
theorem Expansion.slope (h : Expansion y α β γ) :
    Tendsto (fun n : ℕ => (round (y n) : ℝ) / n) atTop (𝓝 α) := by
  have hupper : Tendsto (fun n : ℕ => (1/2 + (1 + |γ|) + |β|) / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (.of_forall (fun _ => dist_nonneg)) ?_
  filter_upwards [h.bound, eventually_ge_atTop (1:ℕ)] with n hn hn1
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hn' : (0:ℝ) < n := zero_lt_one.trans_le h1
  rw [abs_mul, abs_of_pos hn'] at hn
  have hb : |y n - (α*n + β)| ≤ 1 + |γ| :=
    (le_mul_of_one_le_left (abs_nonneg _) h1).trans hn
  rw [Real.dist_eq, show (round (y n) : ℝ) / n - α =
    ((round (y n) - y n) + (y n - (α*n + β)) + β) / n by field_simp; ring,
    abs_div, abs_of_pos hn']
  apply div_le_div_of_nonneg_right _ hn'.le
  have hd : |(round (y n):ℝ) - y n| ≤ 1/2 := by
    rw [abs_sub_comm]
    exact abs_sub_round _
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hd hb)) le_rfl)

/-- A polynomial height bound without a slope-dependent constant. -/
theorem Expansion.height (h : Expansion y α β γ) :
    ∀ᶠ n : ℕ in atTop, |(round (y n) : ℝ)| ≤ (n:ℝ)^2 := by
  filter_upwards [h.slope.abs.eventually (gt_mem_nhds (show |α| < |α|+1 by linarith)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (|α|+1))]
    with n h1 h2
  have hn : |α|+1 < (n:ℝ) := h2
  have hn' : (0:ℝ) < n := by linarith [abs_nonneg α]
  have hb : |(round (y n):ℝ) / n| < (n:ℝ) := lt_trans h1 hn
  rw [abs_div, abs_of_pos hn', div_lt_iff₀ hn', ← sq] at hb
  exact hb.le

end OddZeta.Approx
end

/-! ## The quadratic monomials escape every rational hyperplane (§6) -/

noncomputable section
namespace OddZeta.Approx

open Filter Finset Curve

open Topology

/-- Coordinates of total degree at most two. -/
def quad (n : ℕ) (m : ℤ) : Fin 6 → ℤ := ![1, n, m, (n:ℤ)^2, n*m, m^2]

/-- No leading binary quadratic can vanish at a transcendental slope. -/
theorem quad_coeffs {α : ℝ} (hα : Transcendental ℚ α) {a b c : ℚ}
    (he : (a:ℝ) + b * α + c * α^2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have h := Asym.independent_powers (k := fun i : Fin 3 => i.val)
    (fun _ _ e => Fin.ext e) (q := fun _ => 1) (fun _ => one_ne_zero) hα
  have hz : ∀ i, ![a,b,c] i = 0 := by
    refine Fintype.linearIndependent_iff.mp h ![a,b,c] ?_
    simpa [Fin.sum_univ_succ, Rat.smul_def, add_assoc] using he
  exact ⟨hz 0, hz 1, hz 2⟩

/-- The elementary homogeneous-part argument, without any restriction on the
intercept or the rate at which the slope is approached. -/
theorem quad_escape {α : ℝ} (hα : Transcendental ℚ α) {m : ℕ → ℤ}
    (hm : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 α)) :
    Escapes (fun n => quad n (m n)) := by
  intro a ha
  have ht (b : ℚ) : Tendsto (fun n : ℕ => (b:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => (a 0:ℝ)/n + a 1 + a 2 * ((m n:ℝ)/n))
      atTop (𝓝 ((a 1:ℝ) + a 2*α)) := by
    simpa only [zero_add] using ((ht (a 0)).add_const (a 1:ℝ)).add (hm.const_mul (a 2:ℝ))
  have hh : Tendsto (fun n : ℕ => ((a 0:ℝ)/n + a 1 + a 2 * ((m n:ℝ)/n)) / n +
      a 3 + a 4 * ((m n:ℝ)/n) + a 5 * ((m n:ℝ)/n)^2) atTop
      (𝓝 ((a 3:ℝ) + a 4*α + a 5*α^2)) := by
    simpa only [zero_add] using (((hl.div_atTop tendsto_natCast_atTop_atTop).add_const
      (a 3:ℝ)).add (hm.const_mul (a 4:ℝ))).add ((hm.pow 2).const_mul (a 5:ℝ))
  by_cases hc : (a 3:ℝ) + a 4*α + a 5*α^2 = 0
  · obtain ⟨h3,h4,h5⟩ := quad_coeffs hα hc
    by_cases hb : (a 1:ℝ) + a 2*α = 0
    · obtain ⟨h1,h2,_⟩ := quad_coeffs hα (c := 0) (a := a 1) (b := a 2) (by simpa using hb)
      have h0 : a 0 ≠ 0 := by
        intro e
        apply ha
        funext i
        fin_cases i <;> first | exact e | exact h1 | exact h2 | exact h3 | exact h4 | exact h5
      exact .of_forall (fun n => by simp [quad, Fin.sum_univ_succ, h1, h2, h3, h4, h5, h0])
    filter_upwards [hl.eventually_ne hb, eventually_gt_atTop (0:ℕ)] with n hn hp
    intro e
    simp [quad, Fin.sum_univ_succ, h3, h4, h5] at e
    have hp' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    apply hn
    field_simp
    linarith only [e]
  filter_upwards [hh.eventually_ne hc, eventually_gt_atTop (0:ℕ)] with n hn hp
  intro e
  simp [quad, Fin.sum_univ_succ] at e
  have hp' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  apply hn
  field_simp
  linarith only [e]

/-- The chosen quadratic vector has fourth-power height as a crude upper bound. -/
theorem quad_height {n : ℕ} {m : ℤ} (hn : 1 ≤ (n:ℝ)) (hm : |(m:ℝ)| ≤ (n:ℝ)^2) :
    quad n m ≠ 0 ∧ ‖quad n m‖ ≤ (n:ℝ)^4 := by
  constructor
  · intro h
    have := congrFun h 0
    simp [quad] at this
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  have h1 : (n:ℝ) ≤ (n:ℝ)^2 := le_self_pow₀ hn (by decide)
  have h2 : (n:ℝ)^2 ≤ (n:ℝ)^4 := pow_le_pow_right₀ hn (by decide)
  intro i
  fin_cases i <;> simp [quad, Int.norm_eq_abs]
  · exact one_le_pow₀ hn
  · exact h1.trans h2
  · exact hm.trans h2
  · exact h2
  · calc
      _ ≤ (n:ℝ)^2 * (n:ℝ)^2 := mul_le_mul h1 hm (abs_nonneg _) (by positivity)
      _ = _ := by ring
  · calc
      _ = |(m:ℝ)|^2 := (sq_abs _).symm
      _ ≤ ((n:ℝ)^2)^2 := pow_le_pow_left₀ (abs_nonneg _) hm 2
      _ = (n:ℝ)^4 := by ring

end OddZeta.Approx
end

/-! ## Six independent forms for a phase with a second correction (§6) -/

noncomputable section
namespace OddZeta.Approx

open Filter Finset Curve

/-- Lower triangular change of coordinates corresponding to the translation of
the second variable, followed by removal of the constant correction. -/
def quadMatrix (a b c : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  !![1,   0,     0,   0,  0, 0;
     0,   1,     0,   0,  0, 0;
    -b,  -a,     1,   0,  0, 0;
     0,   0,     0,   1,  0, 0;
    -c,  -b,     0,  -a,  1, 0;
     b^2, 2*a*b, -2*b, a^2, -2*a, 1]

/-- The coefficient matrix has diagonal entries one. -/
theorem quad_independent (a b c : ℂ) : LinearIndependent ℂ (quadMatrix a b c).row := by
  apply Matrix.linearIndependent_rows_of_det_ne_zero
  have ht : (quadMatrix a b c).IsLowerTriangular := by
    intro i j h
    change i < j at h
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (by revert h; decide)
  refine ht.det_ne_zero_iff.mpr fun i => ?_
  fin_cases i <;> exact one_ne_zero

/-- Period coefficients are preserved by this matrix construction. -/
theorem quad_mem {a b c : ℂ} (ha : a ∈ curvePeriodField) (hb : b ∈ curvePeriodField)
    (hc : c ∈ curvePeriodField) : ∀ i j, quadMatrix a b c i j ∈ curvePeriodField := by
  have h2 : (2 : ℂ) ∈ curvePeriodField := by
    simp
  have hm {x y : ℂ} (h : x ∈ curvePeriodField) (k : y ∈ curvePeriodField) := curvePeriodField.mul_mem h k
  have hn {x : ℂ} (h : x ∈ curvePeriodField) := curvePeriodField.neg_mem h
  have hp (z : ℂ) (h : z ∈ curvePeriodField) := curvePeriodField.pow_mem h 2
  intro i j
  fin_cases i <;> fin_cases j <;> first
    | exact curvePeriodField.zero_mem
    | exact curvePeriodField.one_mem
    | exact hn ha
    | exact hn hb
    | exact hn hc
    | exact hp a ha
    | exact hp b hb
    | exact hm (hm h2 ha) hb
    | exact hm (hn h2) ha
    | exact hm (hn h2) hb

/-- The archimedean product balances exactly. -/
theorem quad_product (α β γ : ℝ) (n : ℕ) (m : ℤ) :
    (∏ i, ‖(quadMatrix α β γ).mulVec (fun j => quad n m j) i‖) =
      |(n:ℝ) * (m - (α*n+β))|^3 * |(n:ℝ) * (m - (α*n+β)) - γ| := by
  let L := (m:ℝ) - (α*n+β)
  have hid : (quadMatrix α β γ).mulVec (fun j => quad n m j) =
      (fun i => ((![1, (n:ℝ), L, (n:ℝ)^2, (n:ℝ)*L-γ, L^2] i : ℝ):ℂ)) := by
    funext i
    fin_cases i <;> simp [L, quad, quadMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring
  rw [hid]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Complex.norm_real, Real.norm_eq_abs, abs_one, abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    abs_pow, abs_mul, L]
  ring

end OddZeta.Approx
end

/-! ## Avoiding integers at the scale of the inverse-linear term (§6) -/

noncomputable section
namespace OddZeta.Approx

open Filter Finset Curve

variable {y : ℕ → ℝ} {α β γ : ℝ}

/-- When comparing two arguments of the same affine form, the discrepancy
between the scaled values is exactly the scaled distance to the nearest integer. -/
theorem scaled_difference (z t : ℝ) {n : ℕ} :
    |(n:ℝ) * (round z - t) - n * (z - t)| = n * distZ z := by
  rw [show (n:ℝ) * (round z - t) - n * (z - t) =
    n * ((round z:ℝ) - z) by ring, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
    abs_sub_comm, distZ]

/-- The six forms preclude cancellation at every positive power saving. -/
theorem quadratic_scaled (C : CoordinateSubspace) (hy : Expansion y α β γ)
    (hα : Transcendental ℚ α) (ha : (α:ℂ) ∈ curvePeriodField)
    (hb : (β:ℂ) ∈ curvePeriodField) (hc : (γ:ℂ) ∈ curvePeriodField)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-ε) < n * distZ (y n) := by
  let m := fun n => round (y n)
  have hesc : Escapes (fun n => quad n (m n)) := quad_escape hα hy.slope
  have hheight : ∀ᶠ n : ℕ in atTop,
      quad n (m n) ≠ 0 ∧ ‖quad n (m n)‖ ≤ (n:ℝ)^4 := by
    filter_upwards [hy.height, eventually_ge_atTop (1:ℕ)] with n hm hn
    exact quad_height (by exact_mod_cast hn) hm
  obtain ⟨τ,hτ,ht⟩ := hy
  let δ := min ε τ
  have hδ : 0 < δ := lt_min hε hτ
  have hl := hesc.arch C (by decide) _ (quad_independent α β γ)
    (quad_mem ha hb hc) 4 (by decide) hheight (δ/2) (by positivity)
  filter_upwards [hl, ht, absorb (2*(2+|γ|)^3) (δ/2) (by positivity),
    eventually_ge_atTop (1:ℕ)] with n hprod hr hg hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := zero_lt_one.trans_le hn1
  by_contra! hsmall
  let A := (n:ℝ) * (m n - (α*n + β))
  let B := (n:ℝ) * (y n - (α*n + β))
  have hd : |A - B| ≤ (n:ℝ)^(-δ) := by
    rw [show |A - B| = (n:ℝ)*distZ (y n) from scaled_difference _ _]
    exact hsmall.trans (Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (min_le_left _ _)))
  have he : |A - γ| ≤ 2*(n:ℝ)^(-δ) := by
    rw [two_mul]
    exact (abs_sub_le A B γ).trans (add_le_add hd (hr.trans
      (Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (min_le_right _ _)))))
  have hA : |A| ≤ 2+|γ| := by
    apply sub_le_iff_le_add.mp
    exact (abs_sub_abs_le_abs_sub A γ).trans (he.trans (by
      apply mul_le_of_le_one_right (by norm_num)
      exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (neg_nonpos.mpr hδ.le)))
  rw [quad_product] at hprod
  change (n:ℝ)^(-(δ/2)) < |A|^3 * |A-γ| at hprod
  apply hprod.not_ge
  calc
    _ ≤ (2+|γ|)^3 * (2*(n:ℝ)^(-δ)) := by gcongr
    _ = 2*(2+|γ|)^3 * (n:ℝ)^(-δ) := by ring
    _ ≤ (n:ℝ)^(δ/2) * (n:ℝ)^(-δ) := by gcongr
    _ = _ := by rw [← Real.rpow_add hn', show δ/2 + -δ = -(δ/2) by ring]

/-- The inverse-linear lemma, in the original normalization. -/
theorem quadratic (C : CoordinateSubspace) (hy : Expansion y α β γ)
    (hα : Transcendental ℚ α) (ha : (α:ℂ) ∈ curvePeriodField)
    (hb : (β:ℂ) ∈ curvePeriodField) (hc : (γ:ℂ) ∈ curvePeriodField)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-1-ε) < distZ (y n) := by
  filter_upwards [quadratic_scaled C hy hα ha hb hc hε, eventually_gt_atTop (0:ℕ)]
    with n he hn
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [show -1-ε = -ε-1 by ring, Real.rpow_sub_one hp.ne', div_lt_iff₀ hp, mul_comm]
  exact he

end OddZeta.Approx
end

/-! ## Curve-period data for the actual polynomial-division phases (§6) -/

noncomputable section
namespace OddZeta.Approx

open Filter Finset Curve

open Asym Polynomial Kernel

/-- Assumptions of the inverse-linear lemma for one sequence. -/
structure PhaseData (y : ℕ → ℝ) (α β γ : ℝ) : Prop where
  /-- The slope is transcendental. -/
  trans : Transcendental ℚ α
  /-- Membership of the slope. -/
  slope : (α:ℂ) ∈ curvePeriodField
  /-- Membership of the intercept. -/
  intercept : (β:ℂ) ∈ curvePeriodField
  /-- Membership of the reciprocal term. -/
  correction : (γ:ℂ) ∈ curvePeriodField
  /-- A power saving after the reciprocal term. -/
  expansion : Expansion y α β γ

variable {y : ℕ → ℝ} {α β γ θ : ℝ}

/-- Translation by any real curve period is permitted. -/
theorem PhaseData.shift (h : PhaseData y α β γ) (ht : (θ:ℂ) ∈ curvePeriodField) :
    PhaseData (fun n => y n - θ) α (β - θ) γ := by
  refine ⟨h.trans, h.slope, ?_, h.correction, ?_⟩
  · rw [Complex.ofReal_sub]
    exact curvePeriodField.sub_mem h.intercept ht
  obtain ⟨δ,hd,he⟩ := h.expansion
  refine ⟨δ,hd,he.mono fun n hn => ?_⟩
  rwa [show y n - θ - (α*n + (β-θ)) = y n - (α*n+β) by ring]

/-- The logarithmic center lies in the curve-period field. -/
theorem center_mem : (Asym.center:ℂ) ∈ curvePeriodField := by
  have ht : (Real.log 2 : ℂ) ∈ curvePeriodField := by
    simpa using log_mem (by decide : 0 < 2)
  rw [Asym.center, Complex.ofReal_mul, Complex.ofReal_ofNat]
  exact curvePeriodField.mul_mem (by simp) ht

/-- Evaluation of any rational polynomial at the logarithmic center stays in the field. -/
theorem poly_mem (P : ℚ[X]) : ((aeval Asym.center P : ℝ) : ℂ) ∈ curvePeriodField := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Complex.ofReal_add]
    exact curvePeriodField.add_mem hp hq
  | monomial n r =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X,
      Complex.ofReal_mul, Complex.ofReal_pow]
    have hr : (↑(algebraMap ℚ ℝ r) : ℂ) = (r:ℂ) := by
      change (↑(r:ℝ) : ℂ) = _
      push_cast
      rfl
    rw [hr]
    exact curvePeriodField.mul_mem (SubfieldClass.ratCast_mem curvePeriodField _)
      (pow_mem center_mem n)

/-- The three actual coefficients, with no hypotheses. -/
theorem grid_mem (k : ℕ) : (kappa k : ℂ) ∈ curvePeriodField ∧
    (Asym.lambda k : ℂ) ∈ curvePeriodField ∧ (rho k : ℂ) ∈ curvePeriodField := by
  obtain ⟨h1,h2,h3⟩ := eval_polys k
  rw [← h1, ← h2, ← h3]
  exact ⟨poly_mem _,poly_mem _,poly_mem _⟩

/-- Main-grid data, using only transcendence of the real logarithm of two. -/
theorem grid_data (ht : Transcendental ℚ (Real.log 2)) {k : ℕ} (hk : 0 < k) :
    PhaseData (gridPhase k 0) (kappa k) (Asym.lambda k) (rho k) :=
  ⟨slope_transcendental ht hk, (grid_mem k).1, (grid_mem k).2.1, (grid_mem k).2.2,
    .of_err (phase_expansion hk)⟩

/-- Pointwise lower bound under the coordinate hypothesis. -/
theorem PhaseData.lower (h : PhaseData y α β γ) (C : CoordinateSubspace)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-1-ε) < distZ (y n) :=
  quadratic C h.expansion h.trans h.slope h.intercept h.correction hε

/-- A convenient integral exponent for the pair of adjacent rows. -/
theorem PhaseData.square (h : PhaseData y α β γ) (C : CoordinateSubspace) :
    ∀ᶠ n : ℕ in atTop, 1/(n:ℝ)^2 ≤ distZ (y n) := by
  filter_upwards [h.lower C one_pos] with n hn
  rw [show -(1:ℝ)-1 = -((2:ℕ):ℝ) by norm_num, Real.rpow_neg (Nat.cast_nonneg _),
    Real.rpow_natCast, ← one_div] at hn
  exact hn.le

end OddZeta.Approx
end

/-! ## Application to every pair of corrected adjacent rows (§5–6) -/

noncomputable section
namespace OddZeta.Approx

open Filter Finset Curve

open Asym Kernel Kernel.Den

/-- The phase at the next starting point has slope exactly one sixteenth
of the original slope. Its other two coefficients are curve periods as well. -/
theorem translated_data (ht : Transcendental ℚ (Real.log 2)) :
    PhaseData (phase7 1) (kappa 4/16) translatedB translatedC := by
  obtain ⟨h1,h2,h3⟩ := grid_mem 4
  refine ⟨?_, ?_, ?_, ?_, .of_err translated_expansion⟩
  · have h := (slope_transcendental ht (by decide : 0 < 4))
    intro e
    apply h
    have hv := e.smul (16:ℚ)
    rw [Rat.smul_def, Rat.cast_ofNat, show (16:ℝ) * (kappa 4/16) = kappa 4 by ring] at hv
    exact hv
  · push_cast
    exact curvePeriodField.div_mem h1 (by simp)
  · unfold translatedB
    push_cast
    exact curvePeriodField.sub_mem h2 (curvePeriodField.div_mem
      (curvePeriodField.add_mem (curvePeriodField.mul_mem (by simp) (pow_mem center_mem 3))
        (curvePeriodField.mul_mem (by simp) (pow_mem center_mem 2))) (by simp))
  · unfold translatedC
    push_cast
    exact curvePeriodField.sub_mem h3 (curvePeriodField.div_mem
      (curvePeriodField.add_mem (curvePeriodField.add_mem
        (curvePeriodField.add_mem (curvePeriodField.mul_mem (by simp) (pow_mem center_mem 3))
          (curvePeriodField.mul_mem (by simp) (pow_mem center_mem 2)))
        (curvePeriodField.mul_mem (by simp) center_mem)) (by simp)) (by simp))

/-- Under the coordinate hypothesis the primitive gap is uniform in the corrections
for all sufficiently large indices. The real log input is independent of (F). -/
theorem primitive_eventual (C : CoordinateSubspace) (ht : Transcendental ℚ (Real.log 2))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i j : ℤ,
      Real.exp ((primitiveRate-ε)*n) ≤ max (defect n 0 i) (defect n 1 j) := by
  apply gap_eventual _ hε
  intro e he
  interval_cases e
  · exact (grid_data ht (by decide : 0 < 4)).square C
  · exact (translated_data ht).square C

end OddZeta.Approx
end

/-! ## The affine vector and its rational escape (§6) -/

noncomputable section
namespace OddZeta.Approx

open Filter Finset Curve

open Topology

variable {ι : Type}

/-- Coordinates ordered as the constant one, the index, then the nearest integers. -/
def affine (n : ℕ) (m : ι → ℤ) : Option (Option ι) → ℤ :=
  fun j => j.elim 1 (fun i => i.elim (n : ℤ) m)

/-- The direction of the nonconstant coordinates. -/
def direction (α : ι → ℝ) : Option ι → ℝ := fun j => j.elim 1 α

variable [Fintype ι] {y : ι → ℕ → ℝ} {α β γ : ι → ℝ}

/-- Independence of the limiting slopes rules out every nonconstant rational
relation on all sufficiently large rows. -/
theorem affine_escape (h : ∀ i, PhaseData (y i) (α i) (β i) (γ i))
    (hi : LinearIndependent ℚ (fun j : Option ι => j.elim 1 α)) :
    Escapes (fun n => affine n (fun i => round (y i n))) := by
  intro a ha
  let x := fun n => affine n (fun i => round (y i n))
  have hd (j : Option ι) :
      Tendsto (fun n : ℕ => (x n (some j) : ℝ)/n) atTop (𝓝 (direction α j)) := by
    cases j with
    | none =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      simp [x, affine, direction, hn.ne']
    | some i => exact (h i).expansion.slope
  by_cases h0 : (∑ j, (a (some j):ℝ) * direction α j) = 0
  · have hz : ∀ j, a (some j) = 0 := by
      apply Fintype.linearIndependent_iff.mp hi (fun j => a (some j))
      simpa only [direction, Rat.smul_def] using h0
    have hn : a none ≠ 0 := by
      intro he
      apply ha
      ext j
      cases j
      · exact he
      · exact hz _
    exact .of_forall (fun n => by simp [Fintype.sum_option, hz, affine, hn])
  have ht : Tendsto (fun n : ℕ => (a none : ℝ)/n +
      ∑ j, (a (some j):ℝ) * ((x n (some j):ℝ)/n)) atTop
      (𝓝 (∑ j, (a (some j):ℝ) * direction α j)) := by
    have h1 : Tendsto (fun n : ℕ => (a none : ℝ)/n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [zero_add] using h1.add
      (tendsto_finsetSum univ (fun j _ => (hd j).const_mul (a (some j):ℝ)))
  filter_upwards [ht.eventually_ne h0] with n hn
  intro he
  apply hn
  change (∑ j, (a j:ℝ) * (x n j:ℝ)) = 0 at he
  rw [Fintype.sum_option, show x n none = 1 from rfl, Int.cast_one, mul_one] at he
  simp only [← mul_div_assoc, ← Finset.sum_div, ← add_div, he, zero_div]

/-- All affine coordinates have at most quadratic height, uniformly over the
finite family of slopes. -/
theorem affine_height (h : ∀ i, PhaseData (y i) (α i) (β i) (γ i)) :
    ∀ᶠ n : ℕ in atTop, affine n (fun i => round (y i n)) ≠ 0 ∧
      ‖affine n (fun i => round (y i n))‖ ≤ (n:ℝ)^2 := by
  have hh : ∀ᶠ n : ℕ in atTop, ∀ i, |(round (y i n) : ℝ)| ≤ (n:ℝ)^2 :=
    eventually_all.mpr (fun i => (h i).expansion.height)
  filter_upwards [hh, eventually_ge_atTop (1:ℕ)] with n hn hn1
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn1
  constructor
  · intro e
    have he := congrFun e none
    simp [affine] at he
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  rintro (_ | (_ | i))
  · simpa [affine] using (one_le_pow₀ h1 : 1 ≤ (n:ℝ)^2)
  · simpa [affine, Int.norm_eq_abs] using le_self_pow₀ h1 (by decide : (2:ℕ) ≠ 0)
  · exact (Int.norm_eq_abs _).trans_le (hn i)

end OddZeta.Approx
end

/-! ## The affine forms and the finite factors (§6) -/

noncomputable section
namespace OddZeta.Approx

open Filter Finset Curve

variable {ι : Type} [DecidableEq ι]

/-- The first two rows are unchanged, and each remaining row records a deviation
from the corresponding affine function of the index. -/
def affineMatrix (α β : ι → ℝ) : Matrix (Option (Option ι)) (Option (Option ι)) ℂ :=
  Matrix.of fun i j => match i with
  | none => j.elim 1 (fun _ => 0)
  | some none => j.elim 0 (fun k => k.elim 1 (fun _ => 0))
  | some (some k) => j.elim (-(β k : ℂ))
      (fun l => l.elim (-(α k : ℂ)) (fun t => if k = t then 1 else 0))

/-- Affine transformations use only coefficients of the periods in question. -/
theorem affine_mem {α β : ι → ℝ} (ha : ∀ i, (α i : ℂ) ∈ curvePeriodField)
    (hb : ∀ i, (β i : ℂ) ∈ curvePeriodField) :
    ∀ i j, affineMatrix α β i j ∈ curvePeriodField := by
  rintro (_ | (_ | i)) (_ | (_ | j)) <;> simp [affineMatrix, ha, hb]
  split <;> simp

variable [Fintype ι]

/-- Independence follows by first reading each of the last coordinates. -/
theorem affine_independent (α β : ι → ℝ) : LinearIndependent ℂ (affineMatrix α β).row := by
  apply Fintype.linearIndependent_iff.mpr
  intro a he
  have hz (j : ι) : a (some (some j)) = 0 := by
    have hh := congrFun he (some (some j))
    simpa [Fintype.sum_option, affineMatrix, Finset.sum_apply, smul_eq_mul] using hh
  rintro (_ | (_ | i))
  · have hh := congrFun he none
    simpa [Fintype.sum_option, affineMatrix, Finset.sum_apply, smul_eq_mul, hz] using hh
  · have hh := congrFun he (some none)
    simpa [Fintype.sum_option, affineMatrix, Finset.sum_apply, smul_eq_mul, hz] using hh
  · exact hz i

/-- Evaluation of the real-place product. -/
theorem affine_product (α β : ι → ℝ) (n : ℕ) (m : ι → ℤ) :
    (∏ i, ‖(affineMatrix α β).mulVec (fun j => affine n m j) i‖) =
      (n:ℝ) * ∏ i, |(m i:ℝ) - (α i*n + β i)| := by
  have hid : (affineMatrix α β).mulVec (fun j => affine n m j) =
      (fun i : Option (Option ι) => ((i.elim 1
        (fun j => j.elim n (fun k => (m k:ℝ) - (α k*n + β k))) : ℝ):ℂ)) := by
    funext j
    rcases j with (_ | (_ | i)) <;>
      simp [affine, affineMatrix, Matrix.mulVec, dotProduct, Fintype.sum_option]
    ring
  rw [hid]
  simp [Fintype.prod_option, Complex.norm_real, Real.norm_eq_abs]

/-- Primality for the local norms. -/
local instance primeFactFinite (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩

omit [DecidableEq ι] in
/-- All finite-place factors are at most one. Keep the full factor of the row index. -/
theorem affine_local (S : Finset Nat.Primes) {n : ℕ} (hn : n ≠ 0) (m : ι → ℤ) :
    (∏ p : S, ∏ i, ‖(affine n m i : ℚ_[p.val.val])‖) ≤ (sPart S n : ℝ)⁻¹ := by
  have hloc := local_product S (n := (n:ℤ)) (by exact_mod_cast hn)
  rw [Int.natAbs_natCast] at hloc
  rw [← hloc]
  apply Finset.prod_le_prod₀ (fun _ _ => prod_nonneg (fun _ _ => norm_nonneg _))
  intro p _
  simp only [Fintype.prod_option, affine, Option.elim_none, Option.elim_some,
    Int.cast_one, norm_one, one_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (prod_le_one₀
    (fun _ _ => norm_nonneg _) (fun _ _ => Padic.norm_int_le_one _))

end OddZeta.Approx
end

/-! ## Lower bound for the affine product with finite places (§6) -/

noncomputable section
namespace OddZeta.Approx

open Filter Finset Curve

/-- Finite-place product lower bound for the affine errors. -/
theorem affine_bound {ι : Type} [Fintype ι] (C : CoordinateSubspace) (y : ι → ℕ → ℝ)
    {α β γ : ι → ℝ} (h : ∀ i, PhaseData (y i) (α i) (β i) (γ i))
    (hi : LinearIndependent ℚ (fun j : Option ι => j.elim 1 α))
    (S : Finset Nat.Primes) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-ε) <
      ((n:ℝ) / sPart S n) * ∏ i, |(round (y i n) : ℝ) - (α i*n + β i)| := by
  classical
  have hd : 2 ≤ Fintype.card (Option (Option ι)) := by
    simp only [Fintype.card_option]
    omega
  have h0 := (affine_escape h hi).product C hd S (affineMatrix α β)
    (affine_independent _ _) (affine_mem (fun i => (h i).slope) (fun i => (h i).intercept))
    2 (by decide) (affine_height h) ε hε
  filter_upwards [h0, eventually_gt_atTop (0:ℕ)] with n hn hpos
  rw [affine_product] at hn
  exact hn.trans_le ((mul_le_mul_of_nonneg_left (affine_local S hpos.ne' _)
    (mul_nonneg (Nat.cast_nonneg _) (prod_nonneg (fun _ _ => abs_nonneg _)))).trans_eq (by
      rw [div_eq_mul_inv, mul_right_comm]))

/-- The affine errors can be charged to the actual errors with an arbitrarily
small loss in the exponent. -/
theorem PhaseData.charge {y : ℕ → ℝ} {α β γ : ℝ} (h : PhaseData y α β γ)
    (C : CoordinateSubspace) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, |(round (y n) : ℝ) - (α*n + β)| ≤ (n:ℝ)^η * distZ (y n) := by
  have hl := quadratic_scaled C h.expansion h.trans h.slope h.intercept h.correction
    (half_pos hη)
  filter_upwards [hl, h.expansion.bound, absorb (2+|γ|) (η/2) (half_pos hη),
    eventually_ge_atTop (1:ℕ)] with n hn hb hc hn1
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hn' := zero_lt_one.trans_le h1
  let d := (n:ℝ) * distZ (y n)
  let a := (n:ℝ)^(η/2)
  have hd : 0 ≤ d := mul_nonneg hn'.le (distZ_bounds _).1
  have had : 1 ≤ a*d := by
    rw [Real.rpow_neg hn'.le] at hn
    rw [mul_comm]
    exact (inv_le_iff_one_le_mul₀ (by unfold a; positivity)).mp hn.le
  have ha : 1 ≤ a := Real.one_le_rpow h1 (half_pos hη).le
  apply le_of_mul_le_mul_left _ hn'
  calc
    _ = |(n:ℝ) * ((round (y n) : ℝ) - (α*n + β))| := by rw [abs_mul, abs_of_pos hn']
    _ ≤ d + (1+|γ|) := by
      apply sub_le_iff_le_add.mp
      apply le_trans _ (show |(n:ℝ)*((round (y n):ℝ) - (α*n+β))| -
          |(n:ℝ)*(y n - (α*n+β))| ≤ d by
        rw [show d = _ from (scaled_difference (y n) (α*n+β) (n := n)).symm]
        exact abs_sub_abs_le_abs_sub _ _)
      linarith only [hb]
    _ ≤ a*d + (1+|γ|)*(a*d) :=
      add_le_add (le_mul_of_one_le_left hd ha)
        (le_mul_of_one_le_right (by positivity) had)
    _ = (2+|γ|)*(a*d) := by ring
    _ ≤ a*(a*d) := mul_le_mul_of_nonneg_right hc.le (by linarith only [had])
    _ = _ := by
      have he : (n:ℝ)^η = a*a := by
        unfold a
        rw [← Real.rpow_add hn', add_halves]
      rw [he]
      unfold d
      ring

end OddZeta.Approx
end

/-! ## The inverse-linear product estimate with arbitrary finite places (§6) -/

noncomputable section
namespace OddZeta.Approx

open Filter Finset Curve

/-- Product estimate with the exact prime-to-S part of the row index. -/
theorem product {ι : Type} [Fintype ι] (C : CoordinateSubspace) (y : ι → ℕ → ℝ)
    {α β γ : ι → ℝ} (h : ∀ i, PhaseData (y i) (α i) (β i) (γ i))
    (hi : LinearIndependent ℚ (fun j : Option ι => j.elim 1 α))
    (S : Finset Nat.Primes) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-ε) / ((n : ℝ) / sPart S n) < ∏ i, distZ (y i n) := by
  let η : ℝ := ε / (Fintype.card ι + (1:ℝ))
  have hη : 0 < η := by unfold η; positivity
  have hc : ∀ᶠ n : ℕ in atTop, ∀ i, |(round (y i n):ℝ) - (α i*n + β i)| ≤
      (n:ℝ)^η * distZ (y i n) := eventually_all.mpr (fun i => (h i).charge C hη)
  filter_upwards [affine_bound C y h hi S η hη, hc, eventually_gt_atTop (0:ℕ)]
    with n ha hb hn
  have pp : (0:ℝ) < sPart S n := by exact_mod_cast sPart_pos S n
  have pn : (0:ℝ) < n := by exact_mod_cast hn
  have hp := Finset.prod_le_prod₀ (s := univ)
    (fun i _ => abs_nonneg ((round (y i n):ℝ) - (α i*n + β i))) (fun i _ => hb i)
  rw [prod_mul_distrib, prod_const, card_univ] at hp
  have hp' := ha.trans_le (mul_le_mul_of_nonneg_left hp (by positivity))
  rw [div_lt_iff₀ (by positivity : 0 < (n:ℝ) / sPart S n)]
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ ((n:ℝ)^η)^Fintype.card ι)
  have he : η * (Fintype.card ι:ℝ) + -ε = -η := by
    unfold η
    field_simp
    ring
  rw [← Real.rpow_mul_natCast pn.le, ← Real.rpow_add pn, he]
  refine hp'.trans_eq ?_
  rw [← Real.rpow_mul_natCast pn.le]
  ring

/-- The concrete shifted product estimate for arbitrary distinct orders. -/
theorem grid_product {ι : Type} [Fintype ι] (C : CoordinateSubspace)
    (ht : Transcendental ℚ (Real.log 2)) {k : ι → ℕ} (hi : Function.Injective k)
    (hk : ∀ i, 0 < k i) {θ : ι → ℝ} (hθ : ∀ i, (θ i : ℂ) ∈ curvePeriodField)
    (S : Finset Nat.Primes) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-ε) / ((n:ℝ) / sPart S n) <
      ∏ i, distZ (Kernel.gridPhase (k i) 0 n - θ i) :=
  product C _ (fun i => (grid_data ht (hk i)).shift (hθ i))
    (Asym.slopes_independent hi hk ht) S ε hε

end OddZeta.Approx
end

/-! ## Rational predictors for the floor and the nearest integer (§6) -/

noncomputable section
namespace OddZeta.Approx

open Filter Finset Curve

open Polynomial Asym Kernel

/-- A three-term prediction in the rational field. -/
def predictor (k n : ℕ) : ℚ :=
  aeval (rationalCenter n) (kPoly k) * n +
    aeval (rationalCenter n) (lPoly k) + aeval (rationalCenter n) (rPoly k) / n

/-- The exact real expression of the computable predictor. -/
theorem predictor_eval (k n : ℕ) : (predictor k n : ℝ) =
    aeval (rationalCenter n : ℝ) (kPoly k) * n +
      aeval (rationalCenter n : ℝ) (lPoly k) +
      aeval (rationalCenter n : ℝ) (rPoly k) / n := by
  have he (p : ℚ[X]) : ((aeval (rationalCenter n) p : ℚ) : ℝ) =
      aeval (rationalCenter n : ℝ) p :=
    (aeval_algebraMap_apply ℝ (rationalCenter n) p).symm
  unfold predictor
  push_cast
  rw [he, he, he]

/-- The predictor retains the full three-term expansion, in every order. -/
theorem predictor_error (k : ℕ) :
    Err 2 (fun n => (predictor k n:ℝ) - (kappa k*n + Asym.lambda k + rho k/n)) := by
  refine ((((poly_error 3 (kPoly k)).mul_n).plus (poly_error 2 (lPoly k))).plus
    ((poly_error 1 (rPoly k)).times (Err.basic 1))).eq ?_
  intro n _
  rw [predictor_eval, (eval_polys k).1, (eval_polys k).2.1, (eval_polys k).2.2, eps]
  ring

/-- The predictor is within order n to the power minus two of the actual grid phase. -/
theorem grid_residual {k : ℕ} (hk : 0 < k) :
    Err 2 (fun n => gridPhase k 0 n - (predictor k n:ℝ)) := by
  refine ((phase_expansion hk).minus (predictor_error k)).eq ?_
  intro n _
  ring

/-- A perturbation smaller than the distance to the nearest integer leaves the
floor unchanged. -/
theorem same_floor {x y : ℝ} (h : |x-y| < distZ x) : ⌊x⌋ = ⌊y⌋ := by
  have h0 := distZ_le x ⌊x⌋
  have h1 := distZ_le x (⌊x⌋+1)
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))] at h0
  rw [Int.cast_add, Int.cast_one, abs_of_neg (sub_neg.mpr (Int.lt_floor_add_one x))] at h1
  rw [eq_comm, Int.floor_eq_iff]
  constructor <;> linarith [abs_lt.mp h]

/-- The error of order two is strictly below the lower bound with exponent 3/2. -/
theorem below_threshold {x y : ℕ → ℝ} (h : Err 2 (fun n => x n - y n)) :
    ∀ᶠ n : ℕ in atTop, |x n - y n| < (n:ℝ)^(-1-1/2 : ℝ) := by
  obtain ⟨c, hc⟩ := Asymptotics.IsBigO.bound h
  filter_upwards [hc, absorb c (1/2) (by norm_num), eventually_gt_atTop (0:ℕ)] with n hn ha hp
  have hp' : (0:ℝ) < n := by exact_mod_cast hp
  simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (eps n))] at hn
  apply lt_of_le_of_lt hn
  rw [show -(1:ℝ)-1/2 = 1/2 + -((2:ℕ):ℝ) by norm_num,
    Real.rpow_add hp', Real.rpow_neg hp'.le, Real.rpow_natCast, eps, one_div, inv_pow]
  exact mul_lt_mul_of_pos_right ha (by positivity)

/-- Under (C), the rational three-term predictor gives the exact floor and nearest
integer for every sufficiently large row. -/
theorem exact_rounding (C : CoordinateSubspace) (ht : Transcendental ℚ (Real.log 2))
    {k : ℕ} (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ⌊gridPhase k 0 n⌋ = ⌊predictor k n⌋ ∧
      round (gridPhase k 0 n) = round (predictor k n) := by
  have hd := grid_data ht hk
  have hs : ((-(1/2):ℝ):ℂ) ∈ curvePeriodField := by
    push_cast
    exact curvePeriodField.neg_mem (curvePeriodField.div_mem (by simp) (by simp))
  have hhalf : (0:ℝ) < 1/2 := by norm_num
  filter_upwards [below_threshold (x := gridPhase k 0) (y := fun n => (predictor k n : ℝ))
    (grid_residual hk), hd.lower C hhalf, (hd.shift hs).lower C hhalf]
      with n hr ha hb
  constructor
  · rw [← Rat.floor_cast (α := ℝ)]
    exact same_floor (hr.trans ha)
  · rw [← Rat.round_cast (α := ℝ), round_eq, round_eq]
    apply same_floor
    rw [add_sub_add_right_eq_sub]
    rw [sub_neg_eq_add] at hb
    exact hr.trans hb

end OddZeta.Approx
end

/-! ## Uniform conclusions for the actual rows (§5–6) -/

noncomputable section
namespace OddZeta.Approx

open Filter Finset Curve

open Kernel Kernel.Den Asym

/-- An unconditional common set of density one for all corrected pairs. -/
theorem density_one :
    Tendsto (fun N : ℕ => (bothCount (phase7 0) (phase7 1) N : ℝ) / N)
      atTop (nhds 1) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Safe (phase7 0) n → Safe (phase7 1) n →
      ∀ i j : ℤ, Real.exp ((primitiveRate-ε)*n) ≤ max (defect n 0 i) (defect n 1 j) :=
  primitive_density LogTwo.transcendental

/-- For all sufficiently large rows under (C), uniformly in the integer corrections. -/
theorem every_correction (C : CoordinateSubspace) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i j : ℤ,
      Real.exp ((primitiveRate-ε)*n) ≤ max (defect n 0 i) (defect n 1 j) :=
  primitive_eventual C LogTwo.transcendental hε

/-- Exact floor and nearest-integer recovery from a rational predictor under (C). -/
theorem rounding (C : CoordinateSubspace) {k : ℕ} (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ⌊gridPhase k 0 n⌋ = ⌊predictor k n⌋ ∧
      round (gridPhase k 0 n) = round (predictor k n) :=
  exact_rounding C LogTwo.transcendental hk

/-- The simultaneous product estimate for distinct orders s = k + 3. -/
theorem shifted_product {ι : Type} [Fintype ι] (C : CoordinateSubspace)
    {k : ι → ℕ} (hi : Function.Injective k) (hk : ∀ i, 0 < k i)
    {θ : ι → ℝ} (hθ : ∀ i, (θ i : ℂ) ∈ curvePeriodField)
    (S : Finset Nat.Primes) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-ε) / ((n:ℝ) / sPart S n) <
      ∏ i, distZ (gridPhase (k i) 0 n - θ i) :=
  grid_product C LogTwo.transcendental hi hk hθ S ε hε

end OddZeta.Approx
end

#lint+ docBlameThm
