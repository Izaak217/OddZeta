module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaMotionRotations
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEulerBasic · v3.0.0

The Euler integrals at nontrivial rotations and the positive
radical on the entire initial interval.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta.Euler

open Real Set MeasureTheory Filter Topology

variable {q : ℕ} {s t x y : ℝ} {ε z w : ℂ}


/-- Positive ordinate on the chosen real sheet. -/
def Y (q : ℕ) (x : ℝ) : ℝ := √(1-x^q)

/-- Nonidentity rotation, using the same label as in the orbit calculation. -/
def root (k : Slot q) : ℂ := Complex.exp (2*π*Complex.I/q) ^ index k

/-- Integrand for the compact coordinate of exponent a. -/
def first (a : Slot q) (x : ℝ) : ℝ := x^a.val / Y q x

/-- Incomplete beta period before the change of variables. -/
def I (a : Slot q) (s : ℝ) : ℝ := ∫ x in 0..s, first a x

/-- The two-residue form on the path. -/
def polar (k : Slot q) (t x : ℝ) : ℂ :=
  (Y q t:ℂ) / (((x:ℂ)-root k*t)*Y q x)

/-- The actual third-kind integral at the chosen rotation. -/
def J (k : Slot q) (s t : ℝ) : ℂ := ∫ x in 0..s, polar k t x

/-- The elementary real correction to log. -/
def correction (q : ℕ) (s : ℝ) : ℝ :=
  2/(q:ℝ)*Real.log (2/(1+Y q s))

/-- Single-variable term in the reciprocity law. -/
def L (q : ℕ) (s : ℝ) : ℝ := Real.log s + correction q s

/-- Positivity of the radicand, including at zero. -/
theorem rad_pos (hq : 0 < q) (hx : x ∈ Ico (0:ℝ) 1) : 0 < 1-x^q :=
  sub_pos.mpr (pow_lt_one₀ hx.1 hx.2 hq.ne')

/-- Positivity of the chosen branch. -/
theorem Y_pos (hq : 0 < q) (hx : x ∈ Ico (0:ℝ) 1) : 0 < Y q x :=
  sqrt_pos.mpr (rad_pos hq hx)

/-- The equation on this sheet. -/
theorem Y_sq (hq : 0 < q) (hx : x ∈ Ico (0:ℝ) 1) : Y q x ^ 2 = 1-x^q :=
  sq_sqrt (rad_pos hq hx).le

/-- The initial point has ordinate one. -/
theorem Y_zero (hq : 0 < q) : Y q 0 = 1 := by simp [Y,hq.ne']

/-- The real ordinate is continuous. -/
theorem Y_cont (q : ℕ) : Continuous (Y q) := by unfold Y; fun_prop

/-- Rate of the ordinate. -/
def rate (q : ℕ) (x : ℝ) : ℝ := -((q:ℝ)*x^(q-1))/(2*Y q x)

/-- Differentiability on the full half-open interval of interest. -/
theorem Y_deriv (hq : 0 < q) (hx : x ∈ Ico (0:ℝ) 1) :
    HasDerivAt (Y q) (rate q x) x := by
  have h := ((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id' x).pow q)).sqrt (rad_pos hq hx).ne'
  simpa [Y,rate] using! h

/-- Every rotation label forces a positive level. -/
theorem level_pos (k : Slot q) : 0 < q := (index_bounds k).1.trans (index_bounds k).2

/-- The nonidentity rotations have order dividing q. -/
theorem root_pow (k : Slot q) : root k ^ q = 1 := by
  rw [root,← pow_mul,mul_comm (index k) q,pow_mul,
    (Complex.isPrimitiveRoot_exp q (level_pos k).ne').pow_eq_one,one_pow]

/-- Each rotation is nonzero. -/
theorem root_ne_zero (k : Slot q) : root k ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)

/-- The finite index range excludes the identity. -/
theorem root_ne_one (k : Slot q) : root k ≠ 1 := by
  intro h
  exact (Nat.not_dvd_of_pos_of_lt (index_bounds k).1 (index_bounds k).2)
    ((Complex.isPrimitiveRoot_exp q (level_pos k).ne').dvd_of_pow_eq_one _ h)

/-- Opposite rotation is involutive. -/
theorem opposite_twice (k : Slot q) : opposite (opposite k) = k := by
  apply Fin.ext
  unfold opposite
  simp only
  omega

/-- The inverse rotation is represented by the opposite label. -/
theorem root_opposite (k : Slot q) : root (opposite k) = (root k)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [root,root,← pow_add,index_opposite]
  exact (Complex.isPrimitiveRoot_exp q (level_pos k).ne').pow_eq_one

/-- The entire initial segment is inside the nonsingular part of the sheet. -/
theorem interior (hs : s ∈ Ioo (0:ℝ) 1) (hx : x ∈ uIcc 0 s) :
    x ∈ Ico (0:ℝ) 1 := by
  rw [uIcc_of_le hs.1.le] at hx
  exact ⟨hx.1,hx.2.trans_lt hs.2⟩


end OddZeta.V3.Beta.Euler

#lint+ docBlameThm
