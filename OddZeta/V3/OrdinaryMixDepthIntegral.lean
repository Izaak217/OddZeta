module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixDepthField
public import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixDepthIntegral · v3.0.0

The double sum is the real iterated integral of the exact traversal
word. The removable endpoint in each logarithmic step is handled before
the interval integral is evaluated.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Depth

open Filter Finset Topology Lerch

open Binary MeasureTheory

/-- The two real forms, evaluated on the increasing real segment. -/
def kernel (b : Letter) (t : ℝ) : ℝ := if b then t⁻¹ else (1-t)⁻¹

/-- Recursion with the outermost integration at the head. -/
def outer : List Letter → ℝ → ℝ
  | [], _ => 1
  | b :: w, x => ∫ t in (0:ℝ)..x, kernel b t * outer w t

/-- Actual real iterated integral in traversal order. We only use words
beginning with F, so there is no tangential regularization. -/
def integral (w : List Letter) : ℝ → ℝ := outer w.reverse

/-- Appending a letter in traversal order adds the last integration. -/
theorem integral_append (w : List Letter) (b : Letter) (x : ℝ) :
    integral (w ++ [b]) x = ∫ t in (0:ℝ)..x, kernel b t * integral w t := by
  simp only [integral,List.reverse_append,List.reverse_singleton,List.singleton_append,outer]

variable {r : ℝ} {c : ℕ → ℂ}

/-- The canceled power series is continuous up to zero on a smaller segment. -/
theorem lower_cont (hc : Bounded c) (hr : r ∈ Set.Ico (0:ℝ) 1) (a : ℕ) :
    ContinuousOn (fun t : ℝ => lower c a t) (Set.Icc 0 r) := by
  let g (n : ℕ) (t : ℝ) := (t:ℂ)^n / ((n:ℂ)+1)^a * c n
  refine continuousOn_tsum (f := g) ?_ (majorant hr.1 hr.2) ?_
  · intro n
    exact (((Complex.continuous_ofReal.pow n).div_const _).mul continuous_const).continuousOn
  · intro n t ht
    exact hc.bound (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]; exact ht.2) a n

/-- A canceled derivative on the open segment uniquely determines the
last integration. At zero the coefficient of each positive power vanishes. -/
theorem integrate (hc : Bounded c) (a : ℕ) (w : List Letter) (b : Letter)
    (he : ∀ t ∈ Set.Ioo (0:ℝ) 1, (lower c a t).re = kernel b t * integral w t)
    (hr : r ∈ Set.Ico (0:ℝ) 1) :
    integral (w ++ [b]) r = (series c (a+1) r).re := by
  rw [integral_append]
  have h₀ : series c (a+1) 0 = 0 := by rw [← lower_mul,mul_zero]
  have hd (t : ℝ) (ht : t ∈ Set.uIcc 0 r) :
      HasDerivAt (fun u : ℝ => (series c (a+1) u).re) (lower c a t).re t := by
    rw [Set.uIcc_of_le hr.1] at ht
    have hn : ‖(t:ℂ)‖ < 1 := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact ht.2.trans_lt hr.2
    exact (hc.derivative hn a).real_of_complex
  have ht : ContinuousOn (fun t : ℝ => (lower c a t).re) (Set.Icc 0 r) :=
    Complex.continuous_re.comp_continuousOn (lower_cont hc hr a)
  calc
    _ = ∫ t in (0:ℝ)..r, (lower c a t).re :=
      intervalIntegral.integral_congr_Ioo_of_le hr.1
        (fun t h => (he t ⟨h.1,h.2.trans hr.2⟩).symm)
    _ = _ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (ht.intervalIntegrable_of_Icc hr.1),Complex.ofReal_zero,h₀,Complex.zero_re,sub_zero]

/-- Iterating Z raises the order of an already identified series. -/
theorem raise_order (hc : Bounded c) (w : List Letter)
    (h₁ : ∀ t ∈ Set.Ico (0:ℝ) 1, integral w t = (series c 1 t).re)
    {a : ℕ} (ha : 0 < a) (hr : r ∈ Set.Ico (0:ℝ) 1) :
    integral (w ++ List.replicate (a-1) Letter.Z) r = (series c a r).re := by
  induction a,ha using Nat.le_induction generalizing r with
  | base => simpa using h₁ r hr
  | succ a ha ih =>
    rw [show a+1-1 = a-1+1 by omega,List.replicate_add,List.replicate_one,← List.append_assoc]
    refine integrate hc a _ Letter.Z ?_ hr
    intro t ht
    rw [ih ⟨ht.1.le,ht.2⟩,← lower_mul]
    change _ = t⁻¹ * _
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    field_simp [ht.1.ne']

/-- The classical single word F followed by b−1 copies of Z. -/
def single (b : ℕ) : List Letter := [Letter.F] ++ List.replicate (b-1) Letter.Z

/-- The inner classical polylogarithm is the single real word. -/
theorem integral_single {b : ℕ} (hb : 0 < b) (hr : r ∈ Set.Ico (0:ℝ) 1) :
    integral (single b) r = (li r b).re := by
  rw [← series_one]
  refine raise_order bounded_one [Letter.F] ?_ hb hr
  intro t ht
  refine integrate bounded_one 0 [] Letter.F ?_ ht
  intro u hu
  have hn : ‖(u:ℂ)‖ < 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu.1]
    exact hu.2
  rw [show lower (fun _ => 1) 0 u = (1-(u:ℂ))⁻¹ by
    simpa only [lower,pow_zero,div_one,mul_one] using tsum_geometric_of_norm_lt_one hn]
  change _ = (1-u)⁻¹ * 1
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_inv,Complex.ofReal_re,mul_one]

/-- The depth-two traversal F Z^(b−1) F Z^(a−1). -/
def double (a b : ℕ) : List Letter :=
  (single b ++ [Letter.F]) ++ List.replicate (a-1) Letter.Z

/-- The actual real iterated integral of this word equals the numerical
double sum, without an extra factor or reversal of the orders. -/
theorem integral_double {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hr : r ∈ Set.Ico (0:ℝ) 1) :
    (integral (double a b) r : ℂ) = B r a b := by
  have he : ∀ t ∈ Set.Ico (0:ℝ) 1, integral (single b ++ [Letter.F]) t =
      (series (harmonic b) 1 t).re := by
    intro t ht
    refine integrate (bounded_harmonic b) 0 (single b) Letter.F ?_ ht
    intro u hu
    have hn : ‖(u:ℂ)‖ < 1 := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu.1]
      exact hu.2
    rw [harmonic_lower hn,integral_single hb ⟨hu.1.le,hu.2⟩]
    change _ = (1-u)⁻¹ * _
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_inv,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_comm]
  rw [double,raise_order (bounded_harmonic b) _ he ha hr,series_harmonic,B_real]

end OddZeta.V3.Depth
end

#lint+ docBlameThm
