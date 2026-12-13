module

import Batteries.Tactic.Lint
public import OddZeta.Quadratic
public import OddZeta.Counting
public import OddZeta.Equidistribution
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
public import OddZeta.Prescribed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
public import OddZeta.Minima

/-! # OddZeta.Mixed · v0.2.0 -/

@[expose] public section

/-! ## Mixed phase data from the period and the actual grid (§9) -/

noncomputable section
namespace OddZeta.Approx

open Filter Finset Curve

open PrimeLogs Kernel

/-- The mixed sequence, in the order n ζ(7) followed by the normalized grid error. -/
def together (n : ℕ) : Fin 2 → ℝ := ![(n:ℝ) * zetaReal 7, gridPhase 4 0 n]

/-- Its two constant terms. -/
def togetherB : Fin 2 → ℝ := ![0, Asym.lambda 4]

/-- Its two coefficients of the reciprocal term. -/
def togetherC : Fin 2 → ℝ := ![0, Asym.rho 4]

/-- Power error after the two reciprocal corrections, for the actual pair. -/
theorem together_err (i : Fin 2) : Asym.Err 2
    (fun n => together n i - (slopes i*n + togetherB i + togetherC i/n)) := by
  fin_cases i
  · refine (Asym.Err.zero 2).eq ?_
    intro n _
    simp [together, slopes, togetherB, togetherC, mul_comm]
  · have he : Asym.kappa 4 = kappa7 := Asym.kappa_seven
    refine (phase_expansion (by decide : 0 < 4)).eq ?_
    intro n _
    simp [together, slopes, togetherB, togetherC, he]

/-- The displacement bound for the counting theorem. -/
theorem together_affine (i : Fin 2) : Asym.Err 1
    (fun n => together n i - (slopes i*n + togetherB i)) := by
  refine (((together_err i).weaken (by decide : 1 ≤ 2)).plus
    ((Asym.Err.basic 1).scale (togetherC i))).eq ?_
  intro n _
  rw [Asym.eps]
  ring

variable {T : RowTheory Gamma ℚ_[2]}

/-- The mixed data require only the fixed-line and geometric inputs. -/
theorem together_data (E : GeometricInput T) (test : T.FixedLine) (i : Fin 2) :
    PhaseData (fun n => together n i) (slopes i) (togetherB i) (togetherC i) := by
  have hi := (slope_inputs E test).2 i
  refine ⟨hi.2,hi.1,?_,?_,.of_err (together_err i)⟩
  · fin_cases i
    · simp [togetherB]
    · exact (grid_mem 4).2.1
  · fin_cases i
    · simp [togetherC]
    · exact (grid_mem 4).2.2

/-- The simultaneous lower bound, including finite places. -/
theorem together_lower (C : CoordinateSubspace) (E : GeometricInput T)
    (test : T.FixedLine) (S : Finset Nat.Primes) :
    Asym.ProductLower S together (fun _ => 0) := by
  intro ε hε
  simpa only [sub_zero] using
    product C (fun i n => together n i) (together_data E test) (slopes_linear E test) S ε hε

end OddZeta.Approx
end

/-! ## Literal two-sequence estimates on a dyadic block (§9) -/

noncomputable section
namespace OddZeta.Curve

open Asym Approx Filter Finset Kernel

/-- The dyadic block without any congruence restriction. -/
def dyadic (X : ℝ) : Finset ℕ :=
  (range ⌈2*X⌉₊).filter (fun n => X ≤ n)

/-- The block has the stated closed left and open right endpoint. -/
theorem mem_dyadic {X : ℝ} {n : ℕ} :
    n ∈ dyadic X ↔ X ≤ n ∧ (n : ℝ) < 2 * X := by
  rw [dyadic,mem_filter,mem_range,Nat.lt_ceil,and_comm]

/-- Modulus one gives all dyadic indices. -/
theorem block_one (X : ℝ) : block X 1 0 = dyadic X := by
  ext n
  rw [mem_block_zero,mem_dyadic]
  simp

/-- Number of simultaneous hits of the value and the order-seven grid phase. -/
def simultaneousCount (X : ℝ) (I J : Arc) : ℕ := by
  classical
  exact ((dyadic X).filter fun n : ℕ =>
    I.contains (n * zetaReal 7) ∧ J.contains (gridPhase 4 0 n)).card

/-- Evaluation of the two-dimensional counting function at these sequences. -/
theorem simultaneous_eq (X : ℝ) (I J : Arc) :
    boxCount (block X 1 0) together ![I,J] = simultaneousCount X I J := by
  classical
  rw [block_one]
  simp [boxCount,simultaneousCount,inBox,Fin.forall_fin_two,together]

/-- Uniform version of the two-arc assertion, including arbitrary endpoint conventions. -/
def Simultaneous : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ I J : Arc,
    |(simultaneousCount X I J : ℝ) - X * I.width * J.width| ≤ C * X^ε

/-- Specialize the general discrepancy estimate to the unfiltered interval. -/
theorem to_simultaneous (hd : Discrepancy ∅ together) : Simultaneous := by
  intro ε he
  obtain ⟨C,hC,h⟩ := hd ε he
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),h] with X hx hh
  intro I J
  have ht := hh 1 (by simp) (by simpa using hx) 0 ![I,J]
  rw [simultaneous_eq] at ht
  simpa [boxVol,Fin.prod_univ_two,mul_assoc] using ht

/-- Maximum of the two errors measured in their respective spacings. -/
def mixedError (n : ℕ) : ℝ :=
  max (distZ (n * zetaReal 7)) (distZ (gridPhase 4 0 n))

/-- The displayed mixed minimum, attained in each sufficiently large dyadic block. -/
def MixedMinimum : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
    ∃ n : ℕ, X ≤ n ∧ (n : ℝ) < 2 * X ∧
      (∀ m : ℕ, X ≤ m → (m : ℝ) < 2 * X → mixedError n ≤ mixedError m) ∧
      X ^ (-(1/2 : ℝ) - ε) ≤ mixedError n ∧ mixedError n ≤ X ^ (-(1/2 : ℝ) + ε)

/-- The exponent for a two-dimensional block with modulus one. -/
theorem mixed_scale {X : ℝ} (hX : 0 < X) (e : ℝ) :
    ((↑(1 : ℕ) : ℝ) / X)^(1/(Fintype.card (Fin 2) : ℝ)) * X^e =
      X^(-(1/2 : ℝ)+e) := by
  rw [Fintype.card_fin, Nat.cast_one,one_div,Real.inv_rpow hX.le,Real.rpow_add hX,
    Real.rpow_neg hX.le]
  norm_num

/-- Convert the coordinatewise estimates to an attained minimum of the maximum. -/
theorem to_mixed (hm : MaxMin ∅ together (fun _ => 0)) : MixedMinimum := by
  intro ε he
  filter_upwards [eventually_ge_atTop (1 : ℝ),hm ε he] with X hx hh
  have hp := zero_lt_one.trans_le hx
  have ht := hh 1 (by simp) (by simpa using hx)
  rw [block_one] at ht
  obtain ⟨hl,m,hm',hu⟩ := ht
  obtain ⟨n,hn,hmin⟩ := (dyadic X).exists_min_image mixedError ⟨m,hm'⟩
  refine ⟨n,(mem_dyadic.mp hn).1,(mem_dyadic.mp hn).2,
    fun a ha hb => hmin a (mem_dyadic.mpr ⟨ha,hb⟩),?_,(hmin m hm').trans ?_⟩
  · obtain ⟨i,hi⟩ := hl n hn
    rw [mixed_scale hp,← sub_eq_add_neg,sub_zero] at hi
    fin_cases i
    · exact hi.trans (le_max_left _ _)
    · exact hi.trans (le_max_right _ _)
  · have h0 := hu 0
    have h1 := hu 1
    rw [mixed_scale hp,sub_zero] at h0 h1
    exact max_le h0 h1

end OddZeta.Curve
end

/-! ## The value and the normalized error (§9) -/

noncomputable section
namespace OddZeta.Curve

open Asym Approx PrimeLogs

variable {T : RowTheory Gamma ℚ_[2]}

/-- The two actual phases obey the box estimate and both minimum estimates,
even when restricted to supported progressions. -/
theorem CoordinateSubspace.together_estimates (C : CoordinateSubspace)
    (E : GeometricInput T) (test : T.FixedLine) (S : Finset Nat.Primes) :
    Discrepancy S together ∧ ProductMin S together (fun _ => 0) ∧
      MaxMin S together (fun _ => 0) := by
  have hd := discrepancy C S (b := togetherB) slopes_mem (slopes_linear E test)
    together together_affine
  exact ⟨hd,minima hd (together_lower C E test S)⟩

/-- Uniform count on every pair of arcs and the attained dyadic minimum with
exponent negative one half, under the coordinate subspace input. -/
theorem CoordinateSubspace.mixed_corollary (C : CoordinateSubspace)
    (E : GeometricInput T) (test : T.FixedLine) : Simultaneous ∧ MixedMinimum := by
  obtain ⟨hd,_,hm⟩ := C.together_estimates E test ∅
  exact ⟨to_simultaneous hd,to_mixed hm⟩

/-- The same two concrete estimates starting from the full integer subspace input. -/
theorem IntegerSubspace.mixed_corollary (C : IntegerSubspace)
    (E : GeometricInput T) (test : T.FixedLine) : Simultaneous ∧ MixedMinimum :=
  C.toCoordinate.mixed_corollary E test

end OddZeta.Curve
end

#lint+ docBlameThm
