module

import Batteries.Tactic.Lint
public import OddZeta.SearchPath
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchMatrix · v0.3.1

Exact integral encoding of the two nonconstant entries of the order matrix modulo the fifth power of the variable.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

namespace Split

open Kernel PowerSeries

/-- The top row of the normalized triangular matrix has entries a/d
and b/d. The bottom row is always (0,1). -/
structure Node where
  /-- Common denominator. -/
  d : ℕ
  /-- Kernel-ratio numerator. -/
  a : ℕ → ℤ
  /-- Row-increment numerator. -/
  b : ℕ → ℤ

/-- Store just the five required coefficients so later levels share the
result of each integer computation. -/
@[macro_inline] def trim (f : ℕ → ℤ) : ℕ → ℤ :=
  let t := Array.ofFn (fun i : Fin 5 => f i)
  fun i => (t[i]?).getD 0

/-- Read an available coefficient of either entry. -/
theorem trim_eq {i : ℕ} (hi : i ≤ 4) (f : ℕ → ℤ) : trim f i = f i := by
  have ht : i < 5 := by omega
  simp [trim, Array.getElem?_ofFn, ht]

/-- Convolution over the indicated degree. -/
def convolution (a b : ℕ → ℤ) (i : ℕ) : ℤ :=
  ∑ j ∈ range (i+1), a j*b (i-j)

/-- Upper-triangular matrix multiplication, with no intermediate gcd. -/
def join (v w : Node) : Node :=
  ⟨v.d*w.d,trim (convolution v.a w.a),
    trim (fun i => v.b i*w.d + convolution v.a w.b i)⟩

/-- Integer coefficients of the step certificate. -/
def poly (j u i : ℕ) : ℤ :=
  (if i = 0 then cert ((j+1:ℕ):ℤ) (u:ℤ) else 0) -
  (if i = 1 then 4*(u:ℤ)+6*((j+1:ℕ):ℤ)-4 else 0) +
  (if i = 2 then 2 else 0)

/-- A leaf of the order tree, with both formal entries cleared at once. -/
def leaf (j u : ℕ) : Node :=
  let t := u+(j+1)
  ⟨(4*j+2)*t^8,
    trim (fun i => -((j+1:ℕ):ℤ)^5 * (Nat.choose (3+i) 3:ℤ) * (t:ℤ)^(4-i)),
    trim (fun i => poly j u i * (t:ℤ)^8)⟩

/-- Empty product. -/
def unit : Node := ⟨1,fun i => if i = 0 then 1 else 0,fun _ => 0⟩

/-- Agreement of both entries with formal series at every required degree. -/
def Codes (v : Node) (A B : ℚ⟦X⟧) : Prop :=
  0 < v.d ∧ ∀ i ≤ 4,
    (v.a i:ℚ) = v.d * coeff i A ∧ (v.b i:ℚ) = v.d * coeff i B

/-- The polynomial entry agrees with the exact rational step formula. -/
theorem poly_eq (j u i : ℕ) : (poly j u i:ℚ) = coeff i (quadratic j u) := by
  rw [quadratic_eq,map_add,map_sub,coeff_C_mul,coeff_C_mul]
  simp only [coeff_C,coeff_X,coeff_X_pow,poly,
    Int.cast_add,Int.cast_sub,Int.cast_ite,Int.cast_zero,Int.cast_ofNat,Int.cast_mul,
    Int.cast_natCast,mul_ite,mul_one,mul_zero]
  simp [cert]

/-- Normalization at a single step has positive denominator and recovers
all ten coefficients used in the final answer. -/
theorem leaf_codes (j u : ℕ) : Codes (leaf j u) (orderRatio j u) (step j u true) := by
  have hd : ((4*j+2:ℕ):ℚ) ≠ 0 := by positivity
  have ht : ((u+(j+1):ℕ):ℚ) ≠ 0 := by positivity
  refine ⟨by simp only [leaf]; positivity,?_⟩
  intro i hi
  simp only [leaf, trim_eq hi, Int.cast_mul, Int.cast_neg, Int.cast_pow,
    Int.cast_natCast, poly_eq, Nat.cast_mul, Nat.cast_pow]
  constructor
  · rw [orderRatio, coeff_C_mul, show 4 = 3+1 by rfl, pole_pow, ratio]
    rw [show 3+1 = 4 by rfl, pow_sub₀ _ ht hi]
    push_cast at *
    field_simp
    ring
  · rw [step, ite_eq_left rfl, coeff_C_mul]
    push_cast at *
    field_simp

/-- Coefficient formula for a product of two integer-encoded series. -/
theorem convolution_eq {a b : ℕ → ℤ} {d e : ℕ} {A B : ℚ⟦X⟧}
    (ha : ∀ i ≤ 4, (a i:ℚ) = d * coeff i A)
    (hb : ∀ i ≤ 4, (b i:ℚ) = e * coeff i B)
    {i : ℕ} (hi : i ≤ 4) :
    (convolution a b i:ℚ) = (d:ℚ)*e * coeff i (A*B) := by
  rw [convolution,Int.cast_sum, coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => coeff j A * coeff k B), mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [Int.cast_mul, ha j (by omega), hb _ (by omega)]
  ring

/-- Joining adjacent nodes is exact matrix multiplication modulo X^5. -/
theorem Codes.join {v w : Node} {A B C D : ℚ⟦X⟧}
    (hv : Codes v A B) (hw : Codes w C D) :
    Codes (Split.join v w) (A*C) (B+A*D) := by
  refine ⟨Nat.mul_pos hv.1 hw.1,?_⟩
  intro i hi
  have ha := fun j hj => (hv.2 j hj).1
  have hc := fun j hj => (hw.2 j hj).1
  have hd := fun j hj => (hw.2 j hj).2
  simp only [Split.join,trim_eq hi,Int.cast_add,Int.cast_mul,Int.cast_natCast,
    Nat.cast_mul,convolution_eq ha hc hi,convolution_eq ha hd hi,(hv.2 i hi).2,map_add]
  exact ⟨trivial,by ring⟩

/-- Semantic action of a segment of n order steps starting at j. -/
def Segment (j u n : ℕ) (v : Node) : Prop :=
  ∃ A B : ℚ⟦X⟧, Codes v A B ∧ kernel j u * A = kernel (j+n) u ∧
    ∀ k : ℕ, coeff k (kernel j u * B) = scale k * (R k u (j+n) - R k u j)

/-- The empty matrix effects no change. -/
theorem unit_segment (j u : ℕ) : Segment j u 0 unit := by
  refine ⟨1,0,?_,by simp,by simp⟩
  exact ⟨Nat.zero_lt_one,fun i _ => by simp [unit,coeff_one]⟩

/-- A single order step has the exact semantic action. -/
theorem leaf_segment (j u : ℕ) : Segment j u 1 (leaf j u) :=
  ⟨_,_,leaf_codes j u,kernel_order j u,fun k => next_step k j u⟩

/-- The two integer matrix entries suffice for a concatenated order path. -/
theorem Segment.join {v w : Node} {j u n m : ℕ}
    (hv : Segment j u n v) (hw : Segment (j+n) u m w) :
    Segment j u (n+m) (Split.join v w) := by
  obtain ⟨A,B,hv,hA,hB⟩ := hv
  obtain ⟨C,D,hw,hC,hD⟩ := hw
  refine ⟨_,_,hv.join hw,?_,?_⟩
  · rw [← mul_assoc,hA,hC,Nat.add_assoc]
  · intro k
    rw [mul_add,map_add,← mul_assoc,hA,hB,hD,Nat.add_assoc]
    ring

end Split

end OddZeta.Search

#lint+ docBlameThm
