module

import Batteries.Tactic.Lint
public import OddZeta.GraphSieveFaces
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysMesh · v0.3.1

An explicit integral box and elementary mesh estimates in all dimensions.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Filter Finset Curve Topology


open Asym Real


namespace Mesh

/-- A closed real interval read on the integer lattice. -/
def block (a b : ℝ) : Finset ℤ := Icc ⌈a⌉ ⌊b⌋

/-- Closed endpoints simplify the comparison of outer and inner boxes. -/
theorem mem_block {a b : ℝ} {n : ℤ} :
    n ∈ block a b ↔ a ≤ n ∧ (n:ℝ) ≤ b := by
  rw [block,mem_Icc,Int.ceil_le,Int.le_floor]

/-- The interval count differs from its length by at most one. -/
theorem length_bound {a b : ℝ} (h : a ≤ b) :
    b-a-1 ≤ ((block a b).card:ℝ) ∧ ((block a b).card:ℝ) ≤ b-a+1 := by
  have hc : ⌈a⌉ ≤ ⌊b⌋+1 := Int.ceil_le.mpr (by push_cast; exact h.trans (Int.lt_floor_add_one b).le)
  have ht := congrArg (fun m : ℤ => (m:ℝ)) (Int.card_Icc_of_le _ _ hc)
  push_cast at ht
  rw [block,ht]
  constructor <;> linarith [Int.floor_le b,Int.lt_floor_add_one b,Int.le_ceil a,Int.ceil_lt_add_one a]

variable {ι : Type} {d : Option ι → ℕ} {α : ι → ℝ} {lo hi : Option ι → ℝ}

/-- Form a row from the integer index and the individual integer coordinates. -/
def scaled (d : Option ι → ℕ) (n : ℤ) (v : ι → ℤ) (l : Option ι) : ℤ :=
  (d l:ℤ) * l.elim n v

/-- Unscaled index interval of the closed box. -/
def indices (d : Option ι → ℕ) (lo hi : Option ι → ℝ) : Finset ℤ :=
  block (lo none / d none) (hi none / d none)

/-- Unscaled interval for a single error coordinate at a fixed index. -/
def fibre (α : ι → ℝ) (d : Option ι → ℕ) (lo hi : Option ι → ℝ)
    (n : ℤ) (i : ι) : Finset ℤ :=
  block ((α i * (d none * (n:ℝ)) - hi (some i)) / d (some i))
    ((α i * (d none * (n:ℝ)) - lo (some i)) / d (some i))

/-- The unscaled index bounds express the original linear inequality. -/
theorem index_spec (hd : ∀ l, 0 < d l) (lo hi : Option ι → ℝ) (n : ℤ) :
    n ∈ indices d lo hi ↔
      lo none ≤ (d none:ℝ)*n ∧ (d none:ℝ)*n ≤ hi none := by
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (hd none)
  rw [indices,mem_block,div_le_iff₀ hp,le_div_iff₀ hp,mul_comm (n:ℝ)]

/-- The unscaled error bounds likewise recover both original linear inequalities. -/
theorem fibre_spec (hd : ∀ l, 0 < d l) (α : ι → ℝ) (lo hi : Option ι → ℝ)
    (n m : ℤ) (i : ι) :
    m ∈ fibre α d lo hi n i ↔
      lo (some i) ≤ α i * (d none * (n:ℝ)) - d (some i)*(m:ℝ) ∧
      α i * (d none * (n:ℝ)) - d (some i)*(m:ℝ) ≤ hi (some i) := by
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (hd (some i))
  rw [fibre,mem_block,div_le_iff₀ hp,le_div_iff₀ hp,mul_comm (m:ℝ)]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

variable [Fintype ι] [DecidableEq ι]

/-- Closed affine boxes on the coordinatewise divisibility lattice. -/
def rows (α : ι → ℝ) (d : Option ι → ℕ) (lo hi : Option ι → ℝ) :
    Finset (Option ι → ℤ) :=
  (indices d lo hi).biUnion (fun n =>
    (Fintype.piFinset (fibre α d lo hi n)).image (scaled d n))

/-- The finite construction agrees exactly with the linear forms and divisibility. -/
theorem mem_rows (hd : ∀ l, 0 < d l) {z : Option ι → ℤ} :
    z ∈ rows α d lo hi ↔
      (∀ l, (d l:ℤ) ∣ z l) ∧ ∀ l, lo l ≤ linear α z l ∧ linear α z l ≤ hi l := by
  rw [rows,mem_biUnion]
  constructor
  · rintro ⟨n,hn,hv⟩
    obtain ⟨v,hv₂,rfl⟩ := mem_image.mp hv
    refine ⟨fun _ => dvd_mul_right _ _,?_⟩
    rintro (_ | i)
    · simpa [linear,scaled] using (index_spec hd lo hi n).mp hn
    · simpa [linear,scaled] using
        (fibre_spec hd α lo hi n _ i).mp (Fintype.mem_piFinset.mp hv₂ i)
  · rintro ⟨hz,he⟩
    choose x hx using hz
    refine ⟨x none,(index_spec hd lo hi _).mpr ?_,mem_image.mpr
      ⟨fun i => x (some i),Fintype.mem_piFinset.mpr ?_,?_⟩⟩
    · simpa [linear,hx] using he none
    · intro i
      apply (fibre_spec hd α lo hi _ _ i).mpr
      simpa [linear,hx] using he (some i)
    · funext l
      cases l <;> exact (hx _).symm

/-- Exact number of lattice rows as a sum of products of interval counts. -/
theorem cardinality (hd : ∀ l, 0 < d l) :
    ((rows α d lo hi).card:ℝ) =
      ∑ n ∈ indices d lo hi, ∏ i, ((fibre α d lo hi n i).card:ℝ) := by
  have hn (l) : (d l:ℤ) ≠ 0 := by exact_mod_cast (hd l).ne'
  rw [rows,card_biUnion]
  · rw [Nat.cast_sum]
    apply sum_congr rfl
    intro n _
    rw [card_image_of_injective, Fintype.card_piFinset,Nat.cast_prod]
    intro v w he
    funext i
    exact mul_left_cancel₀ (hn (some i)) (congrFun he (some i))
  · intro n _ m _ hne
    apply disjoint_left.mpr
    intro z h₁ h₂
    obtain ⟨v,_,rfl⟩ := mem_image.mp h₁
    obtain ⟨w,_,he⟩ := mem_image.mp h₂
    exact hne (mul_left_cancel₀ (hn none) (congrFun he.symm none))

omit [Fintype ι] [DecidableEq ι] in
/-- Integer length estimate on the common index. -/
theorem index_bounds (d : Option ι → ℕ) (hlen : ∀ l, lo l ≤ hi l) :
    (hi none - lo none)/d none - 1 ≤ ((indices d lo hi).card:ℝ) ∧
    ((indices d lo hi).card:ℝ) ≤ (hi none - lo none)/d none + 1 := by
  rw [sub_div]
  exact length_bound (div_le_div_of_nonneg_right (hlen none) (Nat.cast_nonneg _))

omit [Fintype ι] [DecidableEq ι] in
/-- The error fibre estimate is independent of the index. -/
theorem fibre_bounds (α : ι → ℝ) (hlen : ∀ l, lo l ≤ hi l) (d : Option ι → ℕ)
    (n : ℤ) (i : ι) :
    (hi (some i) - lo (some i))/d (some i) - 1 ≤ ((fibre α d lo hi n i).card:ℝ) ∧
    ((fibre α d lo hi n i).card:ℝ) ≤ (hi (some i) - lo (some i))/d (some i) + 1 := by
  let t := α i * (d none * (n:ℝ))
  have h := length_bound (div_le_div_of_nonneg_right
    (sub_le_sub_left (hlen (some i)) t) (Nat.cast_nonneg (α:=ℝ) (d (some i))))
  rw [← sub_div,sub_sub_sub_cancel_left] at h
  exact h

/-- Upper estimate from the formal mesh lengths plus one per axis. -/
theorem rows_upper (hd : ∀ l, 0 < d l) (hlen : ∀ l, lo l ≤ hi l)
    {w : Option ι → ℝ} (hw : ∀ l, (hi l - lo l)/d l + 1 ≤ w l) :
    ((rows α d lo hi).card:ℝ) ≤ ∏ l, w l := by
  have hp (i : ι) : 0 ≤ w (some i) :=
    (Nat.cast_nonneg _).trans ((fibre_bounds α hlen d 0 i).2.trans (hw _))
  rw [cardinality hd,Fintype.prod_option]
  calc
    _ ≤ ∑ _ ∈ indices d lo hi, ∏ i, w (some i) :=
      sum_le_sum fun n _ => prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
        (fun i _ => (fibre_bounds α hlen d n i).2.trans (hw _))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((index_bounds d hlen).2.trans (hw _))
        (prod_nonneg fun i _ => hp i)

/-- Lower estimate from the formal mesh lengths minus one per axis. -/
theorem rows_lower (hd : ∀ l, 0 < d l) (hlen : ∀ l, lo l ≤ hi l)
    {w : Option ι → ℝ} (hw : ∀ l, 0 ≤ w l) (hw' : ∀ l, w l ≤ (hi l - lo l)/d l - 1) :
    (∏ l, w l) ≤ ((rows α d lo hi).card:ℝ) := by
  rw [cardinality hd,Fintype.prod_option]
  calc
    _ ≤ ∑ _ ∈ indices d lo hi, ∏ i, w (some i) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((hw' _).trans (index_bounds d hlen).1)
        (prod_nonneg fun _ _ => hw _)
    _ ≤ _ := sum_le_sum fun n _ => prod_le_prod₀ (fun _ _ => hw _)
      (fun i _ => (hw' _).trans (fibre_bounds α hlen d n i).1)

end Mesh

end OddZeta.GraphSieve
end

#lint+ docBlameThm
