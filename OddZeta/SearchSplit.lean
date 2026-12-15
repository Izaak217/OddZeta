module

import Batteries.Tactic.Lint
public import OddZeta.SearchMatrix
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchSplit · v0.3.1

A single balanced integer algorithm for the harmonic initialization, normalized kernel and all five rational rows.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

namespace Split

open Kernel PowerSeries

/-- A segment of length at most one. -/
def tip (f : ℕ → Node) (j n : ℕ) : Node := if n = 0 then unit else f j

/-- Balanced product at an explicit depth. Only a segment of length at
least two is split. -/
def tree (f : ℕ → Node) : ℕ → ℕ → ℕ → Node
  | 0,j,n => tip f j n
  | d+1,j,n =>
    if 1 < n then
      join (tree f d j (n/2)) (tree f d (j+n/2) (n-n/2))
    else tip f j n

/-- A balanced product using the minimum dyadic covering depth. -/
def product (f : ℕ → Node) (n : ℕ) : Node := tree f (E n) 0 n

/-- Semantic induction for an arbitrary segment invariant stable under
exact matrix multiplication. -/
theorem product_spec {P : ℕ → ℕ → Node → Prop} {f : ℕ → Node}
    (hz : ∀ j, P j 0 unit) (hf : ∀ j, P j 1 (f j))
    (hj : ∀ {j n m v w}, P j n v → P (j+n) m w → P j (n+m) (join v w))
    (n : ℕ) : P 0 n (product f n) := by
  have ht : ∀ j l : ℕ, l ≤ 1 → P j l (tip f j l) := by
    intro j l hl
    rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl
    · exact hz j
    · exact hf j
  have hs : ∀ d j l : ℕ, l ≤ 2^d → P j l (tree f d j l) := by
    intro d
    induction d with
    | zero => exact fun j l hl => ht j l hl
    | succ d ih =>
      intro j l hl
      rw [pow_succ] at hl
      rw [tree]
      split
      · have h := hj (ih j (l/2) (by omega)) (ih (j+l/2) (l-l/2) (by omega))
        rw [show l/2 + (l-l/2) = l by omega] at h
        exact h
      · exact ht _ _ (by omega)
  exact hs (E n) 0 n (Nat.le_pow_clog (by decide) n)

/-- Harmonic leaf adding the next reciprocal power in each degree.
Scaling by seven powers of the new index clears all the entries. -/
def harmonic (j : ℕ) : Node :=
  let q := j+1
  ⟨q^7,fun i => if i = 0 then (q:ℤ)^7 else 0,
    trim (fun i => 2*((i:ℤ)+1)*((i:ℤ)+2)*(q:ℤ)^(4-i))⟩

/-- Formal-series meaning of the harmonic subtree. -/
def Sums (j n : ℕ) (v : Node) : Prop :=
  ∃ B : ℚ⟦X⟧, Codes v 1 B ∧
    ∀ i : ℕ, coeff i B = scale i * (Kernel.H (i+3) (j+n) - Kernel.H (i+3) j)

/-- A harmonic leaf evaluates all required orders at once. -/
theorem harmonic_spec (j : ℕ) : Sums j 1 (harmonic j) := by
  let B := PowerSeries.mk (fun i => scale i / ((j:ℚ)+1)^(i+3))
  refine ⟨B,⟨by simp only [harmonic]; positivity,?_⟩,?_⟩
  · intro i hi
    constructor
    · simp [harmonic,coeff_one,mul_ite]
    · simp only [B,coeff_mk,harmonic,trim_eq hi,Int.cast_mul,Int.cast_add,Int.cast_one,
        Int.cast_ofNat,Int.cast_natCast,Int.cast_pow,Nat.cast_pow,Nat.cast_add,Nat.cast_one,
        scale]
      have ht : (j:ℚ)+1 ≠ 0 := by positivity
      rw [pow_sub₀ _ ht hi, pow_add]
      field_simp
  · intro i
    simp [B,Kernel.H,sum_range_succ,div_eq_mul_inv]

/-- Product of the first n harmonic leaves. -/
theorem harmonic_product (n : ℕ) : Sums 0 n (product harmonic n) := by
  apply product_spec (P := Sums) _ harmonic_spec
  · intro j n m v w hv hw
    obtain ⟨B,hv,hB⟩ := hv
    obtain ⟨D,hw,hD⟩ := hw
    have h := hv.join hw
    rw [one_mul, one_mul] at h
    refine ⟨_,h,?_⟩
    intro k
    rw [map_add,hB,hD,Nat.add_assoc]
    ring
  · intro j
    exact ⟨0,⟨Nat.zero_lt_one,fun i _ => by simp [unit,coeff_one]⟩,by simp⟩

/-- Initialize the normalized kernel with the fourth reciprocal power. -/
def start (u : ℕ) : Node :=
  ⟨u^8,trim (fun i => 2*(Nat.choose (3+i) 3:ℤ)*(u:ℤ)^(4-i)),fun _ => 0⟩

/-- The order-zero kernel is stored with one common positive denominator. -/
theorem start_codes {u : ℕ} (hu : 0 < u) : Codes (start u) (kernel 0 u) 0 := by
  refine ⟨pow_pos hu _,?_⟩
  intro i hi
  have h := (state_spec 4 u 0).1 i hi
  change cache 4 (fun t => 2 * poleValue u t) i = _ at h
  rw [cache_eq hi,poleValue] at h
  simp only [start,trim_eq hi,← h,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
    Int.cast_natCast,Int.cast_zero,Nat.cast_pow,map_zero,mul_zero,and_true]
  rw [pow_sub₀ _ (by positivity : (u:ℚ) ≠ 0) hi,pow_add]
  field_simp

/-- The balanced computation makes one pass over the harmonic leaves,
one over the order leaves, and two additional matrix products. -/
def evaluate (u n : ℕ) : Node :=
  join (join (product harmonic (u-1)) (start u)) (product (fun j => leaf j u) n)

/-- Recover a normalized Taylor coefficient from the integer matrix. -/
def Node.coeffAt (v : Node) (i : ℕ) : ℚ := (v.a i:ℚ)/v.d

/-- Recover an exact rational row from the same matrix. -/
def Node.rowAt (v : Node) (i : ℕ) : ℚ := (v.b i:ℚ)/(v.d*scale i)

/-- The two passes reproduce the original formal kernel and all five rows. -/
theorem evaluate_spec {u : ℕ} (hu : 0 < u) (n : ℕ) :
    let v := evaluate u n
    0 < v.d ∧ ∀ i ≤ 4, v.coeffAt i = coeff i (kernel n u) ∧ v.rowAt i = R i u n := by
  obtain ⟨B,hH,hB⟩ := harmonic_product (u-1)
  obtain ⟨A,D,hR,hA,hD⟩ : Segment 0 u n (product (fun j => leaf j u) n) :=
    product_spec (P := fun j l v => Segment j u l v) (fun j => unit_segment j u)
      (fun j => leaf_segment j u) (fun hv hw => hv.join hw) n
  have h := (hH.join (start_codes hu)).join hR
  simp only [one_mul,mul_zero,add_zero] at h
  rw [Nat.zero_add] at hA
  rw [hA] at h
  have hd : 0 < (evaluate u n).d := h.1
  refine ⟨hd,?_⟩
  intro i hi
  have he : ((evaluate u n).d:ℚ) ≠ 0 := by positivity
  obtain ⟨ha,hb⟩ := h.2 i hi
  change ((evaluate u n).a i:ℚ) = (evaluate u n).d*coeff i (kernel n u) at ha
  change ((evaluate u n).b i:ℚ) = (evaluate u n).d*coeff i (B + kernel 0 u*D) at hb
  have hs : R i u 0 = Kernel.H (i+3) (u-1) := (state_spec i u 0).2.symm
  rw [map_add,hB,hD,hs,Nat.zero_add,Nat.zero_add] at hb
  have hh : Kernel.H (i+3) 0 = 0 := by simp [Kernel.H]
  rw [hh] at hb
  constructor
  · exact (div_eq_iff he).mpr (ha.trans (mul_comm _ _))
  · apply (div_eq_iff (mul_ne_zero he (scale_pos i).ne')).mpr
    rw [hb]
    ring

/-- Drop-in equality with the rational reference evaluator. -/
theorem evaluate_eq {u : ℕ} (hu : 0 < u) (n : ℕ) {i : ℕ} (hi : i ≤ 4) :
    (evaluate u n).coeffAt i = (state 4 u n).1 i ∧ (evaluate u n).rowAt i = row i n u := by
  rw [(state_spec 4 u n).1 i hi,row_eq]
  exact (evaluate_spec hu n).2 i hi

end Split

end OddZeta.Search

#lint+ docBlameThm
