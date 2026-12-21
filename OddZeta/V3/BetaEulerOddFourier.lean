module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEulerMiddle
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEulerOddFourier · v3.0.0

Odd labels are a full coset of the mth roots of unity in degree
2m. Fourier cancellation computes their divided differences.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta.Euler

open Real Set MeasureTheory Filter Topology

variable {q : ℕ} {s t x y : ℝ} {ε z w : ℂ}


open Finset

variable {m : ℕ}

/-- The odd rotation labels, as a subset of the original array. -/
def oddRotations (q : ℕ) : Finset (Slot q) :=
  univ.filter (fun k => Odd (index k))

/-- The kth rotation is in the odd family exactly when its index is odd. -/
theorem mem_odd {k : Slot q} : k ∈ oddRotations q ↔ Odd (index k) := by
  simp [oddRotations]

/-- The odd rotations are the roots of the negated mth power equation. -/
theorem root_odd (hq : 2*m = q) (k : Slot q) (hk : k ∈ oddRotations q) :
    root k ^ m = -1 := by
  have hm : 0 < m := by have := level_pos k; omega
  let a : Slot q := ⟨m-1,by omega⟩
  have ha : index a = m := by simp [a,index,Nat.sub_add_cancel hm]
  have h := root_middle a (by rw [ha,hq])
  unfold root at h
  rw [ha] at h
  rw [root,← pow_mul,mul_comm (index k) m,pow_mul,h]
  exact (mem_odd.mp hk).neg_one_pow

/-- Unfold the odd rotations onto a consecutive range with step two. -/
theorem odd_sum (hq : 2*m = q) (f : ℕ → ℂ) :
    (∑ k ∈ oddRotations q, f (index k)) = ∑ i ∈ range m, f (2*i+1) := by
  symm
  refine sum_bij (fun i hi => ⟨2*i,by have := mem_range.mp hi; omega⟩) ?_ ?_ ?_ ?_
  · exact fun i _ => mem_odd.mpr ⟨i,rfl⟩
  · intro i _ j _ h
    have h' : 2*i = 2*j := congrArg Fin.val h
    omega
  · intro k hk
    obtain ⟨i,hi⟩ := mem_odd.mp hk
    have := (index_bounds k).2
    refine ⟨i,mem_range.mpr (by omega),?_⟩
    apply Fin.ext
    unfold index at hi
    simp only
    omega
  exact fun _ _ => rfl

/-- Orthogonality of the odd powers through order m-1. -/
theorem odd_fourier (hq : 2*m = q) (hm : 0 < m) {i : ℕ} (hi : i < m) :
    ∑ k ∈ oddRotations q, root k ^ i = if i = 0 then (m:ℂ) else 0 := by
  let ζ := Complex.exp (2*π*Complex.I/q)
  have hζ : IsPrimitiveRoot ζ q := Complex.isPrimitiveRoot_exp q (by omega)
  change (∑ k ∈ oddRotations q, (ζ ^ index k) ^ i) = _
  rw [odd_sum hq (fun a => (ζ ^ a) ^ i)]
  by_cases hz : i = 0
  · simp [hz]
  rw [ite_eq_right hz]
  have hn : ζ^(2*i) ≠ 1 := fun h =>
    Nat.not_dvd_of_pos_of_lt (by omega : 0 < 2*i) (by omega : 2*i < q)
      (hζ.dvd_of_pow_eq_one _ h)
  have hpow : (ζ^(2*i))^m = 1 := by
    rw [← pow_mul,show 2*i*m=q*i by rw [← hq]; ring,pow_mul,hζ.pow_eq_one,one_pow]
  have hsum : ∑ j ∈ range m, (ζ^(2*i))^j = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    rw [mul_geom_sum,hpow,sub_self,mul_zero]
  calc
    _ = ∑ j ∈ range m, (ζ^(2*i))^j * ζ^i := by
      apply sum_congr rfl
      intro j _
      rw [← pow_mul,← pow_mul,← pow_add]
      ring_nf
    _ = 0 := by rw [← sum_mul,hsum,zero_mul]

/-- Sum of the geometric numerators in all odd directions. -/
theorem odd_geo (hq : 2*m = q) (hm : 0 < m) (z w : ℂ) :
    ∑ k ∈ oddRotations q, geo m (root k * z) w = (m:ℂ)*w^(m-1) := by
  unfold geo
  rw [sum_comm]
  simp_rw [mul_pow,← sum_mul]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hm)]
  · rw [odd_fourier hq hm hm,ite_eq_left rfl,pow_zero,mul_one,Nat.sub_zero]
  intro i hi hn
  rw [odd_fourier hq hm (mem_range.mp hi),ite_eq_right hn,zero_mul,zero_mul]


end OddZeta.V3.Beta.Euler

#lint+ docBlameThm
