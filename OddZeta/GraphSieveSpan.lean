module

import Batteries.Tactic.Lint
public import OddZeta.GraphSievePrime
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # OddZeta.GraphSieveSpan · v0.3.1

Saturating a short family of directions. A residue prescription modulo
two gives a real basis. Reducing the standard unit vectors by the integer
parts of their coordinates gives an integral generating family with at
most twice as many generators, each a bounded real combination.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Finset

variable {ι κ : Type} [Fintype ι] [DecidableEq ι]

/-- A mod-two certificate of full rank yields real coordinates for
every standard vector. -/
theorem parity_inverse {x : ι → ι → ℤ}
    (hx : ∀ j i, x j i ≡ (if i = j then 1 else 0) [ZMOD 2]) :
    ∃ v : ι → ι → ℝ, ∀ i l,
      ∑ j, v i j * (x j l:ℝ) = if l = i then 1 else 0 := by
  let M : Matrix ι ι ℤ := Matrix.of fun i j => x j i
  have hM : (Int.castRingHom (ZMod 2)).mapMatrix M = 1 := by
    ext i j
    change (x j i : ZMod 2) = _
    rw [Matrix.one_apply]
    have he := (ZMod.intCast_eq_intCast_iff (x j i) (if i = j then 1 else 0) 2).mpr
      (by simpa using hx j i)
    simpa using he
  have hdet : M.det ≠ 0 := by
    intro he
    have h := (Int.castRingHom (ZMod 2)).map_det M
    rw [hM,Matrix.det_one,he,map_zero] at h
    exact zero_ne_one h
  let N := (Int.castRingHom ℝ).mapMatrix M
  have hN : IsUnit N.det := by
    rw [isUnit_iff_ne_zero]
    unfold N
    rw [← RingHom.map_det]
    exact Int.cast_ne_zero.mpr hdet
  refine ⟨fun i j => N⁻¹ j i,?_⟩
  intro i l
  have he := congrArg (fun Z : Matrix ι ι ℝ => Z l i) (N.mul_nonsing_inv hN)
  simp only [Matrix.mul_apply,Matrix.one_apply] at he
  refine Eq.trans (sum_congr rfl ?_) he
  intro j _
  exact mul_comm _ _

/-- The supplementary generators lie in the half-open fundamental
parallelepiped. Every generator has coefficients of size at most one
in the original basis. -/
theorem saturate {x : ι → ι → ℤ}
    (hx : ∀ j i, x j i ≡ (if i = j then 1 else 0) [ZMOD 2]) :
    ∃ Y : (ι ⊕ ι) → ι → ℤ,
      (∀ i, ∃ c : (ι ⊕ ι) → ℤ, ∀ l, ∑ j, c j * Y j l = if l = i then 1 else 0) ∧
      (∀ j, ∃ a : ι → ℝ, (∀ k, |a k| ≤ 1) ∧ ∀ l, (Y j l:ℝ) = ∑ k, a k * (x k l:ℝ)) := by
  obtain ⟨v,hv⟩ := parity_inverse hx
  let w : ι → ι → ℤ := fun i l => (if l = i then 1 else 0) - ∑ k, ⌊v i k⌋ * x k l
  refine ⟨Sum.elim x w,?_,?_⟩
  · intro i
    refine ⟨Sum.elim (fun k => ⌊v i k⌋) (fun j => if j = i then 1 else 0),?_⟩
    intro l
    simp [Fintype.sum_sum_type,ite_mul,w]
  · rintro (j|j)
    · refine ⟨fun k => if k = j then 1 else 0,fun k => ?_,fun l => ?_⟩
      · by_cases h : k = j <;> simp [h]
      · simp [ite_mul]
    · refine ⟨fun k => Int.fract (v j k),fun k => ?_,fun l => ?_⟩
      · rw [abs_of_nonneg (Int.fract_nonneg _)]
        exact (Int.fract_lt_one _).le
      · simp only [Sum.elim_inr,w,Int.cast_sub,Int.cast_sum,Int.cast_mul,
          Int.fract,sub_mul,sum_sub_distrib,hv]
        simp

/-- Multiplying rows by the prescribed integer moduli preserves both the
generating statement and the bounded real combinations. -/
theorem scaled_saturation (d : ι → ℕ) {x : ι → ι → ℤ}
    (hx : ∀ j i, x j i ≡ (d i:ℤ) * (if i = j then 1 else 0) [ZMOD (d i:ℤ)*2]) :
    ∃ A : (ι ⊕ ι) → ι → ℤ,
      (∀ i, ∃ c : (ι ⊕ ι) → ℤ, ∀ l, ∑ j, c j * A j l = if l = i then (d i:ℤ) else 0) ∧
      (∀ j i, (d i:ℤ) ∣ A j i) ∧
      (∀ j, ∃ a : ι → ℝ, (∀ k, |a k| ≤ 1) ∧ ∀ l, (A j l:ℝ) = ∑ k, a k * (x k l:ℝ)) := by
  have he : ∀ j i, ∃ z : ℤ, z ≡ (if i = j then 1 else 0) [ZMOD 2] ∧
      x j i = (d i:ℤ) * z := by
    intro j i
    obtain ⟨u,hu⟩ := (hx j i).symm.dvd
    refine ⟨(if i = j then 1 else 0) + 2*u,?_,?_⟩
    · apply Int.ModEq.symm
      rw [Int.modEq_iff_dvd,add_sub_cancel_left]
      exact dvd_mul_right _ _
    · rw [mul_add,← mul_assoc,← hu]
      ring
  choose z hz hd using he
  obtain ⟨Y,hY,ha⟩ := saturate hz
  refine ⟨fun j i => (d i:ℤ)*Y j i,?_,fun _ _ => dvd_mul_right _ _,?_⟩
  · intro i
    obtain ⟨c,hc⟩ := hY i
    refine ⟨c,fun l => ?_⟩
    simp only [mul_left_comm _ (d l:ℤ),← mul_sum,hc]
    split_ifs with he'
    · subst l
      rw [mul_one]
    · rw [mul_zero]
  · intro j
    obtain ⟨a,ha',hc⟩ := ha j
    refine ⟨a,ha',fun l => ?_⟩
    rw [Int.cast_mul,hc,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [hd,Int.cast_mul,mul_left_comm]

variable [Fintype κ]

omit [Fintype ι] in
/-- Orient each direction towards the chosen half of the index block.
Changing any signs retains the full generating statement. -/
theorem orient (A : κ → ι → ℤ) (d : ι → ℕ) (i₀ : ι) (positive : Prop)
    (hs : ∀ i, ∃ c : κ → ℤ, ∀ l, ∑ j, c j * A j l = if l = i then (d i:ℤ) else 0) :
    ∃ B : κ → ι → ℤ,
      (∀ i, ∃ c : κ → ℤ, ∀ l, ∑ j, c j * B j l = if l = i then (d i:ℤ) else 0) ∧
      (∀ j, B j = A j ∨ B j = -A j) ∧
      (positive → ∀ j, 0 ≤ B j i₀) ∧ (¬positive → ∀ j, B j i₀ ≤ 0) := by
  classical
  let s : κ → ℤ := fun j => if (positive ↔ 0 ≤ A j i₀) then 1 else -1
  let B := fun j i => s j * A j i
  refine ⟨B,?_,?_,?_,?_⟩
  · intro i
    obtain ⟨c,hc⟩ := hs i
    refine ⟨fun j => c j*s j,fun l => ?_⟩
    rw [← hc]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : positive ↔ 0 ≤ A j i₀ <;> simp [B,s,h]
  · intro j
    by_cases h : positive ↔ 0 ≤ A j i₀
    · exact Or.inl (by ext i; simp [B,s,h])
    · exact Or.inr (by ext i; simp [B,s,h])
  · intro hp j
    simp only [B,s,hp,true_iff]
    split <;> simp <;> omega
  · intro hp j
    simp only [B,s,hp,false_iff]
    split <;> simp <;> omega

omit [Fintype ι] in
/-- Every nonzero axis of the generated lattice has a usable direction. -/
theorem axis_nonzero {A : κ → ι → ℤ} {d : ι → ℕ}
    (hs : ∀ i, ∃ c : κ → ℤ, ∀ l, ∑ j, c j * A j l = if l = i then (d i:ℤ) else 0)
    {i : ι} (hi : 0 < d i) : ∃ j, A j i ≠ 0 := by
  obtain ⟨c,hc⟩ := hs i
  by_contra! he
  have ht := hc i
  simp [he] at ht
  exact hi.ne (by exact_mod_cast ht)

end OddZeta.GraphSieve
end

#lint+ docBlameThm
