module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchBoundaryReading
public import OddZeta.V3.LerchBoundaryConjugates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Endpoint rank from the canonical tensor alone · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Boundary

open Finset
open scoped Classical

open ZMod Ordinary Primitive Damping


variable {V P I : Type} [AddCommGroup V] [Module ℂ V] [Fintype I] {D : Places V P}
    {q : Nat.Primes} {m k : ℕ} [NeZero m] {j : ZMod m} {z : ℂ}

/-- The sign selected over a related phase yields an equation at the original
frequency. Negating the square phase negates the entire Fourier row. -/
theorem Readable.vanishes (r : Readable D q j z) (hj : IsUnit j) (x : I → Index)
    (hp : ∀ i, (x i).prime = q) (hf : ∀ i, (x i).f = m) (c : I → ℂ)
    (ht : ∀ z, orderOf (z ^ 2) = m → ∀ R : Reading D q m z,
      (∑ i, c i • R.L (D.endpointBase (x i))) = 0) :
    equation (fun i ↦ (x i).atLevel (hf i)) (fun i ↦ (x i).h) c j z = 0 := by
  obtain ⟨-,⟨ho,he⟩,⟨R⟩⟩ := r
  have hm := ho.trans (order_phase j hj)
  obtain ⟨j',hj',-⟩ := phase_unique (show (z ^ 2) ^ m = 1 by rw [← hm,pow_orderOf_eq_one])
  obtain ⟨s,hs,-⟩ := phaseRoot_unique j' hj'.symm
  have hv := R.vanishes hs x hp hf c (ht z hm R)
  rcases he with h|⟨h₁,h₂⟩
  · rw [injective_stdAddChar (hj'.trans h)] at hv
    exact hv
  · rw [order_phase j hj] at h₁
    rw [opposite_equation _ _ _ h₁ (hj'.trans h₂),neg_eq_zero] at hv
    exact hv

/-- All entries at the largest conductor are separated by the two readings
and finite Fourier inversion. -/
theorem top_readings (F : FiniteReadings D.v) (hm : 3 ≤ m) (ha : Odd m ∨ 4 ∣ m)
    (x : I → Index) (hx : Function.Injective x) (he : ∀ i, (x i).Endpoint)
    (hp : ∀ i, (x i).prime = q) (hk : ∀ i, (x i).k = k)
    (hf : ∀ i, (x i).f = m) (c : I → ℂ)
    (ht : ∀ z, orderOf (z ^ 2) = m → ∀ R : Reading D q m z,
      (∑ i, c i • R.L (D.endpointBase (x i))) = 0) : ∀ i, c i = 0 := by
  apply detect (fun i ↦ (x i).atLevel (hf i)) (fun i ↦ (x i).h)
    (fun i ↦ (x i).boundary_h (he i)) (fun i ↦ (x i).primitive_level (hf i))
    (level_injective x hx he hp hk hf) c
  intro j hj
  obtain ⟨z,w,hne,hz,hw⟩ := readable_pair F q hm ha hj
  exact ⟨z,w,hz.1,hw.1,hne,hz.vanishes hj x hp hf c ht,hw.vanishes hj x hp hf c ht⟩

/-- Complete endpoint rank for all primitive characters over a given rational
prime. The dyadic whole shift with trivial character is the only omitted column. -/
theorem actual_independent (U : Universal D.v) (x : I → Index) (hx : Function.Injective x)
    (he : ∀ i, (x i).Endpoint) (hp : ∀ i, (x i).prime = q) (hk : ∀ i, (x i).k = k)
    (hn : ∀ i, (x i).f = 1 → (x i).h = 2 → (x i).p ≠ 2) :
    LinearIndependent ℂ (fun i => D.endpointBase (x i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c h i
  by_contra hi
  let S := univ.filter (fun j => c j ≠ 0)
  have hS : S.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  obtain ⟨u, hu, hmax⟩ := exists_max_image S (fun j => (x j).f) hS
  let m := (x u).f
  let B := {j // (x j).f = m}
  let y := fun j : B => x j.val
  have hm : ∀ j, c j ≠ 0 → (x j).f ≤ m := fun j hj =>
    hmax j (mem_filter.mpr ⟨mem_univ _, hj⟩)
  have hy : Function.Injective y := hx.comp Subtype.val_injective
  have hy' (j : B) : (y j).f = m := j.property
  suffices hz : ∀ j : B, c j.val = 0 from (mem_filter.mp hu).2 (hz ⟨u, rfl⟩)
  by_cases h1 : m = 1
  · have hf (j : B) : (y j).f = 1 := (hy' j).trans h1
    have ht := trivial_independent D (quadratic_conjugates U q) y hy (fun j => he j.val)
      (fun j => hp j.val) (fun j => hk j.val) hf (fun j => hn j.val (hf j))
    apply Fintype.linearIndependent_iff.mp ht (fun j => c j.val)
    exact top_sum x c h hm (LinearMap.id (R := ℂ) (M := V)) (by
      intro j hj
      have hv := (x j).hf
      omega)
  · have hm' : 1 < m := lt_of_le_of_ne (x u).hf (Ne.symm h1)
    have ha : Odd m ∨ 4 ∣ m := index_allowed (x u)
    have h3 : 3 ≤ m := by rcases ha with ⟨a,ha⟩ | ha <;> omega
    apply top_readings U.finite h3 ha y hy (fun j => he j.val) (fun j => hp j.val)
      (fun j => hk j.val) hy' (fun j => c j.val)
    intro z hz R
    exact top_sum x c h hm R.L (fun j hj => R.lower_base hz (x j) (hp j) hj)

/-- Application to the regular part of a finite list. -/
theorem actual_rank {J : Finset Index} (U : Universal D.v)
    (x : I → Index) (hx : Function.Injective x) (hJ : ∀ i, x i ∈ regularPart J)
    (he : ∀ i, (x i).Endpoint) (hs : ∀ i, ¬(x i).Special)
    (hk : ∀ i, (x i).k = k) (hp : ∀ i, (x i).prime = q) :
    LinearIndependent ℂ (fun i => D.endpointBase (x i)) :=
  actual_independent U x hx he hp hk fun i ↦
    (x i).whole_not_two (he i) (mem_filter.mp (hJ i)).2 (hs i)

end OddZeta.V3.Lerch.Boundary
end

#lint+ docBlameThm
