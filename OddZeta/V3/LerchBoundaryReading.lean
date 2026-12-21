module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchBoundaryPair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Isolation of the maximal active endpoint conductor by actual readings · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Boundary

open Finset
open scoped Classical

open ZMod Ordinary Primitive Damping


variable {V P I : Type} [AddCommGroup V] [Module ℂ V] [Fintype I] {D : Places V P}
    {q : Nat.Primes} {m f : ℕ} [NeZero m] [NeZero f] {j : ZMod m} {s : ZMod 2}
    {z : ℂ}

namespace Reading

variable (R : Reading D q m z)

omit [NeZero m] in
/-- The normalization quotient by the prime line is invisible at this reading. -/
theorem projected (v : V) : R.L (D.removePrime q v) = R.L v := by
  rw [Places.removePrime,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.smulRight_apply,
    map_sub,_root_.map_smul,R.away,smul_zero,sub_zero]

omit [NeZero m] in
/-- A sign with primitive square cannot occur at any smaller conductor. -/
theorem lower (ho : orderOf (z ^ 2) = m) (hf : f < m) (k : ZMod f) (t : ZMod 2) :
    R.L (D.v ((Real.sqrt q.val : ℂ) - phaseRoot k t)) = 0 := by
  by_contra hn
  have he := (R.selective hf.le k t).mp hn
  have ht : (z ^ 2) ^ f = 1 := by rw [← he,phaseRoot_pow,phase_pow_period]
  have hd := orderOf_dvd_of_pow_eq_one ht
  rw [ho] at hd
  exact hf.not_ge (Nat.le_of_dvd (NeZero.pos f) hd)

omit [NeZero m] in
/-- Each entire lower projected row vanishes. -/
theorem lower_base (ho : orderOf (z ^ 2) = m) (i : Index) (hp : i.prime = q)
    (hf : i.f < m) : R.L (D.endpointBase i) = 0 := by
  rw [i.atLevel_base D hp rfl,R.projected]
  simp only [endpointClass,map_sum,_root_.map_smul,R.lower ho hf,smul_zero,sum_const_zero]

/-- Neither the phase index nor its sign can change at the selected root. -/
theorem unique (h : phaseRoot j s = z) {k : ZMod m} {t : ZMod 2}
    (ht : R.L (D.v ((Real.sqrt q.val : ℂ) - phaseRoot k t)) ≠ 0) : k = j ∧ t = s := by
  have he := ((R.selective le_rfl k t).mp ht).trans h.symm
  have hk := injective_stdAddChar (show stdAddChar k = stdAddChar j by
    rw [← phaseRoot_pow k t,he,phaseRoot_pow])
  subst k
  exact ⟨rfl,(phaseRoot_unique j (phaseRoot_pow j s)).unique he rfl⟩

/-- Exactly one term in the endpoint matrix survives at the chosen sign. -/
theorem hit_base (h : phaseRoot j s = z) (i : Index) (hp : i.prime = q) (hf : i.f = m) :
    R.L (D.endpointBase i) = coefficients m (i.atLevel hf) j * (z ^ i.h)⁻¹ *
      R.L (D.v ((Real.sqrt q.val : ℂ) - z)) := by
  rw [i.atLevel_base D hp hf,R.projected]
  simp only [endpointClass,map_sum,_root_.map_smul,smul_eq_mul]
  rw [sum_eq_single j]
  · rw [sum_eq_single s,h]
    · intro u _ hu
      have hz : R.L (D.v ((Real.sqrt q.val : ℂ) - phaseRoot j u)) = 0 :=
        by_contra fun ht ↦ hu (R.unique h ht).2
      rw [hz,mul_zero]
    · simp
  · intro k _ hk
    refine sum_eq_zero fun t _ ↦ ?_
    have hz : R.L (D.v ((Real.sqrt q.val : ℂ) - phaseRoot k t)) = 0 :=
      by_contra fun ht ↦ hk (R.unique h ht).1
    rw [hz,mul_zero]
  · simp

/-- The resulting linear equation, with its common nonzero valuation cancelled. -/
theorem vanishes (h : phaseRoot j s = z) (x : I → Index) (hp : ∀ i, (x i).prime = q)
    (hf : ∀ i, (x i).f = m) (c : I → ℂ)
    (ht : (∑ i, c i • R.L (D.endpointBase (x i))) = 0) :
    equation (fun i ↦ (x i).atLevel (hf i)) (fun i ↦ (x i).h) c j z = 0 := by
  have hv := (R.selective le_rfl j s).mpr h
  rw [h] at hv
  refine (mul_eq_zero.mp ?_).resolve_right hv
  rw [equation,sum_mul]
  have ha (i) := R.hit_base h (x i) (hp i) (hf i)
  simp only [ha,smul_eq_mul,mul_assoc] at ht ⊢
  exact ht

end Reading

end OddZeta.V3.Lerch.Boundary
end

#lint+ docBlameThm
