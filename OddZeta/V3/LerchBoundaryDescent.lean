module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchBoundaryTrivial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Descent through all conductors in a single projected endpoint relation · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open Finset


namespace Boundary

variable {V P I U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    {D : Places V P} {q : Nat.Primes} {m k : ℕ} [Fintype I]

namespace Place

variable (R : Place D q.val m)

/-- The place away from q annihilates the rational prime direction. -/
theorem fixed (v : V) : D.valuation R.r (D.removePrime q v) = D.valuation R.r v := by
  have hq : D.below R.r ≠ q := fun h => R.away (congrArg Subtype.val h)
  rw [Places.removePrime, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
    map_sub, map_smul, D.normalized, ite_eq_right hq, smul_zero, sub_zero]

/-- All lower indexed rows vanish at a primitive place for this conductor. -/
theorem lower_base (i : Index) (hp : i.prime = q) (hf : i.f < m) :
    D.valuation R.r (D.endpointBase i) = 0 := by
  rw [i.atLevel_base D hp rfl, R.fixed]
  exact R.lower_class hf _ _

/-- The unique surviving sign in the indexed matrix has the same coefficient as
in the fixed-modulus Fourier calculation. -/
theorem hit_base [NeZero m] (i : Index) (hp : i.prime = q) (hf : i.f = m)
    {j : ZMod m} {s : ZMod 2} (hh : R.Hit j s) :
    D.valuation R.r (D.endpointBase i) =
      coefficients m (i.atLevel hf) j * (phaseRoot j s ^ i.h)⁻¹ *
        D.valuation R.r (D.v ((Real.sqrt q.val : ℂ) - phaseRoot j s)) := by
  rw [i.atLevel_base D hp hf, R.fixed, R.hit_class hh]

end Place

/-- Isolate the maximal active conductor by a linear test killing every smaller
one. For conductor one the test can simply be the identity. -/
theorem top_sum (x : I → Index) (c : I → ℂ)
    (h : (∑ i, c i • D.endpointBase (x i)) = 0)
    (hm : ∀ i, c i ≠ 0 → (x i).f ≤ m) (L : V →ₗ[ℂ] U)
    (hz : ∀ i, (x i).f < m → L (D.endpointBase (x i)) = 0) :
    (∑ i : {i // (x i).f = m}, c i.val • L (D.endpointBase (x i.val))) = 0 := by
  have ht := congrArg L h
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => (x i).f = m),
    map_add, map_sum, map_sum, map_zero] at ht
  simp only [map_smul] at ht
  have he : (∑ i : {i // ¬(x i).f = m}, c i.val • L (D.endpointBase (x i.val))) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : c i.val = 0
    · rw [hi, zero_smul]
    · rw [hz _ (lt_of_le_of_ne (hm i.val hi) i.property), smul_zero]
  rw [he, add_zero] at ht
  exact ht

/-- The maximal conductor block is detected at the primitive places, without
assuming a rank formula for it. -/
theorem top_detect [NeZero m] (hs : Supplied D q.val m) (x : I → Index)
    (hx : Function.Injective x) (he : ∀ i, (x i).Endpoint)
    (hp : ∀ i, (x i).prime = q) (hk : ∀ i, (x i).k = k)
    (hf : ∀ i, (x i).f = m) (c : I → ℂ)
    (ht : ∀ R : Place D q.val m, (∑ i, c i • D.valuation R.r (D.endpointBase (x i))) = 0) :
    ∀ i, c i = 0 := by
  apply hs.detect_all (fun i => (x i).atLevel (hf i)) (fun i => (x i).h)
    (fun i => (x i).boundary_h (he i)) (fun i => (x i).primitive_level (hf i))
    (level_injective x hx he hp hk hf) c
  intro j s R hh
  have hv := (R.reduces j s).mpr hh
  refine (mul_eq_zero.mp ?_).resolve_right hv
  rw [equation, sum_mul]
  have hR := ht R
  have ha (i) := R.hit_base (x i) (hp i) (hf i) hh
  simp only [ha, smul_eq_mul, mul_assoc] at hR ⊢
  exact hR

end Boundary

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
