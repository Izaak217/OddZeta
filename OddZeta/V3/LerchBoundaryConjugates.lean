module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchRotationRealizes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Quadratic conjugation in the endpoint rank test · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Boundary

open Finset
open scoped Classical

open ZMod Ordinary Primitive Damping


variable {V P : Type} [AddCommGroup V] [Module ℂ V] {D : Places V P}

/-- Negating a nonzero algebraic number leaves its bracket unchanged. -/
theorem negate_bracket (D : Places V P) (x : AlgNumbers) (hx : x ≠ 0) :
    D.v ((-x : AlgNumbers) : ℂ) = D.v (x : ℂ) := by
  have h₀ : (x : ℂ) ≠ 0 := fun h ↦ hx (Subtype.ext h)
  have h := IsBracket.pow D.bracket (neg_mem x.property) (neg_ne_zero.mpr h₀) 2
  rw [neg_sq,IsBracket.pow D.bracket x.property h₀] at h
  exact (smul_right_inj (by norm_num : ((2 : ℕ) : ℂ) ≠ 0)).mp h.symm

/-- The genuine quadratic automorphism exchanges the two linear factors
up to a harmless minus sign. -/
theorem quadratic_conjugates (U : Universal D.v) (q : Nat.Primes) : Conjugates D q := by
  obtain ⟨σ,hσ⟩ := flip q (e := 1) (N := 2) rfl
  rw [pow_one] at hσ
  obtain ⟨L,hL⟩ := Rotation.realizes U σ
  let R := (rad q.val 2)⁻¹
  have hr : (R : ℂ) = (Real.sqrt q.val : ℂ) := by
    change (radial q.val 2)⁻¹ = _
    rw [radial_two,inv_inv]
  have hs : σ R = -R := by unfold R; rw [map_inv₀,hσ,inv_neg]
  have hn : R ^ 2 ≠ 1 := by
    rw [show R ^ 2 = q.val from Rotation.reciprocal_pow q 2]
    exact_mod_cast q.property.ne_one
  have ha : R - 1 ≠ 0 := fun h ↦ hn (by rw [sub_eq_zero.mp h,one_pow])
  have hb : R + 1 ≠ 0 := fun h ↦ hn (by rw [eq_neg_iff_add_eq_zero.mpr h]; norm_num)
  refine ⟨L,hL.prime q,?_,?_⟩
  · rw [← hr]
    change L (D.v ((R - 1 : AlgNumbers) : ℂ)) = D.v ((R + 1 : AlgNumbers) : ℂ)
    rw [hL _ ha,map_sub,map_one,hs,show -R - 1 = -(R + 1) by ring,negate_bracket D _ hb]
  · rw [← hr]
    change L (D.v ((R + 1 : AlgNumbers) : ℂ)) = D.v ((R - 1 : AlgNumbers) : ℂ)
    rw [hL _ hb,map_add,map_one,hs,show -R + 1 = -(R - 1) by ring,negate_bracket D _ ha]

end OddZeta.V3.Lerch.Boundary
end

#lint+ docBlameThm
