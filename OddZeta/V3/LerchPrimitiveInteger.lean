module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveBilateralSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The actual two-sided frequency equation at each conjugate · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {V P : Type} [AddCommGroup V] [Module ℂ V] {J : Finset Index}
    {D : Places V P} {e : ℕ} [NeZero e]

/-- The phase of a conjugate of the positive damping radical is a root
of unity whose e-th power is the quadratic sign. -/
theorem split_root (q : Nat.Primes) {t : ℂ} (ht : t ^ (2*e) = (q.val : ℂ)⁻¹) :
    ∃ γ : ℂ, t = radial q.val (2*e) * γ ∧ ‖γ‖ = 1 ∧ (γ ^ e = 1 ∨ γ ^ e = -1) := by
  let r := radial q.val (2*e)
  have hr : r ≠ 0 := radial_ne_zero q.property.one_lt _
  have he : (t / r) ^ (2*e) = 1 := by
    rw [div_pow,ht,show r ^ (2*e) = (q.val : ℂ)⁻¹ from radial_pow _ _,
      div_self (inv_ne_zero (Nat.cast_ne_zero.mpr q.property.ne_zero))]
  refine ⟨t/r,(mul_div_cancel₀ _ hr).symm,?_,?_⟩
  · exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne (2*e))).mp (by
      rw [← norm_pow,he,norm_one])
  · rw [← sq_eq_one_iff,← pow_mul,Nat.mul_comm,he]

namespace Failure

variable (R : Failure J D.v)

/-- The absolute logarithm expansion of the projected relation on every
nonzero residue progression, with both signs written as integer powers. -/
theorem integer_equation (H : Ordinary.Archimedean D) (u : (ZMod R.Q)ˣ) :
    ∃ γ : ℂ, ‖γ‖ = 1 ∧ (γ ^ R.e = 1 ∨ γ ^ R.e = -1) ∧
      ∀ g : ℕ, 0 < g → g < R.e →
        HasSum (fun k : ℤ ↦ bilateral (radial R.q.val (2 * R.e)) γ R.B.w u.val
          (R.e * k + g)) 0 := by
  obtain ⟨t,ht,hL⟩ := R.equation H u
  obtain ⟨γ,rfl,hγ,hs⟩ := split_root R.q ht
  refine ⟨γ,hγ,hs,fun g hg hge ↦ ?_⟩
  exact bilateral_hasSum (by simp [radial]) hγ
    (root_norm R.q R.e _ ht).2.1 _ _ hge (hL g hg hge)

end Failure

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
