module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightDistributions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact fiber criterion on arbitrary composite levels · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


namespace Dist

open Character.Distribution


variable {N m k : ℕ} [NeZero N] [NeZero m] [NeZero k]

/-- Membership in the image of multiplication by k is divisibility of
the canonical representative, even at repeated prime factors. -/
theorem mul_dvd (x : ZMod (m*k)) :
    k ∣ ((k : ZMod (m*k))*x).val := by
  obtain ⟨⟨a,j⟩,rfl⟩ := (lift_bijective (m := m) (k := k)).2 x
  rw [mul_lift,multiple_val]
  exact dvd_mul_right _ _

/-- Transfer is the restriction of the original function to the multiples,
extended by zero off the image. -/
theorem transfer_ite {f : ZMod (m*k) → ℂ} (hf : f ∈ space (m*k)) (x : ZMod (m*k)) :
    transfer k f x = if k ∣ x.val then f x else 0 := by
  split_ifs with h
  · obtain ⟨j,hj⟩ := h
    have he : x = k * (j : ZMod (m*k)) := by
      rw [← Nat.cast_mul,← hj,ZMod.natCast_zmod_val]
    rw [he,hf.2 k (dvd_mul_left _ _)]
  · apply sum_eq_zero
    intro y _
    have hn : (k : ZMod (m*k))*y ≠ x := fun he ↦ h (he ▸ mul_dvd y)
    rw [ite_eq_right hn]

/-- Oddness forces the zero fiber relation, including at level one. -/
theorem transfer_zero {f : ZMod N → ℂ} (hf : Function.Odd f) (r : ℕ) :
    transfer r f 0 = f 0 := by
  have h0 := hf 0
  rw [neg_zero] at h0
  have he : transfer r f 0 = -(transfer r f 0) := by
    rw [transfer,← sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun x ↦ ?_
    simp only [Equiv.neg_apply,mul_neg,neg_eq_zero,hf x,neg_ite,neg_neg,neg_zero]
  have hz (z : ℂ) (h : z = -z) : z = 0 := by
    have h' : (2 : ℂ)*z = 0 := by rw [two_mul,← eq_neg_iff_add_eq_zero]; exact h
    exact (mul_eq_zero.mp h').resolve_left two_ne_zero
  rw [hz _ he,hz _ h0]

/-- For an odd family, it suffices to prove a lift formula at strictly
nonzero residues. No value of Gamma at zero is ever needed. -/
theorem of_lifts (F : ∀ n : ℕ, ZMod n → ℂ)
    (ho : ∀ n [NeZero n], Function.Odd (F n))
    (hs : ∀ m k [NeZero m] [NeZero k], ∀ a : ZMod m, a ≠ 0 →
      (∑ j : ZMod k, F (m*k) (lift (a,j))) = F (m*k) (multiple k a)) :
    F N ∈ space N := by
  refine ⟨ho N,?_⟩
  intro r hr x
  obtain ⟨s,he⟩ := hr
  rw [mul_comm] at he
  subst N
  have : NeZero s := ⟨left_ne_zero_of_mul (NeZero.ne (s*r))⟩
  have : NeZero r := ⟨right_ne_zero_of_mul (NeZero.ne (s*r))⟩
  obtain ⟨⟨a,j⟩,rfl⟩ := (lift_bijective (m := s) (k := r)).2 x
  rw [mul_lift]
  by_cases ha : a = 0
  · rw [ha,show multiple r (0 : ZMod s) = 0 by simp [multiple],transfer_zero (ho _)]
  · rw [transfer_eq,hs s r a ha]

end Dist


end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
