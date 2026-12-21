module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveSequence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Parity constraints for the residue coordinates · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {M h n e : ℕ}

/-- A common shift and the step twice the period cover exactly one
of the two parity classes. -/
theorem reach [NeZero (2 * M)] (hc : e.Coprime (2 * M)) (r : ZMod (2 * M))
    (hr : h % 2 = r.val % 2) :
    ∃ n : ℕ, ((h + 2 * e * n : ℕ) : ZMod (2 * M)) = r := by
  let b := r - (h : ZMod (2 * M))
  have he : ((h + b.val : ℕ) : ZMod (2 * M)) = (r.val : ZMod (2 * M)) := by
    rw [Nat.cast_add, natCast_zmod_val, natCast_zmod_val]
    exact add_sub_cancel _ _
  have hd := reduce_mod he (dvd_mul_right 2 _)
  have hb : 2 ∣ b.val := by omega
  let u := ((ZMod.isUnit_iff_coprime e (2 * M)).mpr hc).unit
  let t := (b.val / 2 : ℕ)
  refine ⟨((u⁻¹).val * (t : ZMod (2 * M))).val, ?_⟩
  have ht : 2 * (t : ZMod (2 * M)) = b := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat,natCast_zmod_val] using
      congrArg (Nat.cast : ℕ → ZMod (2 * M)) (Nat.mul_div_cancel' hb)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, natCast_zmod_val]
  change _ + 2 * u.val * ((u⁻¹).val * (t : ZMod (2 * M))) = r
  rw [← mul_assoc, mul_assoc (2 : ZMod (2 * M)), Units.mul_inv, mul_one, ht]
  exact add_sub_cancel _ _

/-- An increment by the half conductor is precisely the half-turn
of the residue coordinates in an odd-period chart. -/
theorem reach_half (hM : 2 ∣ M) (he : Odd e) (n h : ℕ) :
    ((h + 2 * e * (n + M / 2) : ℕ) : ZMod (2 * M)) =
      ((h + 2 * e * n : ℕ) : ZMod (2 * M)) + (M : ZMod (2 * M)) := by
  obtain ⟨u,hu⟩ := he
  have hk : 2 * e * (M / 2) = 2 * M * u + M := by
    rw [mul_comm 2 e, mul_assoc, Nat.mul_div_cancel' hM, hu]
    ring
  rw [mul_add, hk, ← add_assoc, Nat.cast_add, Nat.cast_add, Nat.cast_add,
    Nat.cast_mul (2 * M), ZMod.natCast_self, zero_mul, zero_add]

/-- The even profile arguments correspond to one residue modulo four. -/
theorem reach_four [NeZero (2 * M)] (hM : 2 ∣ M) (he : Odd e) {r : ZMod (2 * M)}
    (hr : ((h + 2 * e * n : ℕ) : ZMod (2 * M)) = r)
    (hr' : h % 4 = r.val % 4) : 2 ∣ n := by
  have hm : 4 ∣ 2 * M := by obtain ⟨k,hk⟩ := hM; omega
  have ht := reduce_mod (hr.trans (natCast_zmod_val r).symm) hm
  obtain ⟨u,hu⟩ := he
  rw [hu, show 2 * (2 * u + 1) * n = 4 * (u * n) + 2 * n by ring] at ht
  omega

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
