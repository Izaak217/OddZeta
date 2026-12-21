module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveParity
public import OddZeta.V3.LerchPrimitiveTransport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rigidity on multiples of four in an odd-period band · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {L Q e d : ℕ} [NeZero e] [NeZero L] [NeZero Q] {q : Nat.Primes} {n : Bool}

/-- The finite gcd restrictions which suffice for propagation from the
multiples of four. -/
def SmallGCD (e L : ℕ) : Prop :=
  4 ∣ L ∧ e % 2 = 1 ∧ ∀ v : ZMod L, ¬4 ∣ v.val →
    13 * v.val.gcd L ≤ 6 * e ∧ (¬2 ∣ v.val → 13 * v.val.gcd L ≤ 3 * e)

/-- All relevant moduli here are finite. -/
instance (e L : ℕ) [NeZero L] : Decidable (SmallGCD e L) := by
  unfold SmallGCD
  infer_instance

namespace Chart.Solution

variable {C : Chart e L Q} (S : C.Solution q)

/-- If a logarithmic solution vanishes on all multiples of four it
vanishes identically. The two parities are weighted differently in
the maximum to use the full reflected coefficient estimates. -/
theorem rigidity (hs : SmallGCD e L) (hz : ∀ v : ZMod L, 4 ∣ v.val → S.V v = 0) :
    ∀ v, S.V v = 0 := by
  obtain ⟨hL,he,hg⟩ := hs
  have ho := Nat.odd_iff.mpr he
  obtain ⟨v,_,hv⟩ := exists_max_image univ
    (fun v : ZMod L => ‖S.V v‖ / allowance v.val) univ_nonempty
  let Y := ‖S.V v‖ / allowance v.val
  have hY : 0 ≤ Y := div_nonneg (norm_nonneg _) (allowance_pos _).le
  have hb (w : ZMod L) : ‖S.V w‖ ≤ Y * allowance w.val :=
    (div_le_iff₀ (allowance_pos _)).mp (hv w (mem_univ w))
  have hu : Y * allowance v.val = ‖S.V v‖ := div_mul_cancel₀ _ (allowance_pos _).ne'
  suffices h : Y = 0 by
    intro w
    have ht := hb w
    rw [h,zero_mul] at ht
    exact norm_le_zero_iff.mp ht
  by_cases h4 : 4 ∣ v.val
  · unfold Y
    rw [hz _ h4,norm_zero,zero_div]
  obtain ⟨ht,ht'⟩ := hg v h4
  by_cases h2 : 2 ∣ v.val
  · have hi := S.improve_even ho hL hY hb hz v h2 h4 ht
    rw [allowance, ite_eq_left h2, mul_one] at hu
    linarith
  · have hi := S.improve_odd ho hL hY hb v h2 (ht' h2)
    rw [allowance, ite_eq_right h2] at hu
    linarith

/-- A sign action fixing every multiple of four fixes the whole array. -/
theorem signed_symmetry (hs : SmallGCD e L) (ht : Transport q.val e L d n)
    (hf : ∀ v : ZMod L, 4 ∣ v.val → v * (d : ZMod L) = v) (v : ZMod L) :
    S.V v = scalar n ^ v.val * S.V (v * (d : ZMod L)) := by
  obtain ⟨S',hw⟩ := S.difference ht
  apply sub_eq_zero.mp
  rw [← hw v]
  apply S'.rigidity hs _ v
  intro r hr
  have h : scalar n ^ r.val = 1 := by
    cases n
    · exact one_pow _
    · exact (even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) hr)).neg_one_pow
  rw [hw r, hf r hr, h, one_mul, sub_self]

end Chart.Solution

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
