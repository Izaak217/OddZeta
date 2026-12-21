module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveProfiles
public import OddZeta.V3.LerchPrimitiveChart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Parameterizing every residue profile by a positive shift · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {e M Q N : ℕ} [NeZero e] [NeZero Q] [NeZero N] {q : Nat.Primes}
    {I : Type} [Fintype I] {J : Finset Index} {x : I → Index} {c : I → ℂ}

/-- Positive representatives of a residue, using N for the zero class. -/
theorem positive_class (v : ZMod N) : ∃ h : ℕ, 0 < h ∧ h ≤ N ∧ (h : ZMod N) = v := by
  by_cases h : v.val = 0
  · exact ⟨N, NeZero.pos _, le_rfl, by rw [natCast_self]; simpa [h] using ZMod.natCast_zmod_val v⟩
  · exact ⟨v.val, Nat.pos_of_ne_zero h, v.val_lt.le, natCast_zmod_val v⟩

omit [NeZero N] in
/-- Reduction of equal natural residue classes to a divisor. -/
theorem reduce_cast {a b d : ℕ} (h : (a : ZMod N) = b) (hd : d ∣ N) :
    (a : ZMod d) = b := by
  have ht := congrArg (ZMod.castHom hd (ZMod d)) h
  rwa [map_natCast, map_natCast] at ht

omit [NeZero N] in
/-- Recover an ordinary congruence from a residue equality. -/
theorem reduce_mod {a b d : ℕ} (h : (a : ZMod N) = b) (hd : d ∣ N) :
    a % d = b % d := (ZMod.natCast_eq_natCast_iff _ _ _).mp (reduce_cast h hd)

/-- On any chosen parity, the array in the CRT chart is precisely the
primitive-character profile at one positive shift. -/
theorem Band.sequence (B : Band J q e M Q x c) (C : Chart e (2 * M) Q)
    (S : C.Solution q) (hw : S.w = B.w) (r : ZMod (2 * M)) :
    ∃ h : ℕ, 0 < h ∧ h ≤ 2 * e ∧ h % 2 = r.val % 2 ∧
      ∀ n : ℕ, S.V ((h + 2 * e * n : ℕ) : ZMod (2 * M)) = profile (2 * e) x c h n := by
  have : NeZero (2 * M) := ⟨fun h => NeZero.ne Q (by rw [B.full', h, mul_zero])⟩
  obtain ⟨h,h₀,h₁,hc⟩ := positive_class ((C.lift r).val : ZMod (2 * e))
  have hf : ((C.lift r).val : ZMod e) = C.s := by
    rw [← map_natCast C.first, natCast_zmod_val, C.first_lift]
  have hr : ((C.lift r).val : ZMod (2 * M)) = (r.val : ZMod (2 * M)) := by
    rw [← map_natCast C.last, natCast_zmod_val, C.last_lift, natCast_zmod_val]
  refine ⟨h,h₀,h₁, (reduce_mod hc (dvd_mul_right 2 _)).trans (reduce_mod hr (dvd_mul_right 2 _)), ?_⟩
  intro n
  have hphase : C.first ((h + 2 * e * n : ℕ) : ZMod Q) = C.s := by
    rw [map_natCast,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,natCast_self,
      mul_zero,zero_mul,add_zero,reduce_cast hc (dvd_mul_left e _),hf]
  have hvalue := S.value hphase
  rw [map_natCast, hw] at hvalue
  exact hvalue.symm.trans (total_transform B.full x c B.level B.divides h h₀ h₁ n)

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
