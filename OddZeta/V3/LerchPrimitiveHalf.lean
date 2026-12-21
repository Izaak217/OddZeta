module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveReach
public import OddZeta.V3.LerchPrimitiveAntipode
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The half-period equations on each of the two parities · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {M e Q : ℕ} [NeZero (2 * M)] [NeZero e] [NeZero Q] {I : Type} [Fintype I]
    {x : I → Index} {c : I → ℂ} {J : Finset Index} {q : Nat.Primes}

/-- At one parity, the opposite terms add to twice B and one class
modulo four already equals B. -/
structure HalfProfile (M : ℕ) (V : ZMod (2 * M) → ℂ) (a : ℕ) (B : ℂ) (h : ℕ) : Prop where
  /-- Parity of the chosen shift. -/
  parity : h % 2 = a
  /-- Exact cancellation at antipodes. -/
  pair : ∀ r : ZMod (2 * M), r.val % 2 = a → V r + V (r + (M : ZMod (2*M))) = 2 * B
  /-- Vanishing of every nonconstant contribution at one class modulo four. -/
  constant : ∀ r : ZMod (2 * M), r.val % 4 = h % 4 → V r = B

/-- All actual primitive-character profiles satisfy the two exact
half-period constraints after the suborder test. -/
theorem Band.half_profile (B : Band J q e M Q x c) (C : Chart e (2 * M) Q)
    (S : C.Solution q) (hw : S.w = B.w) (hM : 2 ∣ M) (he : Odd e)
    (hf : ∀ i, EvenSupport M (x i).f) (a : ℕ) (ha : a < 2) :
    ∃ z h, HalfProfile M S.V a z h := by
  obtain ⟨h,_,_,hh,hseq⟩ := B.sequence C S hw (a : ZMod (2 * M))
  have hm : a < 2 * M := by have ht := NeZero.pos (2 * M); omega
  rw [val_natCast, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt ha] at hh
  refine ⟨profile (2 * e) x c h 0, h, hh, ?_, ?_⟩
  · intro r hr
    obtain ⟨n,hn⟩ := reach C.coprime r (hh.trans hr.symm)
    have hn' := hseq (n + M / 2)
    rw [reach_half hM he, hn] at hn'
    have ht := hseq n
    rw [hn] at ht
    rw [ht,hn']
    exact profile_pair hf hM h n
  · intro r hr
    obtain ⟨n,hn⟩ := reach C.coprime (h := h) r (by omega)
    have ht := hseq n
    rw [hn] at ht
    exact ht.trans (profile_even hf _ (reach_four hM he hn hr.symm))

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
