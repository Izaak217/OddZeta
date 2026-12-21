module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveEvenActions
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reduction to the even profile and its alternating part · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {M e Q d d' h : ℕ} [NeZero (2 * M)] [NeZero e] [NeZero Q]
    {q : Nat.Primes} {n : Bool} {B : ℂ} {I : Type} [Fintype I]
    {x : I → Index} {c : I → ℂ} {J : Finset Index}

/-- The sign evaluated on an odd index is independent of that index. -/
theorem scalar_odd {k : ℕ} (hk : k % 2 = 1) (n : Bool) : scalar n ^ k = scalar n := by
  cases n
  · exact one_pow _
  · exact (Nat.odd_iff.mpr hk).neg_one_pow

/-- The sign evaluated on an even index is positive. -/
theorem scalar_even {k : ℕ} (hk : k % 2 = 0) (n : Bool) : scalar n ^ k = 1 := by
  cases n
  · exact one_pow _
  · exact (Nat.even_iff.mpr hk).neg_one_pow

/-- All odd coefficients have disappeared. On the even part only the
constant can contribute away from multiples of four. -/
structure Reduced (M : ℕ) (V : ZMod (2 * M) → ℂ) (B : ℂ) : Prop where
  /-- Zero at every odd residue. -/
  odd : ∀ v : ZMod (2 * M), v.val % 2 = 1 → V v = 0
  /-- Constant on the even but not doubly even residues. -/
  low : ∀ v : ZMod (2 * M), v.val % 4 = 2 → V v = B
  /-- The centered part changes sign under the half-turn. -/
  pair : ∀ v : ZMod (2 * M), v.val % 2 = 0 → V v + V (v + (M : ZMod (2*M))) = 2 * B

namespace Chart.Solution

variable {C : Chart e (2 * M) Q} (S : C.Solution q)

/-- On the odd residues, either the first action sends both antipodes
to the known constant class or its square exchanges the antipodes. -/
theorem odd_constant (hs : EvenData M e) (ht : EvenActions q.val M e d d' n)
    (hp : HalfProfile M S.V 1 B h) (v : ZMod (2 * M)) (hv : v.val % 2 = 1) :
    S.V v = B := by
  have hact (r : ZMod (2 * M)) (hr : r.val % 2 = 1) :
      S.V r = scalar n * S.V (r * (d : ZMod (2*M))) := by
    rw [S.signed_symmetry hs.1 ht.1 (fun w hw => ((ht.2.2.1 w).1 hw).1) r,
      scalar_odd hr]
  have hu (r : ZMod (2 * M)) (hr : r.val % 2 = 1) :=
    ((ht.2.2.1 r).2.2 hr).1
  have hh := hp.parity
  suffices he : S.V v = S.V (v + (M : ZMod (2*M))) by
    have hpair := hp.pair v hv
    linear_combination (he + hpair) / 2
  rcases ht.2.2.2 with hswap | hsquare
  · have h' := (hs.2.2.2.2.2.2 v).2.1
    have hv' : (v + (M : ZMod (2*M))).val % 2 = 1 := by omega
    by_cases he : v.val % 4 = h % 4
    · exact (hp.constant _ he).trans (hp.constant _ (h'.trans he)).symm
    have hv₁ := hswap v hv
    have hv₂ := hswap _ hv'
    have hu₁ := hu v hv
    have hu₂ := hu _ hv'
    rw [hact v hv,hact _ hv',hp.constant _ (by omega),hp.constant _ (by omega)]
  · have hh' : scalar n * scalar n = 1 := by
      cases n
      · exact one_mul (1 : ℂ)
      · exact neg_one_mul (-1 : ℂ) |>.trans (neg_neg _)
    rw [hact v hv, hact _ (hu v hv), hsquare v hv, ← mul_assoc, hh', one_mul]

/-- The second, negative-sign action removes the odd constant. -/
theorem odd_zero (hs : EvenData M e) (ht : EvenActions q.val M e d d' n)
    (hp : HalfProfile M S.V 1 B h) (v : ZMod (2 * M)) (hv : v.val % 2 = 1) :
    S.V v = 0 := by
  have hd := S.signed_symmetry hs.1 ht.2.1 (fun w hw => ((ht.2.2.1 w).1 hw).2) v
  have hp' := ((ht.2.2.1 v).2.2 hv).2
  rw [scalar_odd hv, S.odd_constant hs ht hp _ hp', show scalar true = (-1 : ℂ) from rfl] at hd
  have hu := S.odd_constant hs ht hp v hv
  linear_combination (hd + hu) / 2

/-- The first action pairs off the coefficients in the class two modulo
four. No assumption on the shift modulo four is needed here. -/
theorem even_low (hs : EvenData M e) (ht : EvenActions q.val M e d d' n)
    (hp : HalfProfile M S.V 0 B h) (v : ZMod (2 * M)) (hv : v.val % 4 = 2) :
    S.V v = B := by
  have hh : v.val % 2 = 0 := by omega
  have hd := S.signed_symmetry hs.1 ht.1 (fun w hw => ((ht.2.2.1 w).1 hw).1) v
  rw [scalar_even hh, one_mul, (ht.2.2.1 v).2.1 hv] at hd
  have hpair := hp.pair v hh
  linear_combination (hd + hpair) / 2

end Chart.Solution

/-- The remaining logarithm equations reduce to a single even vector
with an explicit alternating part. -/
theorem Band.reduced (B : Band J q e M Q x c) (C : Chart e (2 * M) Q)
    (S : C.Solution q) (hw : S.w = B.w) (hr : EvenRows q.val M e)
    (hf : ∀ i, EvenSupport M (x i).f) :
    ∃ z : ℂ, Reduced M S.V z := by
  obtain ⟨hs, d, d', n, ht⟩ := hr.data
  have hm := dvd_trans (by decide : 2 ∣ 4) hs.2.2.1
  have ho := Nat.odd_iff.mpr hs.1.2.1
  obtain ⟨z,h,h₀⟩ := B.half_profile C S hw hm ho hf 0 (by decide)
  obtain ⟨z',h',h₁⟩ := B.half_profile C S hw hm ho hf 1 (by decide)
  exact ⟨z,S.odd_zero hs ht h₁,S.even_low hs ht h₀,h₀.pair⟩

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
