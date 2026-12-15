module

import Batteries.Tactic.Lint
public import OddZeta.RaysDivisible
public import OddZeta.UnitSieve
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysRestricted · v0.3.1

The simultaneous unit condition recovers exactly the prescribed
prime parts on the genuine rounded rows.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Filter Finset Curve Topology


open Asym Real


open Witness

variable {ι : Type} {X D : ℕ} {P : ι → ℕ} {S : Finset Nat.Primes}
    {u : ℕ → ι → ℝ} {h : ι → ℝ}

/-- Combine the prescribed index and error parts into a single function. -/
theorem parts_supported (hD : sPart S D = D) (hP : ∀ i, sPart S (P i) = P i)
    (l : Option ι) : sPart S (l.elim D P) = l.elim D P := by
  cases l with
  | none => exact hD
  | some i => exact hP i

/-- Equality of the entire row sets after applying the arithmetic unit restriction. -/
theorem restricted_rows (hx : 0 < X) (hD : sPart S D = D)
    (hP : ∀ i, sPart S (P i) = P i) (hh : ∀ i, h i ≤ 1/2)
    (hn : ∀ n : ℕ, X ≤ n → ∀ i, round (u n i) ≠ 0) :
    Units.restrict S (fun l => l.elim D P) (divisibleRows u X D P h) =
      rows S u X D P h := by
  classical
  ext z
  rw [Units.mem_restrict,mem_rows hh]
  constructor
  · rintro ⟨hz,hm⟩
    obtain ⟨hl,hr,hd,ht⟩ := (mem_divisibleRows hh).mp hz
    exact ⟨hl,hr,(Units.mask_iff (parts_supported hD hP) hd
      (divisibleRows_nonzero hx hn hz)).mp hm,ht⟩
  · rintro ⟨hl,hr,hpart,ht⟩
    have hd : dividesRow D P z := by
      intro l
      apply Int.natCast_dvd.mpr
      rw [← hpart l]
      exact sPart_dvd _ _
    have hz := (mem_divisibleRows hh).mpr ⟨hl,hr,hd,ht⟩
    exact ⟨hz,(Units.mask_iff (parts_supported hD hP) hd
      (divisibleRows_nonzero hx hn hz)).mpr hpart⟩

/-- The arithmetic survivors have exactly the count on genuine phase indices. -/
theorem restricted_survivors (G : Finset (Option ι × Option ι))
    (hx : 0 < X) (hD : sPart S D = D) (hP : ∀ i, sPart S (P i) = P i)
    (hh : ∀ i, h i ≤ 1/2) (hn : ∀ n : ℕ, X ≤ n → ∀ i, round (u n i) ≠ 0) :
    (survivors G (Units.restrict S (fun l => l.elim D P)
      (divisibleRows u X D P h))).card = (graphRows G S u X D P h).card := by
  rw [restricted_rows hx hD hP hh hn,survivors_card]

end OddZeta.GraphSieve
end

#lint+ docBlameThm
