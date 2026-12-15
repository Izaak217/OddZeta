module

import Batteries.Tactic.Lint
public import OddZeta.SearchBox
public import OddZeta.SearchDecision
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchInverse · v0.3.1

Rational two-coordinate inversion on an integral box, followed by exact validation.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

open Kernel

namespace Box

/-- Recover an order in the indicated parity class by bisection. -/
def seekOrder (b : Box) (x y : ℚ) (s : ℕ) : ℕ :=
  2 * bisect (fun i => orderChoice x y (b.left-1) (b.right-1) (2*i+s))
    (b.lo/2) (b.hi/2) + s

/-- After the order search, recover the start by a second bisection. -/
def trial (b : Box) (x y : ℚ) (s : ℕ) : ℕ × ℕ :=
  let n := b.seekOrder x y s
  (n, bisect (fun j => sign (-diffA x n j)) (b.left-1) (b.right-1) + 1)

/-- The comparison at a trial order of the target parity. -/
theorem parity_test {b : Box} {n t : ℕ} (h : b.Inside n (t+1)) (i : ℕ) :
    orderChoice (R 0 (t+1) n) (R 1 (t+1) n) (b.left-1) (b.right-1) (2*i+n%2) =
      compare (n/2) i := by
  have hs : (-1:ℝ)^(2*i+n%2) = (-1:ℝ)^n := by
    rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two n,
      show (2*i+n%2)%2 = n%2 by omega]
  unfold Inside at h
  rw [orderChoice_spec hs (by omega) (by omega)]
  rcases lt_trichotomy (n/2) i with hi | hi | hi
  · rw [Nat.compare_eq_lt.mpr hi, Nat.compare_eq_lt.mpr (by omega)]
  · rw [Nat.compare_eq_eq.mpr hi, Nat.compare_eq_eq.mpr (by omega)]
  · rw [Nat.compare_eq_gt.mpr hi, Nat.compare_eq_gt.mpr (by omega)]

/-- The parity trial corresponding to the true input always finds it. -/
theorem trial_spec {b : Box} (hb : b.Valid) {n N : ℕ} (h : b.Inside n N) :
    b.trial (R 0 N n) (R 1 N n) (n%2) = (n,N) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hb.2.2.1.trans_le h.2.2.1).ne'
  have ht := parity_test h
  unfold Inside at h
  have he : b.seekOrder (R 0 (t+1) n) (R 1 (t+1) n) (n%2) = n := by
    rw [seekOrder, bisect_spec (by omega) (by omega) ht]
    omega
  simp only [trial, he]
  rw [bisect_spec (by omega) (by omega) (startChoice_spec n t)]

/-- Try both parities. Verify the rational rows, the box, the global region
and the exact denominator ceiling before accepting a decoded point. -/
def invert (b : Box) (x y : ℚ) : Finset (ℕ × ℕ) :=
  ({b.trial x y 0, b.trial x y 1} : Finset (ℕ × ℕ)).filter fun z =>
    b.admissible z.1 z.2 = true ∧ row 0 z.1 z.2 = x ∧ row 1 z.1 z.2 = y

/-- A complete description of the output, including the empty-box case. -/
theorem mem_invert {b : Box} (hb : b.Valid) {n N : ℕ} {x y : ℚ} :
    (n,N) ∈ b.invert x y ↔ b.admissible n N = true ∧ R 0 N n = x ∧ R 1 N n = y := by
  rw [invert, mem_filter]
  simp only [row_eq]
  refine ⟨fun h => h.2, fun h => ⟨?_,h⟩⟩
  obtain ⟨ha,rfl,rfl⟩ := h
  have he := trial_spec hb ((admissible_iff _ _ _).mp ha).1.1
  rcases (show n%2 = 0 ∨ n%2 = 1 by omega) with h | h
  · rw [h] at he
    exact mem_insert.mpr (.inl he.symm)
  · rw [h] at he
    exact mem_insert.mpr (.inr (mem_singleton.mpr he.symm))

/-- Even spurious decodings result in at most one validated output per box. -/
theorem invert_card {b : Box} (hb : b.Valid) (x y : ℚ) : (b.invert x y).card ≤ 1 := by
  apply card_le_one.mpr
  rintro ⟨n,N⟩ ha ⟨k,M⟩ hb'
  obtain ⟨ha,h₁,h₂⟩ := (mem_invert hb).mp ha
  obtain ⟨hb',h₃,h₄⟩ := (mem_invert hb).mp hb'
  have hN := hb.2.2.1.trans_le ((admissible_iff _ _ _).mp ha).1.1.2.2.1
  have hM := hb.2.2.1.trans_le ((admissible_iff _ _ _).mp hb').1.1.2.2.1
  exact Prod.ext_iff.mpr (rows_injective hN hM (h₁.trans h₃.symm) (h₂.trans h₄.symm))

end Box

end OddZeta.Search

#lint+ docBlameThm
