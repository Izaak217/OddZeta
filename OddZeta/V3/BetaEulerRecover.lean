module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEulerOddSum
public import OddZeta.V3.LevelMotionValues
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEulerRecover · v3.0.0

Triangular elimination on any vector space. One proof applies to
both the polynomial presentation and the linear span modulo constants.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.LevelMotion

open Beta Beta.Euler Finset

variable {n : ℕ} {D : Type} [LinearOrder D]
variable {R W : Type*} [Field R] [CharZero R] [AddCommGroup W] [Module R W]


omit [CharZero R] in
/-- A submodule contains the last summand once it contains the total
and all the other summands. -/
theorem sum_last {ι : Type*} [DecidableEq ι] {S : Finset ι} {j : ι}
    {M : Submodule R W} {f : ι → W} (hj : j ∈ S) (hs : ∑ i ∈ S, f i ∈ M)
    (h : ∀ i ∈ S, i ≠ j → f i ∈ M) : f j ∈ M := by
  have he : ∑ i ∈ S.erase j, f i ∈ M := M.sum_mem
    (fun i hi => h i (mem_erase.mp hi).2 (mem_erase.mp hi).1)
  simpa only [sum_erase_eq_sub hj,sub_sub_cancel] using M.sub_mem hs he

/-- Division by two descends a doubled membership. -/
theorem of_twice {M : Submodule R W} {x : W} (h : x+x ∈ M) : x ∈ M := by
  rw [← two_smul R] at h
  simpa only [inv_smul_smul₀ (two_ne_zero : (2:R) ≠ 0)] using M.smul_mem (2:R)⁻¹ h

omit [CharZero R] [LinearOrder D] in
/-- Reversing a pole direction recovers the omitted value. -/
theorem reverse_mem {M : Submodule R W} {f : D → D → Slot n → W}
    (hd : ∀ i j k, f i j k - f j i (opposite k) ∈ M)
    {i j : D} {k : Slot n} (h : f j i (opposite k) ∈ M) : f i j k ∈ M := by
  simpa only [sub_add_cancel] using M.add_mem (hd i j k) h

omit [CharZero R] in
/-- The unrecorded direction on a strictly ordered pair is obtained
from the sum over odd labels. -/
theorem forward_mem {M : Submodule R W} {f : D → D → Slot n → W}
    (hr : ∀ i j k, Valid n (i,j,k) → f i j k ∈ M)
    (ho : Even n → ∀ i j, ∑ k ∈ oddRotations n, f i j k ∈ M)
    {i j : D} (hij : i < j) (k : Slot n) : f i j k ∈ M := by
  by_cases h : Odd n ∨ 2 ≤ index k
  · exact hr i j k (.inl ⟨hij,h⟩)
  have he : Even n := Nat.not_odd_iff_even.mp (fun u => h (.inl u))
  have hk : index k = 1 := by have := index_bounds k; omega
  apply sum_last (mem_odd.mpr (by rw [hk]; exact odd_one)) (ho he i j)
  intro a _ ha
  apply hr i j a
  refine .inl ⟨hij,.inr ?_⟩
  change 2 ≤ index a
  have : a.val ≠ k.val := fun h => ha (Fin.ext h)
  unfold index at *
  omega

omit [CharZero R] in
/-- The ordinary diagonal labels, including the negative rotation,
are all obtained by reversal. Only the extreme even pair is excluded. -/
theorem inner_mem {M : Submodule R W} {f : D → D → Slot n → W}
    (hd : ∀ i j k, f i j k - f j i (opposite k) ∈ M)
    (hr : ∀ i j k, Valid n (i,j,k) → f i j k ∈ M)
    (i : D) (k : Slot n) (hk : Even n → 1 < index k ∧ index k + 1 < n) :
    f i i k ∈ M := by
  have hp := index_opposite k
  rcases Nat.even_or_odd n with he|he
  · obtain ⟨ha,hb⟩ := hk he
    by_cases hc : n ≤ 2*index k
    · exact hr i i k (.inr ⟨rfl,.inr ⟨he,hc,hb⟩⟩)
    exact reverse_mem hd (hr i i (opposite k) (.inr ⟨rfl,.inr ⟨he,by change n ≤ 2*index (opposite k); omega,
      by change index (opposite k)+1 < n; omega⟩⟩))
  obtain ⟨m,hm⟩ := he
  by_cases hc : 2*index k < n
  · exact hr i i k (.inr ⟨rfl,.inl ⟨⟨m,hm⟩,hc⟩⟩)
  exact reverse_mem hd (hr i i (opposite k) (.inr ⟨rfl,.inl ⟨⟨m,hm⟩,by
    change 2*index (opposite k) < n
    omega⟩⟩))

/-- Sum and difference solve the final even diagonal pair. -/
theorem diagonal_mem {M : Submodule R W} {f : D → D → Slot n → W}
    (hn : 3 ≤ n)
    (hd : ∀ i j k, f i j k - f j i (opposite k) ∈ M)
    (hr : ∀ i j k, Valid n (i,j,k) → f i j k ∈ M)
    (ho : Even n → ∀ i j, ∑ k ∈ oddRotations n, f i j k ∈ M)
    (i : D) (k : Slot n) : f i i k ∈ M := by
  by_cases h : Even n → 1 < index k ∧ index k + 1 < n
  · exact inner_mem hd hr i k h
  push Not at h
  obtain ⟨he,hk⟩ := h
  have hp := index_opposite k
  have he' : n % 2 = 0 := Nat.even_iff.mp he
  have hb := index_bounds k
  have hh : k ∈ oddRotations n := mem_odd.mpr (Nat.odd_iff.mpr (by omega))
  have hj : opposite k ∈ (oddRotations n).erase k := by
    rw [mem_erase,mem_odd,Nat.odd_iff]
    exact ⟨fun h => by rw [h] at hp; omega,by omega⟩
  have hu : ∑ a ∈ ((oddRotations n).erase k).erase (opposite k), f i i a ∈ M := by
    apply M.sum_mem
    intro a ha
    obtain ⟨ha',ha⟩ := mem_erase.mp ha
    have hne := (mem_erase.mp ha).1
    apply inner_mem hd hr
    intro _
    have h1 : a.val ≠ k.val := fun h => hne (Fin.ext h)
    have h2 : a.val ≠ (opposite k).val := fun h => ha' (Fin.ext h)
    have := index_bounds a
    unfold index at *
    omega
  rw [sum_erase_eq_sub hj,sum_erase_eq_sub hh,sub_sub] at hu
  have hs := M.sub_mem (ho he i i) hu
  rw [sub_sub_cancel] at hs
  apply of_twice
  simpa only [add_add_add_comm,sub_eq_add_neg,add_neg_cancel,add_zero] using
    M.add_mem hs (hd i i k)

/-- Elimination of every pole coordinate over a subspace containing the
retained coordinates, reciprocal differences and odd sums. -/
theorem recover_poles {M : Submodule R W} {f : D → D → Slot n → W}
    (hn : 3 ≤ n)
    (hd : ∀ i j k, f i j k - f j i (opposite k) ∈ M)
    (hr : ∀ i j k, Valid n (i,j,k) → f i j k ∈ M)
    (ho : Even n → ∀ i j, ∑ k ∈ oddRotations n, f i j k ∈ M)
    (i j : D) (k : Slot n) : f i j k ∈ M := by
  rcases lt_trichotomy i j with he|rfl|he
  · exact forward_mem hr ho he k
  · exact diagonal_mem hn hd hr ho i k
  exact reverse_mem hd (forward_mem hr ho he (opposite k))


end OddZeta.V3.LevelMotion

#lint+ docBlameThm
