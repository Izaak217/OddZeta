module

import Batteries.Tactic.Lint
public import OddZeta.GraphSieveWindow
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysDivisible · v0.3.1

The actual rounded phase rows before imposing exact local parts.
All inequalities and tie decisions here retain their original strictness.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Filter Finset Curve Topology


open Asym Real


open Witness

variable {ι : Type} {X D L : ℕ} {P : ι → ℕ}
  {u : ℕ → ι → ℝ} {h α β : ι → ℝ} {z : Option ι → ℤ}

/-- The finite list of rows satisfying divisibility and the original strict windows. -/
def divisibleRows (u : ℕ → ι → ℝ) (X D : ℕ) (P : ι → ℕ) (h : ι → ℝ) :
    Finset (Option ι → ℤ) := by
  classical
  exact ((Ico X (2*X)).image (signed u)).filter (fun z =>
    dividesRow D P z ∧ ∀ i, |u (z none).natAbs i - z (some i)| < h i)

/-- Direct test on the signed coordinates of a row, including both index endpoints. -/
theorem mem_divisibleRows (hh : ∀ i, h i ≤ 1/2) :
    z ∈ divisibleRows u X D P h ↔ (X:ℝ) ≤ z none ∧ (z none:ℝ) < 2*X ∧
      dividesRow D P z ∧ ∀ i, |u (z none).natAbs i - z (some i)| < h i := by
  classical
  rw [divisibleRows,mem_filter,mem_image]
  constructor
  · rintro ⟨⟨n,hn,rfl⟩,hd⟩
    obtain ⟨hn₁,hn₂⟩ := mem_Ico.mp hn
    refine ⟨?_,?_,hd⟩
    · simpa [signed] using hn₁
    · simpa [signed] using (Nat.cast_lt (α:=ℝ) |>.mpr hn₂)
  · rintro ⟨hl,hr,hd,hp⟩
    have hc := index_cast hl
    have he : ((z none).natAbs:ℤ) = z none := by
      apply Int.cast_injective (α:=ℝ)
      rw [Int.cast_natCast,hc]
    refine ⟨⟨(z none).natAbs,mem_Ico.mpr ⟨?_,?_⟩,?_⟩,hd,hp⟩
    · exact Nat.cast_le.mp (hl.trans_eq hc.symm)
    · have ht : ((z none).natAbs:ℝ) < 2*X := hc.trans_lt hr
      exact_mod_cast ht
    · funext l
      cases l with
      | none => exact he
      | some i =>
        change round (u (z none).natAbs i) = z (some i)
        rw [round_eq_iff,Set.mem_Ico]
        obtain ⟨h₁,h₂⟩ := abs_lt.mp ((hp i).trans_le (hh i))
        constructor <;> linarith

/-- Nonzero rounded phases force nonzero signed coordinates, as required
for recovering exact local parts by coprimality. -/
theorem divisibleRows_nonzero (hx : 0 < X)
    (hn : ∀ n : ℕ, X ≤ n → ∀ i, round (u n i) ≠ 0)
    (hz : z ∈ divisibleRows u X D P h) (l : Option ι) : z l ≠ 0 := by
  classical
  obtain ⟨n,hn',rfl⟩ := mem_image.mp (mem_filter.mp hz).1
  have hi := (mem_Ico.mp hn').1
  cases l with
  | none => exact Nat.cast_ne_zero.mpr (hx.trans_le hi).ne'
  | some i => exact hn n hi i

/-- All lattice rows in the strict interior of the affine box are retained.
The true phases may be different at every index. -/
theorem divisible_fill (hh : ∀ i, h i ≤ 1/2)
    (he : ∀ n : ℕ, X ≤ n → ∀ i, |u n i - (α i*n + β i)| ≤ h i/L)
    (z : Option ι → ℤ) (hz : dividesRow D P z)
    (hfill : ∀ l, lower X β h l + widths X h l/L < linear α z l ∧
      linear α z l < upper X β h l - widths X h l/L) :
    z ∈ divisibleRows u X D P h := by
  have h₀ := hfill none
  simp only [upper,lower,widths,linear,Option.elim_none] at h₀
  have hp : 0 ≤ (X:ℝ)/L := by positivity
  have hl : (X:ℝ) ≤ z none := by linarith
  have hr : (z none:ℝ) < 2*X := by linarith
  have hc := index_cast hl
  have hl' : X ≤ (z none).natAbs := Nat.cast_le.mp (hl.trans_eq hc.symm)
  refine (mem_divisibleRows hh).mpr ⟨hl,hr,hz,fun i => ?_⟩
  have h₁ := hfill (some i)
  simp only [upper,lower,widths,linear,Option.elim_some] at h₁
  have h₂ := he _ hl' i
  rw [hc] at h₂
  exact abs_lt.mpr (by constructor <;> linarith only [h₁,abs_le.mp h₂])

/-- The same divisibility lattice acts on the initial row set and on its shifts. -/
theorem divisible_window (hh : ∀ i, h i ≤ 1/2)
    (he : ∀ n : ℕ, X ≤ n → ∀ i, |u n i - (α i*n + β i)| ≤ h i/L) :
    Window (divisibleRows u X D P h) α D P (fun l => l.elim D P) L
      (widths X h) (lower X β h) (upper X β h) := by
  have hm := fun {z} => mem_divisibleRows (z:=z) (u:=u) (X:=X) (D:=D) (P:=P) hh
  refine ⟨fun _ hz => (hm.mp hz).2.2.1,fun _ => dvd_refl _,?_,?_,?_⟩
  · rintro (_|i)
    · simp only [upper,lower,widths,Option.elim_none]
      linarith [Nat.cast_nonneg (α:=ℝ) X]
    · simp only [upper,lower,widths,Option.elim_some]
      linarith
  · intro z hz l
    obtain ⟨hl,hr,_,ht⟩ := hm.mp hz
    have hc := index_cast hl
    cases l with
    | none =>
      have hp : 0 ≤ (X:ℝ)/L := by positivity
      simp only [upper,lower,widths,linear,Option.elim_none]
      constructor <;> linarith
    | some i =>
      have h₁ : X ≤ (z none).natAbs := Nat.cast_le.mp (hl.trans_eq hc.symm)
      have h₂ := he _ h₁ i
      rw [hc] at h₂
      have h₃ := abs_lt.mp (ht i)
      simp only [upper,lower,widths,linear,Option.elim_some]
      constructor <;> linarith only [abs_le.mp h₂,h₃]
  · intro z hz y hy hfill
    refine divisible_fill hh he y (fun l => ?_) hfill
    simpa only [sub_add_cancel] using dvd_add (hy l) ((hm.mp hz).2.2.1 l)

end OddZeta.GraphSieve
end

#lint+ docBlameThm
