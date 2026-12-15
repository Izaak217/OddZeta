module

import Batteries.Tactic.Lint
public import OddZeta.GraphSieveRows
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.GraphSieveWindow · v0.3.1

Fit the original phases into a window with one-cell margins.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Finset


open Asym Curve Witness Filter

variable {ι ξ : Type} {X D L : ℕ} {P : ι → ℕ} {S : Finset Nat.Primes}
    {u : ℕ → ι → ℝ} {h α β : ι → ℝ} {z : Option ι → ℤ}
    {m : Option ι → ℕ} {A : ξ → Option ι → ℤ}

/-- Lower affine faces in the signed coordinates. -/
def lower (X : ℝ) (β h : ι → ℝ) (l : Option ι) : ℝ :=
  l.elim X (fun i => -β i - h i)

/-- Upper affine faces in the signed coordinates. -/
def upper (X : ℝ) (β h : ι → ℝ) (l : Option ι) : ℝ :=
  l.elim (2*X) (fun i => -β i + h i)

/-- Lattice of shifts that preserve all exact local parts. -/
def mask (S : Finset Nat.Primes) (D : ℕ) (P : ι → ℕ) (l : Option ι) : ℕ :=
  l.elim D P * primeBase S

/-- A nonnegative signed index has the same value after absolute value
and coercion to the reals. -/
theorem index_cast {k : ℤ} (hk : (X:ℝ) ≤ k) : (k.natAbs:ℝ) = k := by
  have he : (0:ℝ) ≤ k := (Nat.cast_nonneg X).trans hk
  have he' : 0 ≤ k := by exact_mod_cast he
  rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg he']

/-- The actual phase conditions furnish the geometric window even
though their perturbation depends on the variable index. -/
theorem actual_window (hx : 0 < X) (hD : sPart S D = D)
    (hP : ∀ i, sPart S (P i) = P i)
    (hh : ∀ i, 0 < h i ∧ h i ≤ 1/2)
    (hn : ∀ n : ℕ, X ≤ n → ∀ i, round (u n i) ≠ 0)
    (he : ∀ n : ℕ, X ≤ n → ∀ i, |u n i - (α i*n + β i)| ≤ h i/L) :
    Window (rows S u X D P h) α D P (mask S D P) L
      (widths X h) (lower X β h) (upper X β h) := by
  have hm := fun {z} => mem_rows (z := z) (S := S) (u := u) (X := X) (D := D) (P := P)
    (fun i => (hh i).2)
  have hx' : (0:ℝ) < X := by positivity
  refine ⟨?_,fun _ => dvd_mul_right _ _,?_,?_,?_⟩
  · intro z hz l
    apply Int.natCast_dvd.mpr
    rw [← (hm.mp hz).2.2.1 l]
    exact sPart_dvd _ _
  · rintro (_|i)
    · simp only [upper,lower,widths,Option.elim_none]
      linarith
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
    have h₀ := hfill none
    simp only [upper,lower,widths,linear,Option.elim_none] at h₀
    have hp : 0 ≤ (X:ℝ)/L := by positivity
    have hl : (X:ℝ) ≤ y none := by linarith
    have hr : (y none:ℝ) < 2*X := by linarith
    have hc := index_cast hl
    have hl' : X ≤ (y none).natAbs := Nat.cast_le.mp (hl.trans_eq hc.symm)
    have ht (i : ι) : |u (y none).natAbs i - y (some i)| < h i := by
      have h₁ := hfill (some i)
      simp only [upper,lower,widths,linear,Option.elim_some] at h₁
      have h₂ := he _ hl' i
      rw [hc] at h₂
      exact abs_lt.mpr (by constructor <;> linarith only [h₁,abs_le.mp h₂])
    have hy' (l : Option ι) : y l ≠ 0 := by
      cases l with
      | none =>
        have hpos : (0:ℝ) < y none := hx'.trans_le hl
        exact fun h => (ne_of_gt hpos) (by rw [h,Int.cast_zero])
      | some i =>
        have heq : round (u (y none).natAbs i) = y (some i) := by
          rw [round_eq_iff,Set.mem_Ico]
          obtain ⟨h₁,h₂⟩ := abs_lt.mp ((ht i).trans_le (hh i).2)
          constructor <;> linarith
        exact heq ▸ hn _ hl' i
    refine hm.mpr ⟨hl,hr,fun l => ?_,ht⟩
    exact part_congruent (by cases l with | none => exact hD | some i => exact hP i)
      (rows_nonzero hx hn hz l) (hy' l) ((hm.mp hz).2.2.1 l) (hy l)

/-- The face bounds give polynomial height on any row whose index
belongs to the original dyadic block. -/
theorem Window.row_size {T : Finset (Option ι → ℤ)}
    (hw : Window T α D P m L (widths X h) (lower X β h) (upper X β h))
    (hx : 2 ≤ (X:ℝ)) (hL : 0 < L) (hh : ∀ i, 0 < h i ∧ h i ≤ 1/2)
    (hα : ∀ i, 2*|α i| + |β i| + 1 ≤ X)
    (hz : z ∈ T) (hi : |(z none:ℝ)| ≤ 2*X) (l : Option ι) :
    (z l).natAbs ≤ X^2 := by
  refine coordinate_size hx hα hi ?_ l
  intro i
  have hb := hw.cap z hz (some i)
  simp only [linear,widths,lower,upper,Option.elim_some] at hb
  have ht := div_le_self (hh i).1.le (by exact_mod_cast hL : (1:ℝ) ≤ L)
  exact abs_le.mpr (by constructor <;> linarith only [hb,ht,(hh i).2])

/-- A short generator has polynomial height as well. -/
theorem Steps.row_size [Fintype ξ] [Nonempty ξ]
    (hs : Steps A α m L (widths X h))
    (hx : 2 ≤ (X:ℝ)) (hL : 0 < L) (hh : ∀ i, 0 < h i ∧ h i ≤ 1/2)
    (hα : ∀ i, 2*|α i| + |β i| + 1 ≤ X)
    (j : ξ) (l : Option ι) : (A j l).natAbs ≤ X^2 := by
  have hp : (1:ℝ) ≤ Fintype.card ξ * (L:ℝ) :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Fintype.card_pos (α := ξ))
      (by exact_mod_cast hL)
  have hi : |(A j none:ℝ)| ≤ 2*X := by
    have h₀ : |(A j none:ℝ)| ≤ X :=
      (hs.2 j none).trans (div_le_self (Nat.cast_nonneg _) hp)
    linarith
  refine coordinate_size (α := α) (β := fun _ => 0) hx (fun i => ?_) hi ?_ l
  · simp only [abs_zero,add_zero]
    linarith [hα i,abs_nonneg (β i)]
  · intro i
    simp only [add_zero]
    exact (hs.2 j (some i)).trans ((div_le_self (hh i).1.le hp).trans
      ((hh i).2.trans (by norm_num)))

end OddZeta.GraphSieve
end

#lint+ docBlameThm
