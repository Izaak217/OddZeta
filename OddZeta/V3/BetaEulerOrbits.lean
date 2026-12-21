module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEulerSheet
public import OddZeta.V3.BetaMotionRecovery
public import OddZeta.V3.LevelMotionLists
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEulerOrbits · v3.0.0

Orbit representatives for ordered pole entries with fixed points
allowed on even diagonal slots.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.LevelMotion.Selection

open Beta Set
open scoped Classical




variable {n : ℕ} {D : Type} [LinearOrder D]
variable {I : Type} {q : I → ℕ} {J : I → Type} [∀ i, LinearOrder (J i)]
    {t : ∀ i, J i → ℝ} {B : IntermediateField ℚ ℂ}

/-- One representative per inverse-transpose orbit, including the
unrecorded odd direction of each even pair. -/
def Preferred (b : Ordered n D) : Prop :=
  b.1 < b.2.1 ∨ (b.1 = b.2.1 ∧
    ((Odd n ∧ 2*index b.2.2 < n) ∨ (Even n ∧ n ≤ 2*index b.2.2)))

/-- A retained slot is always on the chosen side of its orbit. -/
theorem preferred_valid {b : Ordered n D} (h : Valid n b) : Preferred b := by
  rcases h with ⟨h,_⟩|⟨h,h'|⟨he,hh,_⟩⟩
  · exact .inl h
  · exact .inr ⟨h,.inl h'⟩
  exact .inr ⟨h,.inr ⟨he,hh⟩⟩

/-- A nonpreferred orientation has a preferred reverse in either parity. -/
theorem preferred_reverse {b : Ordered n D} (h : ¬Preferred b) :
    Preferred (Beta.reverse b) := by
  rcases b with ⟨x,y,k⟩
  have he := Beta.index_opposite k
  simp only [Preferred,Beta.reverse] at *
  rcases lt_trichotomy x y with hx|rfl|hx
  · exact False.elim (h (.inl hx))
  · refine .inr ⟨rfl,?_⟩
    rcases Nat.even_or_odd n with ho|ho
    · have : ¬ n ≤ 2*index k := fun hl => h (.inr ⟨rfl,.inr ⟨ho,hl⟩⟩)
      exact .inr ⟨ho,by omega⟩
    have : ¬ 2*index k < n := fun hl => h (.inr ⟨rfl,.inl ⟨ho,hl⟩⟩)
    refine .inl ⟨ho,?_⟩
    obtain ⟨r,hr⟩ := ho
    omega
  exact .inl hx

/-- If both orientations are preferred, they are the same ordered slot.
This is exactly the even diagonal fixed point. -/
theorem preferred_both {b : Ordered n D} (h : Preferred b)
    (hr : Preferred (Beta.reverse b)) : Beta.reverse b = b := by
  rcases b with ⟨x,y,k⟩
  have he := Beta.index_opposite k
  simp only [Preferred,Beta.reverse] at h hr ⊢
  have hx : x = y := le_antisymm (h.elim (fun h => h.le) (fun h => h.1.le))
    (hr.elim (fun h => h.le) (fun h => h.1.le))
  subst y
  apply congrArg (fun a => (x,x,a))
  apply index_inj
  have hu := (h.resolve_left (lt_irrefl x)).2
  have hv := (hr.resolve_left (lt_irrefl x)).2
  simp only [Nat.odd_iff,Nat.even_iff] at hu hv
  omega

/-- All preferred orbit labels at the prescribed levels. -/
abbrev Orbit (q : I → ℕ) (J : I → Type) [∀ i, LinearOrder (J i)] :=
  {b : ArrayPole q J // Preferred b.2}

/-- The representative of a raw ordered label. -/
def canonical (b : ArrayPole q J) : Orbit q J :=
  if h : Preferred b.2 then ⟨b,h⟩ else ⟨transpose b,preferred_reverse h⟩

/-- The representative is the original entry or its reverse. -/
theorem canonical_cases (b : ArrayPole q J) :
    (canonical b).val = b ∨ (canonical b).val = transpose b := by
  unfold canonical
  split
  · exact .inl rfl
  exact .inr rfl

/-- A preferred label is unchanged by canonicalization. -/
theorem canonical_self (r : Orbit q J) : canonical r.val = r := by
  simp [canonical,r.property]

/-- Reversal never changes the canonical representative. -/
theorem canonical_transpose (b : ArrayPole q J) : canonical (transpose b) = canonical b := by
  apply Subtype.ext
  unfold canonical
  split <;> split
  · exact congrArg (Sigma.mk b.1) (preferred_both (by assumption) (by assumption))
  · rfl
  · exact transpose_transpose b
  rename_i h h'
  exact (h (preferred_reverse h')).elim

/-- The count is precisely a count of inverse-transpose orbits. -/
theorem canonical_eq_iff (b c : ArrayPole q J) :
    canonical b = canonical c ↔ b = c ∨ b = transpose c := by
  constructor
  · intro h
    have hb := canonical_cases b
    rw [h] at hb
    rcases hb with hb|hb <;> rcases canonical_cases c with hc|hc
    · exact .inl (hb.symm.trans hc)
    · exact .inr (hb.symm.trans hc)
    · exact .inr (by rw [← hc,hb,transpose_transpose])
    exact .inl (by simpa only [transpose_transpose] using congrArg transpose (hb.symm.trans hc))
  rintro (rfl|rfl)
  · rfl
  exact canonical_transpose _


end OddZeta.V3.LevelMotion.Selection

#lint+ docBlameThm
