module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaMotionOrient
public import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-! # Inverse-transpose orbits in the complete beta array · v3.0.0

The index maps remember the original level. The orbit representatives
therefore account for all ordered triples, even when other levels use
the same rational compact characters.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta

variable {I : Type} {q : I → ℕ} {J : I → Type}

/-- Pole entries of the full ordered array, on all levels. -/
abbrev ArrayPole (q : I → ℕ) (J : I → Type) := Σ i, Ordered (q i) (J i)

/-- The transposed inverse rotation at the same level. -/
def transpose (b : ArrayPole q J) : ArrayPole q J := ⟨b.1,reverse b.2⟩

/-- Transposition with inverse rotation is an involution. -/
theorem transpose_transpose (b : ArrayPole q J) : transpose (transpose b) = b := by
  simp [transpose,reverse_reverse]

variable [∀ i, LinearOrder (J i)]

/-- The retained indices of the complete pole array. -/
abbrev Kept (q : I → ℕ) (J : I → Type) [∀ i, LinearOrder (J i)] :=
  Σ i, Pole (q i) (J i)

/-- Include a retained pole as an ordered triple. -/
def ordered (b : Kept q J) : ArrayPole q J := ⟨b.1,b.2.val⟩

/-- The orbit representative of an arbitrary ordered pole entry. -/
def orbit (hq : ∀ i, Odd (q i)) (b : ArrayPole q J) : Kept q J :=
  ⟨b.1,orient (hq b.1) b.2⟩

/-- A retained pole is its own representative. -/
theorem orbit_ordered (hq : ∀ i, Odd (q i)) (b : Kept q J) :
    orbit hq (ordered b) = b := by
  exact congrArg (fun w => (⟨b.1,w⟩ : Kept q J)) (orient_val (hq b.1) b.2)

/-- The two inverse transposes have the same representative. -/
theorem orbit_transpose (hq : ∀ i, Odd (q i)) (b : ArrayPole q J) :
    orbit hq (transpose b) = orbit hq b := by
  exact congrArg (fun w => (⟨b.1,w⟩ : Kept q J)) (orient_reverse (hq b.1) b.2)

/-- An ordered entry is one of the two orientations of its representative. -/
theorem ordered_orbit (hq : ∀ i, Odd (q i)) (b : ArrayPole q J) :
    ordered (orbit hq b) = b ∨ ordered (orbit hq b) = transpose b := by
  rcases b with ⟨i,b⟩
  rcases orient_cases (hq i) b with h|h
  · exact Or.inl (congrArg (Sigma.mk i) h)
  · exact Or.inr (congrArg (Sigma.mk i) h)

/-- Equality of representatives precisely detects the two possible orientations. -/
theorem orbit_eq_iff (hq : ∀ i, Odd (q i)) (b c : ArrayPole q J) :
    orbit hq b = orbit hq c ↔ b = c ∨ b = transpose c := by
  constructor
  · intro h
    have hb := ordered_orbit hq b
    rw [h] at hb
    rcases hb with hb|hb <;> rcases ordered_orbit hq c with hc|hc
    · exact Or.inl (hb.symm.trans hc)
    · exact Or.inr (hb.symm.trans hc)
    · exact Or.inr (by rw [← hc,hb,transpose_transpose])
    · exact Or.inl (by simpa only [transpose_transpose] using congrArg transpose (hb.symm.trans hc))
  · rintro (rfl|rfl)
    · rfl
    · exact orbit_transpose hq _

/-- The complete array reaches every orbit representative. -/
theorem orbit_surjective (hq : ∀ i, Odd (q i)) :
    Function.Surjective (orbit (J := J) hq) := fun b => ⟨_,orbit_ordered hq b⟩

variable [Fintype I] [∀ i, Fintype (J i)]

/-- The number of retained entries, including the compact columns,
is the claimed contribution of every odd level with its own multiplicity. -/
theorem card_affine (hq : ∀ i, Odd (q i)) :
    Fintype.card (Affine q J) =
      ∑ i, (q i-1)/2 * ((Fintype.card (J i))^2 + 2 * Fintype.card (J i)) := by
  rw [Fintype.card_sum,Fintype.card_sigma,Fintype.card_sigma,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.card_prod,Fintype.card_fin,card_pole (hq i)]
  have he : q i-1 = (q i-1)/2 * 2 := by obtain ⟨m,hm⟩ := hq i; omega
  conv_lhs => lhs; rw [he]
  ring
end OddZeta.V3.Beta

#lint+ docBlameThm
