module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterRepresentative
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # The exact real rank and a square change of conductor coordinates · v3.0.0

Pick the smaller representative in each pair of opposite units.
There are precisely half as many as there are units. Their real Hodge
coordinates have full rank, and adjoining all opposite columns does not
increase the rank. At the same cardinality the inverse Fourier rows are
a basis over every intermediate coefficient field.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Distribution

open HurwitzZeta
open scoped Classical

variable {m w : ℕ} [NeZero m]

/-- A canonical set of representatives of pairs of opposite units. -/
abbrev Half (m : ℕ) := {a : (ZMod m)ˣ // a.val.val < (-a).val.val}

/-- The underlying unit at a representative. -/
def rep (a : Half m) : (ZMod m)ˣ := a.val

omit [NeZero m] in
/-- Opposite units cannot both be chosen. -/
theorem rep_ne (a b : Half m) : rep a ≠ -rep b := by
  intro he
  have ha : (rep a).val.val < (-rep a).val.val := a.property
  rw [he, neg_neg] at ha
  exact lt_asymm ha b.property

omit [NeZero m] in
/-- Recover the other half by a sign choice. -/
def signed (x : Bool × Half m) : (ZMod m)ˣ := if x.1 then -rep x.2 else rep x.2

omit [NeZero m] in
/-- The sign and representative are unique. -/
theorem signed_injective : Function.Injective (signed (m := m)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  cases i <;> cases j
  · exact Prod.ext rfl (Subtype.ext h)
  · exact (rep_ne a b h).elim
  · exact (rep_ne b a h.symm).elim
  · exact Prod.ext rfl (Subtype.ext (neg_injective h))

/-- Every unit is represented if minus one differs from one. -/
theorem signed_surjective (hm : (-1 : ZMod m) ≠ 1) :
    Function.Surjective (signed (m := m)) := by
  intro a
  have hn : a.val.val ≠ (-a).val.val := by
    intro h
    have he : -a = a := (Units.ext (ZMod.val_injective m h)).symm
    have h' : (-1 : (ZMod m)ˣ) * a = 1 * a := by rw [neg_one_mul, one_mul, he]
    exact hm (congrArg Units.val (mul_right_cancel h'))
  rcases lt_or_gt_of_ne hn with h | h
  · exact ⟨(false,⟨a,h⟩),rfl⟩
  · exact ⟨(true,⟨-a,by rw [neg_neg]; exact h⟩), neg_neg _⟩

/-- The representative count is half the order of the unit group. -/
theorem half_card (hm : (-1 : ZMod m) ≠ 1) :
    2 * Fintype.card (Half m) = m.totient := by
  have h := Fintype.card_congr (Equiv.ofBijective _ ⟨signed_injective, signed_surjective hm⟩)
  rwa [Fintype.card_prod, Fintype.card_bool, ZMod.card_units_eq_totient] at h

/-- The number of representatives agrees with the size of the matching
band of characters, including characters of smaller conductor. -/
theorem half_band (hm : (-1 : ZMod m) ≠ 1) (w : ℕ) :
    Fintype.card (Half m) = Fintype.card (Band m w) := by
  have h := half_card hm
  have h' := band_card w hm
  omega

/-- The actual real coordinates on the Hodge quotient. -/
def realRow (w : ℕ) (a b : (ZMod m)ˣ) : ℝ :=
  (expZeta (ZMod.toAddCircle (a.val*b.val)) w / tau^w).im

/-- The Hodge rows of the representatives are independent over the reals. -/
theorem realRow_independent (hw : 1 < w) :
    LinearIndependent ℝ (fun i : Half m => realRow w (rep i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have hz (b : (ZMod m)ˣ) : ∑ i, c i * realRow w (rep i) b = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hc b
  have hi : Function.Injective (rep (m := m)) := Subtype.val_injective
  have hr := Fintype.linearIndependent_iff.mp (representatives rep hi rep_ne hw)
  have he : ∑ i : Half m, (c i : ℂ) •
      (fun b : (ZMod m)ˣ => projected w ((rep i).val * b.val)) = 0 := by
    funext b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, projected_hodge hw,
      ← mul_assoc, ← Finset.sum_mul, Pi.zero_apply]
    have hd := congrArg Complex.ofReal (hz b)
    rw [Complex.ofReal_sum, Complex.ofReal_zero] at hd
    simp only [Complex.ofReal_mul, realRow] at hd
    rw [hd, zero_mul, zero_mul]
  exact fun i => Complex.ofReal_eq_zero.mp (hr _ he i)

/-- The opposite column contributes only the parity sign. -/
theorem realRow_neg (hw : 1 < w) (a : (ZMod m)ˣ) :
    realRow w (-a) = (-1 : ℝ)^(w-1) • realRow w a := by
  funext b
  apply Complex.ofReal_injective
  rw [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_one]
  apply mul_right_cancel₀ (pow_ne_zero w tau_ne)
  apply mul_right_cancel₀ Complex.I_ne_zero
  have he : projected w (-(a.val*b.val)) = (-1 : ℂ)^(w-1) * projected w (a.val*b.val) := by
    have hs : ((-1 : ℂ)^(w-1))^2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    rw [projected, projected, neg_neg]
    linear_combination -expZeta (ZMod.toAddCircle (-(a.val*b.val))) w / 2 * hs
  rw [projected_hodge hw, projected_hodge hw] at he
  unfold realRow
  rw [Units.val_neg, neg_mul, mul_right_comm _ (tau ^ w), mul_right_comm _ (tau ^ w)]
  rw [he]
  ring

/-- Adding all opposite columns leaves the same real span. -/
theorem real_span (hm : (-1 : ZMod m) ≠ 1) (hw : 1 < w) :
    Submodule.span ℝ (Set.range (realRow (m := m) w)) =
      Submodule.span ℝ (Set.range fun i : Half m => realRow w (rep i)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    obtain ⟨⟨i,b⟩,rfl⟩ := signed_surjective hm a
    cases i
    · exact Submodule.subset_span ⟨b,rfl⟩
    · change realRow w (-rep b) ∈ _
      rw [realRow_neg hw]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b,rfl⟩)
  · exact Submodule.span_mono (by rintro _ ⟨b,rfl⟩; exact ⟨rep b,rfl⟩)

/-- Exact real rank of the full regulator matrix at arbitrary common level. -/
theorem real_rank (hm : (-1 : ZMod m) ≠ 1) (hw : 1 < w) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range (realRow (m := m) w))) = m.totient / 2 := by
  rw [real_span hm hw, finrank_span_eq_card (realRow_independent hw), ← half_card hm]
  omega

/-- The inverse Fourier rows at all representatives form an honest
square basis over any allowed coefficient field. -/
def inverseBasis (R : IntermediateField AlgNumbers ℂ) (hm : (-1 : ZMod m) ≠ 1)
    (hw : 1 < w) : Module.Basis (Half m) R (Band m w → R) :=
  basisOfLinearIndependentOfCardEqFinrank' _
    (inverse_independent R rep Subtype.val_injective rep_ne hw)
    (by rw [Module.finrank_fintype_fun_eq_card, half_band hm w])

/-- The chosen basis consists of the calculated inverse rows. -/
theorem inverseBasis_apply (R : IntermediateField AlgNumbers ℂ) (hm : (-1 : ZMod m) ≠ 1)
    (hw : 1 < w) (a : Half m) : inverseBasis R hm hw a = inverse R (rep a) := by
  simp [inverseBasis]

end OddZeta.V3.Character.Distribution

#lint+ docBlameThm

