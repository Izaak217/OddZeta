module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterFixedField
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The geometric input at weight one · v3.0.0

The only presentation used for logarithms is the usual path and loop
presentation of a Kummer pair, with a rational change of scale on its
second coordinate. The field of definition need not be real. The
positive arguments at the chosen embedding give the specified path.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Kummer

variable {H : Subgroup Gamma} {R : RowTheory H ℚ_[2]}

/-- External geometric rule for the dual of a positive real path in the
multiplicative group, including the split system at 1. The positive loop
is the one used in the definition of the deck transformation. -/
def PathRule (R : RowTheory H ℚ_[2]) : Prop :=
  ∀ (x : AlgNumbers) (t : ℝ), 0 < t → (x : ℂ) = t → (∀ g : H, g.val x = x) →
    ∀ (r : ℕ → AlgNumbers) (z : H → ℤ_[2]),
      (∀ a, (r a : ℂ) = Complex.exp ((Real.log t : ℂ) / ((2 ^ a : ℕ) : ℂ))) →
      (∀ g a, g.val (r a) = PrimeLogs.deck a (z g) * r a) →
      R.presented Bool (fun g => pairRow (z g⁻¹ : ℚ_[2])) (pairRow (Real.log t : ℂ))

/-- External change of marked bases by the same rational diagonal
matrix in the two realizations. -/
def ScaleRule (R : RowTheory H ℚ_[2]) : Prop :=
  ∀ (b : H → ℚ_[2]) (v : ℂ), R.presented Bool (fun g => pairRow (b g)) (pairRow v) →
    ∀ q : ℚ, q ≠ 0 →
      R.presented Bool (fun g => pairRow ((q : ℚ_[2]) * b g)) (pairRow ((q : ℂ) * v))

namespace Source

variable {B : Type} [AddCommGroup B] (S : Source H B)

/-- The identity fixes each lift. -/
theorem kappa_one (x : B) : S.kappa x 1 = 0 := by
  have he := S.kappa_mul x 1 1
  rw [one_mul, Subgroup.coe_one, map_one, Units.val_one, one_mul] at he
  exact add_left_cancel (he.symm.trans (add_zero _).symm)

/-- The inverse transpose gives the scalar and sign of the path-dual entry. -/
theorem dual_entry (x : B) (g : H) :
    ((-1 / 2 : ℚ) : ℚ_[2]) * (S.kappa x g⁻¹ : ℚ_[2]) = S.entry x g := by
  have he := S.kappa_mul x g⁻¹ g
  rw [inv_mul_cancel, S.kappa_one, Subgroup.coe_inv] at he
  have h := congrArg (fun x : ℤ_[2] => (x : ℚ_[2])) he
  simp only [PadicInt.coe_zero, PadicInt.coe_add, PadicInt.coe_mul, PrimeLogs.chi_inv] at h
  rw [eq_neg_of_add_eq_zero_left h.symm, entry]
  push_cast
  ring

/-- With a positive argument the roots computed from the principal
logarithm agree exactly with the path used by the geometric rule. -/
theorem positive_lift (x : B) {t : ℝ} (ht : 0 < t) (hx : (S.val x : ℂ) = t) (a : ℕ) :
    (S.lift x a : ℂ) = Complex.exp ((Real.log t : ℂ) / ((2 ^ a : ℕ) : ℂ)) := by
  simp only [lift, hx, Complex.ofReal_log ht.le]

/-- Geometric presentation of the normalized logarithmic column. -/
theorem log_row (path : PathRule R) (scale : ScaleRule R) (x : B)
    {t : ℝ} (ht : 0 < t) (hx : (S.val x : ℂ) = t) :
    R.presented Bool (fun g => pairRow (S.entry x g)) (pairRow (-(Real.log t : ℂ) / 2)) := by
  have h := path (S.val x) t ht hx (S.fixed x) (S.lift x) (S.kappa x)
    (S.positive_lift x ht hx) (S.kappa_spec x)
  have hs := scale _ _ h (-1 / 2) (by norm_num)
  have e : ((-1 / 2 : ℚ) : ℂ) * (Real.log t : ℂ) = -(Real.log t : ℂ) / 2 := by
    push_cast
    ring
  simp only [S.dual_entry, e] at hs
  exact hs

end Source

variable {p : Finset Nat.Primes} {s : Finset Index}

/-- At the chosen embedding each argument is positive, and its normalized
logarithm is the exact value of the desired marked column. -/
theorem argument_positive (i : Grade p s 1) :
    ∃ t : ℝ, 0 < t ∧ (argument i : ℂ) = t ∧
      arch p s i.val 1 = -(Real.log t : ℂ) / 2 := by
  rcases i with ⟨q | ⟨i, a⟩, hi⟩
  · have hp : (0 : ℝ) < q.val.val := by exact_mod_cast q.val.property.pos
    refine ⟨((q.val.val : ℝ) ^ 2)⁻¹, by positivity, ?_, ?_⟩
    · change algebraMap AlgNumbers ℂ ((q.val.val : AlgNumbers) ^ 2)⁻¹ = _
      rw [map_inv₀, map_pow, map_natCast, Complex.ofReal_inv, Complex.ofReal_pow,
        Complex.ofReal_natCast]
    · rw [Real.log_inv, Real.log_pow, arch, primeLog]
      push_cast
      ring
  · have hj : i.val.j = 1 := hi
    have : Nontrivial (ZMod i.val.f) := ZMod.nontrivial_iff.mpr (i.val.level_ne_one hj)
    refine ⟨square a.val, square_pos a.isUnit.ne_zero, rfl, ?_⟩
    rw [arch, map_one, Units.val_one, mul_one, hj, projected_one_square a.isUnit.ne_zero]

/-- Only the elementary logarithmic columns of the test are presented. -/
theorem canonical_row (h : Fixes p s H) (path : PathRule R) (scale : ScaleRule R)
    (i : Grade p s 1) :
    R.presented Bool (fun g => pairRow (canonical h i g)) (pairRow (arch p s i.val 1)) := by
  obtain ⟨t, ht, he, hv⟩ := argument_positive i
  rw [hv]
  exact (fixedSource (generators h)).log_row path scale (marked h i) ht he

end OddZeta.V3.Character.Kummer

#lint+ docBlameThm

