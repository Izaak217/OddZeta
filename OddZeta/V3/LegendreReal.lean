module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreFamily
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreReal · v3.0.0

Specialization to the positive square roots in the fixed complex
embedding of the algebraic numbers.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre

variable {p q l : ℕ}


open scoped Classical

/-- The algebraic numbers in the chosen complex embedding. -/
abbrev Numbers := algebraicClosure ℚ ℂ

/-- The positive ordinate of the unscaled point at argument 1/l. -/
def ordinate (p l : ℕ) : ℝ := Real.sqrt (radicand p l:ℝ)

/-- The Legendre parameter and argument are both in the open real unit interval. -/
theorem parameters (hp : 1 < p) (hl : 1 < l) :
    (parameter p:ℝ) ∈ Set.Ioo (0:ℝ) 1 ∧ (argument l:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp
  have hl' : (1:ℝ) < l := by exact_mod_cast hl
  simp only [parameter,argument,Rat.cast_inv,Rat.cast_natCast,Set.mem_Ioo]
  exact ⟨⟨inv_pos.mpr (zero_lt_one.trans hp'),inv_lt_one_of_one_lt₀ hp'⟩,
    ⟨inv_pos.mpr (zero_lt_one.trans hl'),inv_lt_one_of_one_lt₀ hl'⟩⟩

/-- This choice is on the positive real sheet. -/
theorem ordinate_pos (hp : 1 < p) (hl : 1 < l) : 0 < ordinate p l :=
  Real.sqrt_pos.mpr (by exact_mod_cast radicand_pos hp hl)

/-- Equality with the positive root in the analytic definition. -/
theorem ordinate_eq (hp : 1 < p) (hl : 1 < l) :
    ordinate p l = Real.sqrt ((argument l:ℝ) * (1-argument l) *
      (1-(parameter p:ℝ)*argument l)) := by
  rw [ordinate,radicand_eq (Nat.zero_lt_of_lt hp) (Nat.zero_lt_of_lt hl)]
  push_cast
  rfl

/-- Square of the chosen ordinate in the complex embedding. -/
theorem ordinate_sq (hp : 1 < p) (hl : 1 < l) :
    (ordinate p l:ℂ)^2 = (radicand p l:ℂ) := by
  rw [← Complex.ofReal_pow,ordinate,Real.sq_sqrt (by exact_mod_cast
    (radicand_pos hp hl).le),Complex.ofReal_ratCast]

/-- The chosen ordinate is an algebraic number. -/
def root (hp : 1 < p) (hl : 1 < l) : Numbers :=
  ⟨(ordinate p l:ℂ),mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow (n := 2) (by decide)
    (by rw [ordinate_sq hp hl]; exact isAlgebraic_ratCast ℚ _))⟩

/-- Passing from the chosen field to the complex embedding gives the real value. -/
theorem root_coe (hp : 1 < p) (hl : 1 < l) :
    (root hp hl : ℂ) = (ordinate p l : ℂ) := rfl

/-- The defining square identity holds already in the algebraic closure. -/
theorem root_sq (hp : 1 < p) (hl : 1 < l) :
    root hp hl ^ 2 = (radicand p l:Numbers) := by
  apply (algebraMap Numbers ℂ).injective
  rw [map_pow,map_ratCast]
  exact ordinate_sq hp hl

variable {a : ℕ → ℕ}

/-- The sequence of square roots on the positive real sheet. -/
def Sparse.roots (H : Sparse p a) (hp : 1 < p) (i : ℕ) : Numbers :=
  root hp (H.prime i).one_lt

/-- Each entry of the sequence has the prescribed radicand. -/
theorem Sparse.roots_sq (H : Sparse p a) (hp : 1 < p) (i : ℕ) :
    (H.roots hp i)^2 = (radicand p (a i):Numbers) := root_sq hp (H.prime i).one_lt

/-- The marked paths on the positive sheet are independent modulo torsion
in the geometric point group over the algebraic numbers. -/
theorem Sparse.real_paths (H : Sparse p a) (hp : 1 < p) (ho : Odd p)
    (hc : ∀ i, a i ≡ 1 [MOD p-1]) :
    IndependentModTorsion (H.paths hp (H.roots_sq hp)) :=
  H.paths_independent hp ho hc (H.roots_sq hp)


end OddZeta.V3.Legendre

#lint+ docBlameThm
