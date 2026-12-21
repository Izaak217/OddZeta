module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionArrows
public import OddZeta.V3.GeneralMotionHeightComparison
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Large reciprocal arguments in a single marked Jacobian · v3.0.0

The height on the pullback of the line bundle is chosen to be
the standard logarithmic height of the abscissa. On the positive
reciprocal-prime family this is the logarithm of the denominator.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

namespace Selection


open Module

variable {B : Variety} {q : ℕ}

/-- A marked Abel map and the comparison data for the geometric factor. -/
structure Endpoints (B : Variety) (q : ℕ) where
  /-- The degree of the marked hyperelliptic equation. -/
  level : 3 ≤ q
  /-- Labels of an integral endomorphism basis. -/
  I : Type
  /-- Finite rank. -/
  [finite : Fintype I]
  /-- The index set of geometric points of the curve. -/
  T : Type
  /-- The group of actual points on its Jacobian. -/
  X : Type
  /-- The geometric group law. -/
  [add : AddCommGroup X]
  /-- The Abel map and actual endomorphisms. -/
  A : Height.Abel I T X
  /-- The map from actual points to their rationalized classes. -/
  π : X →+ B.V
  /-- The induced geometric endomorphism basis over the rationals. -/
  basis : Basis I ℚ B.E
  /-- Compatibility of the endomorphisms with the point markings. -/
  action : ∀ i x, B.act (basis i) (π x) = π (A.e i x)
  /-- The divisor and height comparisons. -/
  height : Height.Comparison A π
  /-- The positive branch at the reciprocal argument. -/
  point : ∀ l : ℕ, 1 < l → T
  /-- The line height at the rational argument in lowest terms. -/
  value : ∀ l hl, height.H height.line (point l hl) = Real.log (l : ℝ)

attribute [instance] Endpoints.finite Endpoints.add

namespace Endpoints

variable (S : Endpoints B q)

/-- The chosen point with abscissa the reciprocal of the denominator. -/
def marked (l : ℕ) (hl : 1 < l) : B.V := S.π (S.A.a (S.point l hl))

/-- The companion point after the hyperelliptic involution. -/
def companion (l : ℕ) (hl : 1 < l) : B.V := S.π (S.A.a (S.A.inv (S.point l hl)))

/-- A single height threshold works for every endomorphism and every
reciprocal argument with denominator beyond the corresponding bound. -/
theorem high :
    ∃ N : ℕ, ∀ l > N, ∀ hl : 1 < l, B.Free (S.marked l hl - S.companion l hl) := by
  obtain ⟨h,hh⟩ := S.height.uniform
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp h)
  refine ⟨N,fun l hl ht => ?_⟩
  have hp : Real.exp h < (l : ℝ) := hN.trans (by exact_mod_cast hl)
  have hu : h ≤ S.height.H S.height.line (S.point l ht) := by
    rw [S.value]
    exact ((Real.lt_log_iff_exp_lt (by exact_mod_cast (show 0 < l by omega))).mpr hp).le
  apply B.free_basis S.basis
  simpa only [marked,companion,← map_sub,S.action,Height.Abel.delta] using hh _ hu

end Endpoints

end Selection
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
