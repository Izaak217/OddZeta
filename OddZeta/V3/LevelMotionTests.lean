module

import Batteries.Tactic.Lint
public import OddZeta.V3.FrobeniusParity
public import OddZeta.V3.PeriodFibre

/-! # Polynomial tests for mixed affine moments · v3.0.0

A regular coordinate of the original coefficient action multiplied
by a monomial of the retained path readings is regular on the
joint product. The total-degree cutoff is unchanged.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.LevelMotion


open scoped Classical
open GeneralMotion (Regular)
open Period (Powers moments)

variable {K A B S : Type} [Field K] [AddCommGroup S] [Module K S]
    [Fintype A] [Fintype B]

omit [Fintype A] in
/-- A test on the old coordinates remains regular on a product. -/
theorem regular_old {f : S → K} (hf : Regular f) :
    Regular (fun y : S × (A → K) => f y.1) := by
  simpa only [zero_add,LinearMap.fst_apply] using
    hf.affine 0 (LinearMap.fst K S (A → K))

/-- Each affine moment is the prescribed product of powers of linear entries. -/
theorem regular_moment {N : ℕ} (j : Powers A N) :
    Regular (fun y : S × (A → K) => moments N y.2 j) := by
  apply Regular.prod Finset.univ (fun a (y : S × (A → K)) => y.2 a ^ (j.val a).val)
  intro a _
  exact (Regular.linear ((LinearMap.proj a).comp (LinearMap.snd K S (A → K)))).pow _

/-- A linear test on the original coefficient row and all retained moments. -/
theorem regular_test {N : ℕ} {r : B → S → K} (hr : ∀ b, Regular (r b))
    (d : B × Powers A N → K) :
    Regular (fun y : S × (A → K) =>
      ∑ j, d j * (r j.1 y.1 * moments N y.2 j.2)) := by
  apply Regular.sum Finset.univ (fun j (y : S × (A → K)) => d j * (r j.1 y.1 * moments N y.2 j.2))
  intro j _
  exact (Regular.const _).mul ((regular_old (hr j.1)).mul (regular_moment j.2))
end OddZeta.V3.LevelMotion

#lint+ docBlameThm
