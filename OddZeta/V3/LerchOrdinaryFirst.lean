module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchOrdinaryPlaces
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The first matrix on the ordinary table · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open Finset Boundary
open scoped Classical


namespace Ordinary

variable {V P : Type} [AddCommGroup V] [Module ℂ V] {D : Places V P}
    {J : Finset Index} {n : ℕ}

/-- A finite set drawn from the retained entries of table (1). -/
def Table (J : Finset Index) : Prop := ∀ i ∈ J, i.f = 1 ∧ Retained i

/-- The unscaled ordinary class has the indicated two cases at the endpoints. -/
def raw (D : Places V P) (i : Index) : V :=
  if i.h = 1 then difference D i.prime else total D i.prime

/-- The common nonzero numerical factor for both matrix normalizations. -/
def coefficient (i : Index) : ℂ := -((Real.sqrt i.p : ℂ) ^ i.h)

/-- Both real powers of the square root are nonzero. -/
theorem coefficient_ne (i : Index) : coefficient i ≠ 0 := by
  have hp : (0 : ℝ) < i.p := by exact_mod_cast i.hp.pos
  exact neg_ne_zero.mpr (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr hp).ne'))

/-- Bring the Fourier profile of an ordinary index to its unique conductor. -/
theorem ordinary_class (D : Places V P) (i : Index) (he : i.Endpoint) (hf : i.f = 1) :
    endpointClass D.v i.p i.h i.χ = raw D i := by
  have hu {m : ℕ} [NeZero m] (h : i.f = m) :
      endpointClass D.v i.p i.h i.χ = endpointClass D.v i.p i.h (i.atLevel h) := by
    subst m
    rfl
  exact (hu hf).trans (trivial_class D i.prime _ _ (i.boundary_h he))

namespace Table

variable (H : Table J)

include H in
/-- Every low-order row of the table has conductor one. -/
theorem conductor (i : lowPart J n) : i.val.f = 1 := (H _ (mem_filter.mp i.property).1).1

/-- Recover both parts of the low-order condition. -/
theorem low (i : lowPart J n) : i.val.Low n := (mem_filter.mp i.property).2

include H in
/-- Two entries with the same prime and the same endpoint in one weight coincide. -/
theorem ext (i j : lowPart J n) (hp : i.val.prime = j.val.prime)
    (hh : i.val.h = j.val.h) : i = j := by
  exact Subtype.ext (i.val.boundary_ext j.val (low i).1 (low j).1 hp
    ((low i).2.trans (low j).2.symm) (H.conductor i) (H.conductor j)
    (Prod.ext hh (Subsingleton.elim _ _)))

include H in
/-- Precisely the retained first-order endpoints have h = 1 and prime at least 7. -/
theorem first (i : lowPart J 1) : i.val.h = 1 ∧ 7 ≤ i.val.p := by
  have hr := (H _ (mem_filter.mp i.property).1).2
  have hk := (low i).2
  rcases (i.val.endpoint_data (low i).1).2 with ⟨ha, hh⟩ | ⟨ha, hh⟩
  · norm_num [Retained, ha, hk] at hr
    exact ⟨hh, hr⟩
  · norm_num [Retained, ha, hk] at hr

include H in
/-- The second-order whole shift has no dyadic row in the retained table. -/
theorem second (i : lowPart J 2) (hh : i.val.h ≠ 1) : 2 < i.val.p := by
  have hr := (H _ (mem_filter.mp i.property).1).2
  have ha := ((i.val.endpoint_data (low i).1).2.resolve_left (fun h => hh h.2)).1
  have hk := (low i).2
  norm_num [Retained, ha, hk] at hr
  exact hr

include H in
/-- No ordinary cubic exception is in the retained list. -/
theorem no_cubic (i : J) : ¬i.val.Cubic := by
  rintro ⟨hp, hk, ha, _⟩
  have hr := (H _ i.property).2
  norm_num [Retained, ha, hk, hp] at hr

include H in
/-- At weight one the real normalization is exactly the scalar multiplying the
valuation-difference profile of the quadratic ratio. -/
theorem matrix_one (D : Places V P) (i : lowPart J 1) :
    matrixOne J (D.diff ∘ D.v) i =
      coefficient i.val • D.diff (difference D i.val.prime) := by
  have he : endpointClass (D.diff ∘ D.v) i.val.p i.val.h i.val.χ =
      D.diff (endpointClass D.v i.val.p i.val.h i.val.χ) := by
    simp only [endpointClass, Function.comp_apply, map_sum, map_smul]
  rw [matrixOne, he, ordinary_class D _ (low i).1 (H.conductor i), raw,
    ite_eq_left (H.first i).1, coefficient, neg_smul]

include H in
/-- The entire first matrix has full column rank on every ordinary retained list. -/
theorem rank_one (A : Quadratic D) :
    LinearIndependent AlgNumbers (matrixOne J (D.diff ∘ D.v)) := by
  have hinj : Function.Injective (fun i : lowPart J 1 => i.val.prime) :=
    fun i j hp => H.ext i j hp ((H.first i).1.trans (H.first j).1.symm)
  have hl := A.independent (fun i : lowPart J 1 => i.val.prime) hinj (fun i => (H.first i).2)
  have he : matrixOne J (D.diff ∘ D.v) = fun i : lowPart J 1 =>
      coefficient i.val • D.diff (difference D i.val.prime) := funext (H.matrix_one D)
  rw [he]
  exact (scale_independent hl _ (fun i => coefficient_ne i.val)).restrict_scalars' AlgNumbers

end Table

end Ordinary

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
