module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixFormula
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixRecipes · v3.0.0

Finite coefficients and enclosure programs for every ordinary coordinate.
-/

@[expose] public section

section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace Bracket

open MvPolynomial

variable {ι σ K : Type}

/-- Use a zero placeholder on grid coordinates. No call to any
ordinary coefficient oracle is needed on such a coordinate. -/
def streams (l : ι → Coordinate) (c : K → Enclosure) (v : σ → Enclosure)
    (p q : ι → Formula σ K) (i : ι) : Stream :=
  match l i with
  | .inl _ => rat 0
  | .inr _ => Formula.quotient v (Formula.encode c (p i)) (Formula.encode c (q i))

/-- Read the ordinary value, with the matching zero placeholder. -/
noncomputable def ordinary : Coordinate → ℝ
  | .inl _ => 0
  | .inr x => x

/-- The family of rational enclosures computed by certified refinement. -/
def enclosures (f : ι → Stream) (ht : ∀ i, Terminates (f i)) (i : ι) : Enclosure :=
  refine (f i) (ht i)

variable [Field K] [Algebra K ℝ]
    {x : σ → ℝ} {v : σ → Enclosure} {c : K → Enclosure}
    {l : ι → Coordinate} {p q : ι → Formula σ K}

/-- Coefficient certification is required only on the finitely many
constants actually occurring on an ordinary coordinate. -/
def Coefficients (l : ι → Coordinate) (c : K → Enclosure) (p q : ι → Formula σ K) : Prop :=
  ∀ i a, l i = .inr a → ∀ t ∈ (p i).constants ++ (q i).constants,
    Brackets (algebraMap K ℝ t) (c t)

/-- Rational expression data for the actual ordinary coordinates. -/
def Represents (l : ι → Coordinate) (x : σ → ℝ) (p q : ι → Formula σ K) : Prop :=
  ∀ i a, l i = .inr a → (q i).poly ≠ 0 ∧
    a = aeval x (p i).poly / aeval x (q i).poly

/-- Convergence of every component, including the formal denominator test. -/
theorem streams_converge (hx : AlgebraicIndependent K x)
    (hv : ∀ j, Brackets (x j) (v j)) (hc : Coefficients l c p q)
    (ho : Represents l x p q) (i : ι) :
    Converges (streams l c v p q i) (ordinary (l i)) := by
  rw [streams]
  rcases he : l i with ⟨r,k⟩|a
  · simpa only [ordinary,Rat.cast_zero] using rat_converges 0
  · obtain ⟨hq,ha⟩ := ho i a he
    have h := hc i a he
    have hm := Formula.converges_using hv (p i) (c := c)
      (fun t ht => h t (List.mem_append_left _ ht))
    have hn := Formula.converges_using hv (q i) (c := c)
      (fun t ht => h t (List.mem_append_right _ ht))
    rw [ordinary,ha]
    exact hm.quotient hn (Test.denominator_ne hx hq)

/-- The rational search for sufficient precision terminates at every
requested denominator, uniformly as an algorithm for the finite family. -/
theorem terminates (hx : AlgebraicIndependent K x)
    (hv : ∀ j, Brackets (x j) (v j)) (hc : Coefficients l c p q)
    (ho : Represents l x p q) (i : ι) :
    Terminates (streams l c v p q i) :=
  (streams_converge hx hv hc ho i).terminates

/-- The resulting family meets the input condition of the mixed selector. -/
theorem encloses (hx : AlgebraicIndependent K x)
    (hv : ∀ j, Brackets (x j) (v j)) (hc : Coefficients l c p q)
    (ho : Represents l x p q) :
    Encloses l (enclosures (streams l c v p q) (terminates hx hv hc ho)) := by
  intro i a he
  have h := (streams_converge hx hv hc ho i).brackets
  rw [show a = ordinary (l i) by rw [he,ordinary]]
  exact h

end Bracket

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
