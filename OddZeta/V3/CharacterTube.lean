module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterFaceChart
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.Homotopy.Basic
import Mathlib.Tactic.FunProp

/-! # A cofinal family of polydisks for the suspension · v3.0.0

Every complex base point has arbitrarily small open polydisks staying
off the deleted divisor, avoiding the opposite faces and meeting only
the faces through that point. Their full inverse images are described
by a single affine-torus chart.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Cube.Suspension

variable {n : ℕ} {z : ℂ} {e : Fin n → Bool} {c : Fin n → ℂ}

/-- Orientation at the given point. -/
def atFace (t : Base z n) (i : Fin n) : Bool := decide (t.val i = 1)

/-- Center in oriented coordinates. -/
def center (t : Base z n) := oriented (atFace t) t.val

/-- The base is recovered after changing coordinates twice. -/
theorem oriented_twice {K : Type} [Field K] (e : Fin n → Bool) (c : Fin n → K) :
    oriented e (oriented e c) = c := funext fun _ => value_value _ _

/-- No complementary face passes through the center. -/
theorem center_ne (t : Base z n) (i : Fin n) : center t i ≠ 1 := by
  by_cases h : t.val i = 1 <;> simp [center, oriented, atFace, value, h]

/-- Exactly the original faces through the point contribute contracting coordinates. -/
theorem center_zero (t : Base z n) (i : Fin n) :
    center t i = 0 ↔ t.val i = 0 ∨ t.val i = 1 := by
  by_cases h : t.val i = 1 <;> simp [center, oriented, atFace, value, h]

/-- An adapted polydisk in oriented coordinates. -/
structure Patch (z : ℂ) (e : Fin n → Bool) (c : Fin n → ℂ) where
  /-- Radius for the maximum metric. -/
  r : ℝ
  /-- The center belongs to the open polydisk. -/
  pos : 0 < r
  /-- No point lies on the deleted divisor. -/
  safe : ∀ p ∈ Metric.ball c r, Pair.normal z (oriented e p) ≠ 0
  /-- The complementary face never occurs. -/
  opp : ∀ p ∈ Metric.ball c r, ∀ i, p i ≠ 1
  /-- No new original face occurs. -/
  stable : ∀ p ∈ Metric.ball c r, ∀ i, p i = 0 → c i = 0

/-- Continuity of the normal equation in either orientation of each coordinate. -/
theorem continuous_normal (z : ℂ) (e : Fin n → Bool) :
    Continuous (fun p : Fin n → ℂ => Pair.normal z (oriented e p)) := by
  have h : Continuous (oriented (K := ℂ) e) := by
    apply continuous_pi
    intro i
    cases he : e i <;> simp [oriented, he, value] <;> fun_prop
  unfold Pair.normal
  fun_prop

/-- Adapted polydisks of arbitrarily small radius exist at every actual point. -/
theorem patch_exists (t : Base z n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : Patch z (atFace t) (center t), P.r ≤ δ := by
  let c := center t
  let e := atFace t
  let U := {p : Fin n → ℂ | Pair.normal z (oriented e p) ≠ 0}
  let V (i : Fin n) := {p : Fin n → ℂ | p i ≠ 1 ∧ (p i = 0 → c i = 0)}
  have hu : IsOpen U := isOpen_ne.preimage (continuous_normal z e)
  have hv (i : Fin n) : IsOpen (V i) := by
    by_cases hi : c i = 0
    · simp only [V, hi, implies_true, and_true]
      exact isOpen_ne.preimage (continuous_apply i)
    · have he : V i = {p : Fin n → ℂ | p i ≠ 1} ∩ {p | p i ≠ 0} := by
        ext p
        simp [V, hi]
      rw [he]
      exact (isOpen_ne.preimage (continuous_apply i)).inter
        (isOpen_ne.preimage (continuous_apply i))
  have hc : c ∈ U ∩ ⋂ i, V i := by
    constructor
    · change Pair.normal z (oriented (atFace t) (oriented (atFace t) t.val)) ≠ 0
      rw [oriented_twice]
      exact t.property
    · exact Set.mem_iInter.mpr fun i => ⟨center_ne t i, id⟩
  obtain ⟨ε, hε, hs⟩ := Metric.isOpen_iff.mp (hu.inter (isOpen_iInter_of_finite hv)) c hc
  have hm := Metric.ball_subset_ball (min_le_left ε δ) (x := c)
  refine ⟨⟨min ε δ, lt_min hε hδ, fun p hp => (hs (hm hp)).1, ?_, ?_⟩, min_le_right _ _⟩
  · exact fun p hp i => (Set.mem_iInter.mp (hs (hm hp)).2 i).1
  · exact fun p hp i => (Set.mem_iInter.mp (hs (hm hp)).2 i).2

namespace Patch

variable (P : Patch z e c)

/-- Full inverse image of the base disk in the affine-torus coordinates. -/
abbrev Total := {p : Coord ℂ n // products p ∈ Metric.ball c P.r}

/-- In these coordinates, all points of the inverse image lie in the chosen chart. -/
theorem marked (x : Space (face z n)) (h : oriented e x.base.val ∈ Metric.ball c P.r) :
    Marked e x := by
  intro i hi
  have he := x.prod (i, !(e i))
  rw [hi, zero_mul] at he
  change 0 = value (!(e i)) (x.base.val i) at he
  rw [value_not, eq_comm, sub_eq_zero] at he
  exact P.opp _ h i he.symm

/-- Every point over a disk missing the whole boundary belongs to the open suspension. -/
theorem open_of_disjoint (hc : ∀ i, c i ≠ 0) (x : Space (face z n))
    (h : oriented e x.base.val ∈ Metric.ball c P.r) : ∀ i, x.u i ≠ 0 := by
  rintro ⟨i,j⟩ hi
  by_cases he : j = e i
  · subst j
    exact hc i (P.stable _ h i ((x.prod (i, e i)).symm.trans (by rw [hi, zero_mul])))
  · have hb : j = !(e i) := by cases j <;> cases he' : e i <;> simp_all
    exact P.marked x h i (hb ▸ hi)

/-- Inclusion in the entire chart domain. -/
def domain (p : P.Total) : Domain z e := ⟨p.val, P.safe _ p.property⟩

/-- The preimage of the boundary is exactly the locus of vanishing products. -/
theorem boundary_iff (p : P.Total) :
    boundary (assemble (P.domain p)) ↔ ∃ i, products p.val i = 0 :=
  boundary_products _ (P.opp _ p.property)

end Patch


end OddZeta.V3.Character.Cube.Suspension

#lint+ docBlameThm
