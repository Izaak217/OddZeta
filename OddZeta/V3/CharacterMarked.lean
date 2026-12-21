module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterFaceTower
public import OddZeta.V3.CharacterOrientation
public import OddZeta.V3.CharacterDiagram
import Mathlib.Tactic.NormNum

/-! # Marking from the localization and logarithmic comparison rules · v3.0.0

A relative pair supplies exact sequences, Hodge strictness, and
comparison by integration. The external rules here refer to the
unprojected pair. The spectral projection, normalization, Tate diagonal,
and value of the off-diagonal integral are then determined in Lean.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Cube

open MeasureTheory

variable {K : Type} [Field K] {N d w : ℕ} {z : ℂ}

/-- The ambient localization sequence and the cube functional. -/
structure Localization (K : Type) [Field K] (N d : ℕ) where
  /-- The geometric face sequences before twisting. -/
  tower : FaceTower K N
  /-- Cohomology of the complement relative to the marked boundary. -/
  E : Space K
  /-- Residue on the removed torus. -/
  res : E →ₗ[K] tower.V d
  /-- Surjectivity of the residue. -/
  onto : Function.Surjective res
  /-- Image of the unit generator. -/
  unit : E
  /-- Exactness at the preceding term. -/
  zero : res unit = 0
  /-- Exactness at the middle term. -/
  ker : ∀ x, res x = 0 → ∃ a : K, x = a • unit
  /-- The oriented Betti cube functional. -/
  row : E →ₗ[K] K

namespace Localization

variable [CharZero K] (D : Localization K N d)

/-- From the face maps and localization, construct the filtered ambient
system on which the power projector can act. -/
def ambient (hN : 0 < N) (h : D.row D.unit = 1) : Ambient K N d where
  E := D.E
  V := D.tower.V d
  D :=
    { A := D.tower.filtered hN d
      res := D.res
      onto := D.onto
      unit := D.unit
      zero := D.zero
      ker := D.ker
      row := D.row
      one := h }
  powers _ := rfl

end Localization

/-- Hodge input on the face sequences for filtration degree d+1 after
the extra twist. The vanishing conditions are on pure Tate quotients,
not on the kernel of the full residue map. -/
structure Hodge (D : Localization ℂ N d) where
  /-- The same filtration index on each lower-dimensional term. -/
  F : ∀ q, Submodule ℂ (D.tower.V q)
  /-- The algebraic power map preserves this filtration. -/
  stable : ∀ v ∈ F d, D.tower.P d v ∈ F d
  /-- Pure Tate lines of lower weight have no such filtration step. -/
  tate : ∀ q < d, ∀ v ∈ F q, D.tower.top q v = 0
  /-- The attachment of a face is strict for the Hodge filtration. -/
  strict : ∀ q < d, ∀ v ∈ F (q+1), v ∈ (D.tower.attach q).range →
    ∃ u ∈ F q, D.tower.attach q u = v

namespace Hodge

variable {D : Localization ℂ N d} (P : Hodge D)

/-- A top-filtration vector whose last quotient vanishes can be lowered
through every face, all the way to the cohomology of a point. -/
theorem bound_at (q : ℕ) (hq : q ≤ d) (v : D.tower.V q) (hv : v ∈ P.F q)
    (h : D.tower.top q v = 0) : v = 0 := by
  induction q with
  | zero =>
    have he := LinearMap.mem_ker.mpr h
    rwa [D.tower.base, Submodule.mem_bot] at he
  | succ q ih =>
    have he := LinearMap.mem_ker.mpr h
    rw [D.tower.exact] at he
    obtain ⟨u, hu, rfl⟩ := P.strict q hq v hv he
    rw [ih (Nat.le_of_succ_le hq) u hu (P.tate q hq u hu), map_zero]

end Hodge

/-- The period comparison on the unprojected relative de Rham classes
with the canonical product orientation of the logarithmic torus. -/
structure Logarithmic (N d : ℕ) (z : ℂ) where
  /-- The localized pair and all face maps. -/
  D : Localization ℂ N d
  /-- Filtered realization and strictness. -/
  hodge : Hodge D
  /-- The ordered form, after comparison to the complex Betti space. -/
  omega : D.E
  /-- Its logarithmic extension at infinity gives Hodge level d+1. -/
  level : D.res omega ∈ hodge.F d
  /-- Pairing the volume class with the cube by integration. -/
  volume : D.row D.unit = ∫ _ : Fin (d+1) → ℝ, (1 : ℂ) ∂μ (d+1)
  /-- Pairing the logarithmic form with the oriented real cube. -/
  cube : D.row omega =
    ∫ x, (Pair.ordered (fun i => (x i : ℂ)) (-Pair.dlog z (fun i => (x i : ℂ)))).det ∂μ (d+1)
  /-- Normal-first residue marking on the product of loops. -/
  top : ∃ r : ℝ, 0 < r ∧ r < 1 ∧
    D.tower.top d (D.res omega) = (-1 : ℂ) ^ (d+1) * Pair.oriented r d

namespace Logarithmic

variable (D : Logarithmic N d z)

/-- The volume integral supplies the normalized cube row. -/
theorem unit : D.D.row D.D.unit = 1 := D.volume.trans (Pair.volume _)

/-- Ambient data after inducting through the exact face sequences. -/
def ambient (hN : 0 < N) : Ambient ℂ N d := D.D.ambient hN D.unit

/-- The Hodge and comparison hypotheses of the rank-two pullback are
obtained without assuming either entry of the final period matrix. -/
def form (hN : 0 < N) : Form (D.ambient hN).D z where
  omega := D.omega
  F := D.hodge.F d
  stable := D.hodge.stable
  bound := D.hodge.bound_at d le_rfl
  hodge := D.level
  top := by
    obtain ⟨r, hr, _, he⟩ := D.top
    exact he.trans (Pair.marked d hr)
  eval := D.cube.trans (Pair.cube_pairing d z)

end Logarithmic

variable {H : Subgroup Gamma}

/-- The ambient realization data indexed by the actual nonzero point. -/
structure Marked (H : Subgroup Gamma) {N : ℕ} (hN : 0 < N) (w : ℕ) (u : Point N) where
  /-- The arithmetic localization and face sequences. -/
  arithmetic : Localization ℚ_[2] N (w-1)
  /-- The image of the integral Betti marking is normalized. -/
  unit : arithmetic.row arithmetic.unit = 1
  /-- Galois equivariance and the action on the twisted residue. -/
  action : Action (arithmetic.ambient hN unit).D (fun g : H => tate g.val ^ w)
  /-- Integrations on the corresponding conjugate pairs. -/
  arch : ∀ x : (ZMod N)ˣ, Logarithmic N (w-1) (ZMod.stdAddChar (u.angle x))

namespace Marked

variable {hN : 0 < N} {u : Point N} (M : Marked H hN w u)

/-- Construct the normalized diagram from the original marked pairs. -/
def diagram : Diagram H w u where
  arithmetic := M.arithmetic.ambient hN M.unit
  action := M.action
  arch x := (M.arch x).ambient hN
  form x := (M.arch x).form hN

/-- The marked cube is disjoint from the removed divisor, in every
conjugate realization used in the comparison. -/
theorem disjoint (u : Point N) (x : (ZMod N)ˣ) (t : Fin w → ℝ)
    (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1) :
    Pair.normal (ZMod.stdAddChar (u.angle x)) (fun i => (t i : ℂ)) ≠ 0 :=
  Pair.closed_cube (Circle.norm_coe _) (phase_ne (u.angle_ne x)) t ht

/-- Actual period matrix in every realization, with the same Tate
normalization at all embeddings. -/
theorem comparison (hw : 1 < w) (x : (ZMod N)ˣ) :
    (M.diagram.form x).omega =
      HurwitzZeta.expZeta (ZMod.toAddCircle (u.angle x)) w • (M.diagram.arch x).D.unit +
        tau ^ w • (M.diagram.arch x).D.lift := by
  rw [← period_eq _ hw]
  exact M.diagram.comparison hw x

end Marked

end OddZeta.V3.Character.Cube

#lint+ docBlameThm
