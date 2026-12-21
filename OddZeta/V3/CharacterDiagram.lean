module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterRealization
public import OddZeta.V3.CharacterField
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Comparison on the marked residue extensions · v3.0.0

The external geometric data concern the original pair, the Tate marking
and realization of its top pullback. The arithmetic and rational Betti
lifts in the realization formulas may be different from the ones fixed
by the cube row. The arithmetic change is removed in the quotient by
coboundaries. The Hodge change is removed by the imaginary-part reading.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Cube

open Motivic

variable {K E V : Type} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup V] [Module K V] {d w N : ℕ}

/-- Residue of a normalized top lift determines its lower correction
by the marked functional. -/
theorem Residue.change_lift (D : Residue K E V d) (x : E) (hx : D.res x = D.A.generator) :
    x = D.row x • D.unit + D.lift := by
  have h : x ∈ D.pullback := by
    rw [D.mem_pullback, hx, Filtered.generator, D.A.idempotent]
  simpa only [hx, D.A.generator_top, one_smul] using D.decompose h

/-- The off-diagonal coefficient at any lift of the marked generator. -/
def Action.atLift {G : Type} [Group G] {D : Residue K E V d} {δ : G → K}
    (U : Action D δ) (x : E) (g : G) : K :=
  D.row (U.act g x - δ g • x)

/-- Explicit change-of-splitting formula, before applying the twist. -/
theorem Action.change_lift {G : Type} [Group G] {D : Residue K E V d} {δ : G → K}
    (U : Action D δ) (x : E) (hx : D.res x = D.A.generator) (g : G) :
    U.atLift x g = U.entry g + (D.row x - D.row x * δ g) := by
  rw [atLift, map_sub, map_smul, smul_eq_mul]
  have he : D.row (U.act g x) = D.row x + U.entry g := by
    conv_lhs => rw [D.change_lift x hx]
    rw [map_add, map_smul, U.unit, map_add, map_smul, D.one, smul_eq_mul, mul_one]
    rfl
  rw [he]
  ring

variable {H : Subgroup Gamma}

/-- Normalization does not change the arithmetic extension class. -/
theorem Action.twisted_eq {E V : Type} [AddCommGroup E] [Module ℚ_[2] E]
    [AddCommGroup V] [Module ℚ_[2] V] {D : Residue ℚ_[2] E V d}
    (U : Action D (fun g : H => tate g.val ^ w))
    (x : E) (hx : D.res x = D.A.generator) :
    twisted w (U.atLift x) = twisted w U.entry := by
  apply (Submodule.Quotient.eq _).mpr
  refine ⟨D.row x, ?_⟩
  funext g
  change (((chi g.val).val : ℚ_[2]) ^ w - 1) * D.row x =
    ((chi g.val).val : ℚ_[2]) ^ w * U.atLift x g -
      ((chi g.val).val : ℚ_[2]) ^ w * U.entry g
  rw [U.change_lift x hx]
  have e := twist_mul g.val w
  linear_combination D.row x * e

/-- The imaginary-part reading is independent of the rational top lift. -/
theorem Residue.hodge_change {E V : Type} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup V] [Module ℂ V] (D : Residue ℂ E V d)
    (omega x : E) {q : ℚ} (hx : D.row x = q) (w : ℕ) :
    (D.row (omega - tau ^ w • x) / tau ^ w).im = (D.row omega / tau ^ w).im := by
  rw [map_sub, map_smul, smul_eq_mul, hx, sub_div,
    mul_div_cancel_left₀ _ (pow_ne_zero _ tau_ne), Complex.sub_im,
    ← Complex.ofReal_ratCast, Complex.ofReal_im, sub_zero]

/-- A marked ambient realization of a relative cube at level N.
The actual power action is the pullback by the (N+1)-st power. -/
structure Ambient (K : Type) [Field K] (N d : ℕ) where
  /-- Relative cohomology of the complement with its faces. -/
  E : Type
  /-- Additive law on the relative cohomology. -/
  [addE : AddCommGroup E]
  /-- Vector space structure on the relative cohomology. -/
  [modE : Module K E]
  /-- Relative torus quotient. -/
  V : Type
  /-- Additive law on this quotient. -/
  [addV : AddCommGroup V]
  /-- Vector space structure on this quotient. -/
  [modV : Module K V]
  /-- Localization, including the action on the quotient before twisting. -/
  D : Residue K E V d
  /-- Graded scalars are the powers of the common exponent. -/
  powers : ∀ q, D.A.val q = ((N+1 : ℕ) : K) ^ q

attribute [instance] Ambient.addE Ambient.modE Ambient.addV Ambient.modV

/-- The ambient realizations of one nontrivial argument. The scalar
character on the top residue is twisted by one extra Tate power. -/
structure Diagram (H : Subgroup Gamma) (w : ℕ) (u : Point N) where
  /-- The dyadic realization in a marked Betti frame. -/
  arithmetic : Ambient ℚ_[2] N (w-1)
  /-- Equivariant residue and the action on the top Tate quotient. -/
  action : Action arithmetic.D (fun g : H => tate g.val ^ w)
  /-- Archimedean realizations indexed by the embeddings of the common field. -/
  arch : (ZMod N)ˣ → Ambient ℂ N (w-1)
  /-- The original marked forms and their Hodge filtration. -/
  form : ∀ x, Form (arch x).D (ZMod.stdAddChar (u.angle x))

namespace Diagram

variable {u : Point N} (D : Diagram H w u)

/-- The exact arithmetic action read on the normalized top lift. -/
def b : H → ℚ_[2] := D.action.entry

/-- Its cocycle equation is a consequence of localization and equivariance. -/
theorem comp : D.b ∈ entries H w := fun g h => D.action.entry_mul g h

/-- The period in the normalized Betti frame at each embedding. -/
def pairing (x : (ZMod N)ˣ) : ℂ := (D.arch x).D.row (D.form x).omega

/-- The cube integral has the indicated dimension and argument. -/
theorem pairing_eq (hw : 1 < w) (x : (ZMod N)ˣ) : D.pairing x = u.value w x := by
  rw [pairing, (D.form x).eval, Point.value, Nat.sub_add_cancel (le_of_lt hw)]

/-- Comparison matrix in the two marked columns with no Tate ambiguity. -/
theorem comparison (hw : 1 < w) (x : (ZMod N)ˣ) :
    (D.form x).omega = u.value w x • (D.arch x).D.unit +
      tau ^ w • (D.arch x).D.lift := by
  let hf := D.form x
  have h := (D.arch x).D.decompose
    ((D.arch x).D.hodge_mem hf.F hf.stable hf.bound hf.hodge)
  rw [hf.eval, hf.top, Nat.sub_add_cancel (le_of_lt hw)] at h
  exact h

/-- External comparison of the top pullback in the mixed Tate category.
Both formulas permit arbitrary choices of lifts. The marked geometric
row is given by the cube functional on the forms and their transports. -/
structure Compatible {R : RowTheory H ℚ_[2]} (A : Extensions H R)
    (M : Realization H w (ZMod N)ˣ) (D : Diagram H w u) where
  /-- The motivic extension class after the Tate twist. -/
  motive : M.motivic
  /-- Dyadic realization in an arbitrary splitting of the marked top. -/
  etale : ∃ x : D.arithmetic.E, D.arithmetic.D.res x = D.arithmetic.D.A.generator ∧
    M.etale motive = twisted w (D.action.atLift x)
  /-- Hodge realization in rational Betti splittings. -/
  hodge : ∀ t, ∃ (x : (D.arch t).E) (q : ℚ),
    (D.arch t).D.res x = (D.arch t).D.A.generator ∧ (D.arch t).D.row x = q ∧
    M.hodge motive t =
      ((D.arch t).D.row ((D.form t).omega - tau ^ w • x) / tau ^ w).im
  /-- Geometric admissibility of the marked rank-two subquotient. -/
  geometric : A.realized w D.b (D.pairing 1)

variable {R : RowTheory H ℚ_[2]} {A : Extensions H R}
  {M : Realization H w (ZMod N)ˣ} {D : Diagram H w u}

/-- Normalized arithmetic marking follows from realization of the pullback. -/
theorem Compatible.twist (C : Compatible A M D) :
    M.etale C.motive = twisted w D.b := by
  obtain ⟨x, hx, he⟩ := C.etale
  exact he.trans (D.action.twisted_eq x hx)

/-- Hodge marking at the specified conjugate with the rational ambiguity removed. -/
theorem Compatible.reading (C : Compatible A M D) (hw : 1 < w) (t : (ZMod N)ˣ) :
    M.hodge C.motive t = (u.value w t / tau ^ w).im := by
  obtain ⟨x, q, _, hx, he⟩ := C.hodge t
  rw [he, Residue.hodge_change _ _ _ hx, ← D.pairing_eq hw t]
  rfl

end Diagram

/-- At one weight the marked comparisons use the same realization
on all original unprojected columns. -/
structure Weight (p : Finset Nat.Primes) (s : Finset Index) (w : ℕ)
    (H : Subgroup Gamma) (R : RowTheory H ℚ_[2]) (A : Extensions H R) where
  /-- The common cohomology and realization functors. -/
  realization : Realization H w (ZMod (level s))ˣ
  /-- The relative cube comparisons. -/
  diagram : ∀ i : Grade p s w, Diagram H w (point i)
  /-- Compatibility with the marked geometric systems. -/
  compatible : ∀ i, Diagram.Compatible A realization (diagram i)

variable {p : Finset Nat.Primes} {s : Finset Index} {R : RowTheory H ℚ_[2]}
  {A : Extensions H R}

/-- Geometric realization of the actual pairs supplies all the arithmetic
and Hodge data for the numerical character argument. -/
def Weight.nonsingular (D : Weight p s w H R A) (hw : 1 < w) : Nonsingular p s w H R A where
  b i := (D.diagram i).b
  realized i := by
    rw [← (D.diagram i).pairing_eq hw]
    exact (D.compatible i).geometric
  source := Classical.choice <| D.realization.source hw
    (fun i => (D.compatible i).motive) (fun i => (D.diagram i).b)
    (fun i x => (point i).value w x) (fun i => (D.compatible i).twist)
    (fun i => (D.compatible i).reading hw)

/-- The higher character degree, after normalization and projection. -/
def Weight.degree (D : Weight p s w H R A) (hw : 1 < w) (scale : Kummer.ScaleRule R) :
    Degree p s w H R :=
  ((D.nonsingular hw).rawDegree hw scale).degree hw scale

end OddZeta.V3.Character.Cube

#lint+ docBlameThm

