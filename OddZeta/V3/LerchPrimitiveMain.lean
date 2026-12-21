module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveObstruction
public import OddZeta.V3.LerchPrimitiveCertificate
public import OddZeta.V3.LerchCriterion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Primitive interior rank from local arithmetic and finite residual inequalities · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {V P Y : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
  {D : Places V P} {J : Finset Index}

/-- A residual check uses only the entries of the original finite family
having the same prime, weight, frequency and period, and conductor dividing M. -/
def block (J : Finset Index) (i : Index) (M : ℕ) : Finset Index :=
  J.filter fun j => j.prime = i.prime ∧ j.k = i.k ∧ j.frequency = i.frequency ∧
    j.level = i.level ∧ j.f ∣ M

/-- The finitely many residual tests. Each test is an inequality on
algebraic numbers. No assertion about logarithmic or symbol rank appears. -/
def Tests (J : Finset Index) : Prop :=
  ∀ i ∈ J, ¬i.Endpoint → ∀ M : ℕ, ∀ [NeZero M], Residual i.p M i.period →
    letI : NeZero i.period := ⟨i.period_pos.ne'⟩
    Check i.prime i.period (2 * i.period * M) (fun j : block J i M => j.val)

/-- Empty residual lists need no tests. -/
theorem Avoids.tests (h : Avoids J) : Tests J :=
  fun i hi hn M _ hr => (h i hi hn M hr).elim

/-- The selected real-logarithm tests give full rank on a residual block. -/
theorem Tests.block_rank (K : Tests J) (H : Ordinary.Archimedean D)
    (i : Index) (hi : i ∈ J) (hn : ¬i.Endpoint) (M : ℕ) [NeZero M]
    (hr : Residual i.p M i.period) :
    LinearIndependent ℂ (fun j : block J i M => j.val.baseClass D.v) := by
  have : NeZero i.period := ⟨i.period_pos.ne'⟩
  exact (K i hi hn M hr).independent H rfl (fun j => (mem_filter.mp j.property).2.1)
    (fun j => (mem_filter.mp j.property).2.2.2.2.1)
    (fun j => (mem_filter.mp j.property).2.2.2.2.2)

/-- Full primitive interior rank. The nonordinary case uses the sharp
archimedean and primitive-place obstructions before invoking any short
inequality test. -/
theorem local_rank (H : Ordinary.Archimedean D) (T : Rotation.Action J D)
    (A : Supply J D.v) (K : Tests J) : Rotation.Local J D := by
  apply local_of_no_failure H T
  constructor
  intro R
  let i := R.x R.B.u
  have he : i.period = R.e := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (R.B.level R.B.u)
  have hq : i.p = R.q.val := congrArg Subtype.val (R.B.prime R.B.u)
  have hn : ¬i.Endpoint := fun h => R.B.period.ne (by rw [← he, i.period_one.mpr h])
  have hM : NeZero R.M := ⟨fun hz => NeZero.ne R.Q (by rw [R.B.full, hz, mul_zero])⟩
  have hr : Residual i.p R.M i.period := by rw [hq, he]; exact R.residual H A
  have hc := K.block_rank H i (R.B.source R.B.u) hn R.M hr
  let f : R.I → block J i R.M := fun j => ⟨R.x j, mem_filter.mpr
    ⟨R.B.source j, (R.B.prime j).trans (R.B.prime R.B.u).symm,
      R.B.weight j, R.B.frequency j, (R.B.level j).trans (R.B.level R.B.u).symm, R.B.divides j⟩⟩
  have hf : Function.Injective f := fun _ _ h => R.B.distinct (congrArg Subtype.val h)
  have hli : LinearIndependent ℂ (fun j => (R.x j).baseClass D.v) := hc.comp f hf
  have hz : (∑ j, R.c j • (R.x j).baseClass D.v) = 0 :=
    (total_sum R.B.full D.v R.x R.c R.q.val (fun j => congrArg Subtype.val (R.B.prime j))
      R.B.level R.B.divides).symm.trans R.relation
  exact R.B.active R.B.u (Fintype.linearIndependent_iff.mp hli R.c hz R.B.u)

variable {E : D.Exterior Y} {A : Selection (matrixOne J (D.diff ∘ D.v))}
    {B : Selection (matrixTwo J D.v E.pair)}

/-- The joint numerical criterion with the former local linear-rank
hypothesis replaced by explicit arithmetic and finite polynomial tests. -/
theorem criterion (C : Character.Systems) (tc : ∀ p s, (C.rows p s).FixedLine)
    (Z : ExteriorCoordinates E) (T : Rotation.Action J D) (H : Ordinary.Archimedean D)
    (F : Supply J D.v) (K : Tests J) (G : Boundary.Inputs J D)
    (rows : Products.Stages ((T.arithmetic (local_rank H T F K) G).toClassRanks Z A B)) :
    AlgebraicIndependent AlgNumbers (Sum.elim (entries J) Character.values) ↔
      (∀ i ∈ J, ¬i.Cubic) ∧
      LinearIndependent AlgNumbers (matrixOne J (D.diff ∘ D.v)) ∧
      LinearIndependent AlgNumbers (matrixTwo J D.v E.pair) :=
  joint_criterion C tc Z T (local_rank H T F K) G rows


end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
