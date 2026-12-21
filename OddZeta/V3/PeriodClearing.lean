module

import Batteries.Tactic.Lint
public import OddZeta.V3.PeriodCyclic
public import OddZeta.BettiRows
public import Mathlib.GroupTheory.Solvable



/-! # Relative fixed-line detection with a common coefficient row · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Period


variable {Γ K F A : Type} [Group Γ] [Field K] [Field F] [Algebra F ℂ]

/-- The two tensor factors may have different ranks. -/
def PairClosed (R : RowTheory Γ K) : Prop :=
  ∀ (A B : Type) [Fintype A] [Fintype B] (r : Γ → A → K) (b : A → ℂ)
    (u : Γ → B → K) (v : B → ℂ), R.presented A r b → R.presented B u v →
    R.presented (A × B) (fun g j => r g j.1 * u g j.2) (fun j => b j.1 * v j.2)

/-- Finite coefficient lists have a common denominator and a single
cyclic presentation. The solvable action applies only to this old row. -/
structure Clearing (R : RowTheory Γ K) (c : A → F) where
  /-- Basis indices of the old system. -/
  B : Type
  /-- Finite rank. -/
  [finite : Fintype B]
  /-- Old arithmetic rows. -/
  r : Γ → B → K
  /-- Old complex entries. -/
  b : B → ℂ
  /-- Coefficients after simultaneous clearing. -/
  d : B × A → AlgNumbers
  /-- The common multiplier. -/
  scalar : ℂ
  /-- The operation is reversible. -/
  nonzero : scalar ≠ 0
  /-- The list, not only its span, is represented. -/
  clear : ∀ i, (∑ j, algebraMap AlgNumbers ℂ (d (j,i)) * b j) =
    scalar * algebraMap F ℂ (c i)
  /-- The comparison is available to the fixed-line test. -/
  presented : R.presented B r b
  /-- Spanning survives finite extensions. -/
  cyclic : ∀ H : Subgroup Γ, H.index ≠ 0 → Cyclic H r
  /-- An ambient solvable representation. -/
  S : Type
  /-- Group law on this image. -/
  [group : Group S]
  /-- The coefficient image is solvable. -/
  [solvable : Group.IsSolvable S]
  /-- Action on the old system. -/
  σ : Γ →* S
  /-- The action factors through this group. -/
  fixed : ∀ h ∈ σ.ker, ∀ g, r (h * g) = r g

/-- The quantified coefficient input is independent of the new entries. -/
def SolvableBase (R : RowTheory Γ K) (F : Type) [Field F] [Algebra F ℂ] : Prop :=
  ∀ (A : Type) [Fintype A] (c : A → F), Nonempty (Clearing R c)

/-- Spanning over every finite restriction after fixing any solvable base. -/
def RelativeOrbit (u : Γ → A → K) : Prop :=
  ∀ (S : Type) [Group S] [Group.IsSolvable S] (σ : Γ →* S)
    (H : Subgroup Γ), H.index ≠ 0 → Cyclic (σ.ker ⊓ H) u

/-- Applying the single fixed-line input to the tensor of the two rows
eliminates arbitrary old coefficients. -/
theorem zero_by_clearing [Fintype A] {R : RowTheory Γ K} (test : R.FixedLine)
    (pair : PairClosed R) {u : Γ → A → K} {v : A → ℂ}
    (h : R.presented A u v) (tr : Transport u) (hr : RelativeOrbit u)
    {c : A → F} (p : Clearing R c) (hc : (∑ i, c i • v i) = 0) : ∀ i, c i = 0 := by
  classical
  let := p.finite
  let := p.group
  let := p.solvable
  have hd : p.d = 0 := by
    apply test _ _ _ (pair p.B A p.r p.b u v p.presented h)
    · intro H hH
      exact cyclic_pair inf_le_right (p.cyclic H hH)
        (hr p.S p.σ H hH) (fun k hk g _ => p.fixed k hk.1 g) tr
    · rw [Fintype.sum_prod_type, Finset.sum_comm]
      calc
        _ = ∑ i, (∑ j, algebraMap AlgNumbers ℂ (p.d (j,i)) * p.b j) * v i := by
          simp only [Finset.sum_mul, mul_assoc]
        _ = p.scalar * ∑ i, c i • v i := by
          simp only [p.clear, Algebra.smul_def, Finset.mul_sum, mul_assoc]
        _ = 0 := by rw [hc, mul_zero]
  intro i
  have hm := (p.clear i).symm
  rw [hd] at hm
  simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero] at hm
  exact (map_eq_zero_iff _ (algebraMap F ℂ).injective).mp
    ((mul_eq_zero.mp hm).resolve_left p.nonzero)

/-- A common field of definition for all coefficient tests suffices.
For varying fields one applies the previous result inside each test. -/
theorem over_base [Fintype A] {R : RowTheory Γ K} (test : R.FixedLine)
    (pair : PairClosed R) (base : SolvableBase R F) {u : Γ → A → K} {v : A → ℂ}
    (h : R.presented A u v) (tr : Transport u) (hr : RelativeOrbit u) :
    LinearIndependent F v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  obtain ⟨p⟩ := base A c
  exact zero_by_clearing test pair h tr hr p hc

end OddZeta.V3.Period

#lint+ docBlameThm
