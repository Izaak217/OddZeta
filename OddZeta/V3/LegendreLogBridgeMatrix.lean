module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreLogBridgeClasses
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Legendre logarithmic quotient · v3.0.3

The formal symmetric and logarithmic parts embed in the same
space as the computed matrix. The two maps agree row by row, so all
selections, including repeated positions, have equal algebraic rank.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.LogBridge

open Lerch Lerch.Primitive
open scoped Classical TensorProduct

open Submodule

open Third Third.Dependent

variable {I : Type} {J : I → Type} {D : Samples J} [∀ i, Fintype (J i)] {s : D.Selection}
variable {g : Differential s}

/-- The rank of a family is unchanged by an injective linear realization. -/
theorem map_dimension {U X Y : Type} [AddCommGroup X] [Module AlgNumbers X]
    [AddCommGroup Y] [Module AlgNumbers Y] (x : U → X) (f : X →ₗ[AlgNumbers] Y)
    (hf : Function.Injective f) :
    Module.finrank AlgNumbers (span AlgNumbers (Set.range (f ∘ x))) =
      Module.finrank AlgNumbers (span AlgNumbers (Set.range x)) := by
  rw [Set.range_comp,← Submodule.map_span]
  exact (Submodule.equivMapOfInjective f hf _).finrank_eq.symm

/-- Dimension of all the logarithmic directions, shared across the curves. -/
theorem Comparison.pole_dimension (t : Comparison) (g : Differential s) :
    Module.finrank AlgNumbers (span AlgNumbers (Set.range (known.mkQ ∘ g.L))) =
      Module.finrank AlgNumbers (span AlgNumbers (Set.range (prior.mkQ ∘ poleClass g))) := by
  have he : known.mkQ ∘ g.L = realize ∘ prior.mkQ ∘ poleClass g := funext (fun p => (pole_realize g p).symm)
  rw [he]
  exact map_dimension _ _ t.injective

/-- Evaluation of an algebraic matrix row using the actual complement basis. -/
def matrixMap (c : Complement g known) :
    (Pair (Third.Dependent.Fiber s) ⊕ c.W → AlgNumbers) →ₗ[AlgNumbers]
      (Pair (Third.Dependent.Fiber s) → AlgNumbers) × Evaluated where
  toFun x := (fun j => x (.inl j),∑ a, x (.inr a) • known.mkQ (c.w a))
  map_add' x y := by
    apply Prod.ext
    · rfl
    simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib,Prod.snd_add]
  map_smul' a x := by
    apply Prod.ext
    · rfl
    change (∑ i, (a * x (.inr i)) • known.mkQ (c.w i)) =
      a • (∑ i, x (.inr i) • known.mkQ (c.w i))
    simp only [Finset.smul_sum,mul_smul]

/-- The complementary coordinates retain all formal information in the
computed row. -/
theorem matrix_injective (c : Complement g known) : Function.Injective (matrixMap c) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro x hx
  have h₁ : (fun j => x (.inl j)) = 0 := congrArg Prod.fst hx
  have h₂ : ∑ a, x (.inr a) • known.mkQ (c.w a) = 0 := congrArg Prod.snd hx
  funext a
  rcases a with j|i
  · exact congrFun h₁ j
  exact Fintype.linearIndependent_iff.mp c.independent (fun a => x (.inr a)) h₂ i

variable [∀ i, LinearOrder (J i)]

/-- The row of the formal rank formula, with one symmetric coordinate
per unordered basis pair and a single logarithmic quotient for every curve. -/
def formalRow (g : Differential s) (p : Square J) :
    (Pair (Third.Dependent.Fiber s) → AlgNumbers) × Residue :=
  (fun u => (symmetricRow s p u:AlgNumbers),prior.mkQ (totalClass g p))

/-- The realization leaves the symmetric part untouched. -/
def rowMap (s : D.Selection) :
    ((Pair (Third.Dependent.Fiber s) → AlgNumbers) × Residue) →ₗ[AlgNumbers]
      (Pair (Third.Dependent.Fiber s) → AlgNumbers) × Evaluated :=
  LinearMap.prodMap LinearMap.id realize

/-- Both presentations agree before using any arithmetic comparison. -/
theorem matrix_agrees (c : Complement g known) (p : Square J) :
    matrixMap c (c.matrix p) = rowMap s (formalRow g p) := by
  apply Prod.ext
  · rfl
  change (∑ a, c.logRow p a • known.mkQ (c.w a)) = realize (prior.mkQ (totalClass g p))
  rw [total_realize,c.logRow_eq]

/-- Equality of ranks for arbitrary selected lists. -/
theorem Comparison.dimension (t : Comparison) (c : Complement g known)
    {U : Type} (b : U → Square J) :
    Module.finrank AlgNumbers (span AlgNumbers (Set.range (c.matrix ∘ b))) =
      Module.finrank AlgNumbers (span AlgNumbers (Set.range (formalRow g ∘ b))) := by
  have hi : Function.Injective (rowMap s) := by
    intro x y h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    exact Prod.ext h₁ (t.injective h₂)
  have he : matrixMap c ∘ c.matrix ∘ b = rowMap s ∘ formalRow g ∘ b := by
    funext u
    exact matrix_agrees c (b u)
  rw [← map_dimension _ _ (matrix_injective c),← map_dimension (formalRow g ∘ b) _ hi,he]

end OddZeta.V3.Legendre.LogBridge
end

#lint+ docBlameThm
