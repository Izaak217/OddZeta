module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchExteriorMarking
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weight two from the finite rational geometric presentations · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Alternating

open Finset
open scoped Classical

open Primitive Symbols
open scoped TensorProduct


variable {I V P : Type} [AddCommGroup V] [Module ℂ V] {D : Places V P}

/-- Finite rational geometric presentations. The choice of a common marked
space is allowed to depend on the finite list of arguments. -/
def Presentations (D : Places V P) : Prop :=
  ∀ {I : Type} [Fintype I] (x : I → ℂ), (∀ i, EndpointArgument (x i)) →
    Nonempty (Marking D x)

/-- The actual upper bound at weight two, after passing from rational
relations to the algebraic Fourier coefficients. -/
theorem pure_of_presentations (U : Universal D.v) (G : Presentations D)
    [Fintype I] (x : I → ℂ) (hx : ∀ i, EndpointArgument (x i))
    (c : I → AlgNumbers) (hs : SymmetricSum c (D.left ∘ x) (D.v ∘ x)) :
    (∑ i, c i • (li (x i) 2 - D.correction (x i))) ∈ degreeTwoPeriods := by
  obtain ⟨M⟩ := G x hx
  exact reassemble (c := c) (fun f ↦ M.rational_kernel _ (descend U x hx c hs f))

/-- The alternating test on brackets with the comparison proved from the
geometric presentations and rational descent. -/
def exterior (U : Universal D.v) (G : Presentations D) : D.Exterior (Square V) where
  pair := pair U
  alternating := fun x ↦ by rw [pair_apply,sub_self]
  test := test U
  pure := pure_of_presentations U G

/-- In a rational basis all coordinates are actual alternating tests with
algebraic values on every endpoint. -/
def exteriorCoordinates (U : Universal D.v) (G : Presentations D) :
    ExteriorCoordinates (exterior U G) := by
  let b := Module.Free.chooseBasis ℚ V
  refine ⟨_, coordinates b, coordinates_injective b, basic U b, ?_, ?_⟩
  · intro x _ i
    change coordinates b (-pair U (D.v (1 - x)) (D.v x)) i = _
    rw [← paired,map_neg (pair U),LinearMap.neg_apply]
  · intro x hx i
    obtain ⟨a,ha⟩ := rational U b i hx
    rw [← paired]
    change coordinates b (pair U (D.left x) (D.v x)) i ∈ AlgNumbers
    rw [ha]
    simp

end OddZeta.V3.Lerch.Alternating
end

#lint+ docBlameThm
