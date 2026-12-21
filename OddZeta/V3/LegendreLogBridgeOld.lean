module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreLogBridgeTensor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Legendre logarithmic quotient · v3.0.3

The old formal space uses prime classes, the primitive character
directions in weight one, and one full phase row for each damped
order-one value. The set of directions is common to all curves.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.LogBridge

open Lerch Lerch.Primitive
open scoped Classical TensorProduct

open Character.Kummer

/-- Every first-order damped index, at arbitrary allowed level. -/
abbrev Damped := {i : Lerch.Index // i.k = 1}

/-- Exactly one whole weighted unit row per primitive weight-one character. -/
def unitClass (i : Abelian.WeightOne) : V :=
  ∑ a : (ZMod i.val.f)ˣ, Abelian.weight i a • bracket (modulus a.val)

/-- Exactly one whole Fourier row per damped logarithm. -/
def dampedClass (i : Damped) : V :=
  ∑ a : i.val.Phases, i.val.scalar a • (-bracket (1 - i.val.radical a))

/-- The algebraic coefficient character row gives the canonical Lerch unit. -/
theorem embed_unit (i : Abelian.WeightOne) :
    embed (unitClass i) = Abelian.unit bracketTensor i := by
  simp only [unitClass,map_sum,map_smul,embed_bracket,Abelian.unit]

/-- Agreement of the first-order Fourier row with the canonical Lerch class. -/
theorem embed_damped (i : Damped) :
    embed (dampedClass i) = i.val.firstClass bracketTensor := by
  have hn : ¬i.val.Special := fun h => by have := h.2.1; have := i.property; omega
  simp only [dampedClass,map_sum,map_smul,map_neg,embed_bracket,Index.firstClass,Index.sample,
    ite_eq_right hn]
  rfl

/-- Labels of all old logarithmic combinations. -/
abbrev Earlier := Nat.Primes ⊕ Abelian.WeightOne ⊕ Damped

/-- The three types of logarithmic directions before quotienting. -/
def oldClass : Earlier → V :=
  Sum.elim (fun p => bracket (p.val:ℂ)) (Sum.elim unitClass dampedClass)

/-- The formal common old subspace Λ. -/
def prior : Submodule AlgNumbers V :=
  Submodule.span AlgNumbers (Set.range oldClass)

/-- The evaluated common old subspace, with all logarithm lifts taken
modulo the algebraic Tate line. -/
def known : Submodule AlgNumbers ℂ :=
  prior.map reading ⊔ Submodule.span AlgNumbers {tau}

/-- The old subspace contains the branch period. -/
theorem tau_mem : tau ∈ known :=
  (show Submodule.span AlgNumbers {tau} ≤ known from le_sup_right)
    (Submodule.subset_span (Set.mem_singleton _))

/-- Every old formal vector has an old reading. -/
theorem read_mem {x : V} (hx : x ∈ prior) : reading x ∈ known :=
  (show prior.map reading ≤ known from le_sup_left) ⟨x,hx,rfl⟩

/-- The prime reading is the real logarithm with no Tate correction. -/
theorem read_prime (p : Nat.Primes) : reading (bracket (p.val:ℂ)) = Real.log p.val := by
  rw [reading,LinearMap.comp_apply,embed_bracket]
  exact Abelian.canonical.prime_log p

/-- The primitive unit combination evaluates to its actual L-value. -/
theorem read_unit (i : Abelian.WeightOne) : reading (unitClass i) = i.val.value := by
  rw [reading,LinearMap.comp_apply,embed_unit]
  exact Abelian.canonical.unit_log i

end OddZeta.V3.Legendre.LogBridge
end

#lint+ docBlameThm
