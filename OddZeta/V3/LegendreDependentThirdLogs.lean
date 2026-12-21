module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreDependentThirdDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Dependent third-kind values · v3.0.2

An actual sublist of the pole logarithms is selected modulo a linear
space of old constants. Taking the full ordinary field as that space works
for the upper bound. The comparison step will use the Kummer quotient.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Third.Dependent

open Forms Forms.Abel Beta
open scoped Classical

open Submodule

variable {I : Type} {J : I → Type} {D : Samples J} [∀ i, Fintype (J i)] {s : D.Selection}
variable {C : Type} [Field C] [Algebra C ℂ]
variable {g : Differential s} {H : Submodule C ℂ} {B : IntermediateField ℚ ℂ}

/-- A basis of the pole logarithms modulo the chosen old complex constants. -/
structure Complement (g : Differential s) (H : Submodule C ℂ) where
  /-- Label type, possibly empty. -/
  W : Type
  /-- Size is finite because this is an actual sublist. -/
  finite : Fintype W
  /-- Positions in the original table of logarithms. -/
  pick : W ↪ Square J
  /-- Independence of the projected logarithms. -/
  independent : LinearIndependent C (H.mkQ ∘ g.L ∘ pick)
  /-- Their classes span every projected logarithm. -/
  spans : span C (Set.range (H.mkQ ∘ g.L ∘ pick)) = span C (Set.range (H.mkQ ∘ g.L))

attribute [instance] Complement.finite

/-- A complement always exists, including for tables with no logarithmic directions. -/
theorem Differential.exists_complement [Fintype I] (g : Differential s) (H : Submodule C ℂ) :
    Nonempty (Complement g H) := by
  obtain ⟨W,t,ht,hs,hu⟩ := exists_linearIndependent' C (H.mkQ ∘ g.L)
  exact ⟨⟨W,Fintype.ofInjective t ht,⟨t,ht⟩,hu,hs⟩⟩

/-- The actual complex values of the chosen logarithms. -/
def Complement.w (c : Complement g H) : c.W → ℂ := g.L ∘ c.pick

/-- Every logarithm reduces to the chosen ones modulo old constants. -/
theorem Complement.reduce (c : Complement g H) (p : Square J) :
    ∃ v : c.W → C, g.L p - (∑ a, v a • c.w a) ∈ H := by
  have hx : H.mkQ (g.L p) ∈ span C (Set.range (H.mkQ ∘ g.L ∘ c.pick)) := by
    rw [c.spans]
    exact subset_span ⟨p,rfl⟩
  obtain ⟨v,hv⟩ := (mem_span_range_iff_exists_fun C).mp hx
  refine ⟨v,(Submodule.Quotient.mk_eq_zero H).mp ?_⟩
  change H.mkQ (g.L p - (∑ a, v a • c.w a)) = 0
  simp only [map_sub,map_sum,map_smul]
  exact sub_eq_zero.mpr hv.symm

/-- The selected complement produces an actual rational expansion. -/
def Complement.expansion {H : Submodule ℚ ℂ} (c : Complement g H) (h : H ≤ B.toSubalgebra.toSubmodule) :
    Expansion g B c.w where
  row p := (c.reduce p).choose
  old p := by
    apply h
    simpa only [Rat.smul_def] using (c.reduce p).choose_spec

end OddZeta.V3.Legendre.Third.Dependent
end

#lint+ docBlameThm
