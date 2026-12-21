module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterCompletion
public import OddZeta.V3.CharacterCohomology
public import OddZeta.V3.CharacterLattice

/-! # Obtaining the common arithmetic realization from coefficient systems · v3.0.0

The extension comparison is required for single integral classes and
the corresponding finite and completed geometric fibers, with the same
Tate marking throughout. No assertion on arbitrary tensor objects is
deduced from comparison for an individual extension.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Motivic

open IntegralExtension Cube.Suspension
open scoped Topology

variable {H : Subgroup Gamma} {w : ℕ} {X : Type}

/-- Surjectivity after tensoring with the rationals clears one denominator. -/
theorem clear_class {B V : Type} [AddCommGroup B] [AddCommGroup V] [Module ℚ V]
    (f : B →+ V) (h : Submodule.span ℚ (Set.range f) = ⊤) (v : V) :
    ∃ d : ℕ, 0 < d ∧ ∃ c : B, f c = d • v := by
  have hm : v ∈ Submodule.span ℚ (Set.range f) := by rw [h]; exact Submodule.mem_top
  obtain ⟨n,hn,c,hc⟩ := Lattice.denominator f.toIntLinearMap.range hm
  change f c = n • v at hc
  refine ⟨n.natAbs, Int.natAbs_pos.mpr hn, ?_⟩
  rw [← Nat.cast_smul_eq_nsmul ℤ, Int.natCast_natAbs]
  rcases le_total 0 n with h | h
  · exact ⟨c, by rw [abs_of_nonneg h, hc]⟩
  · exact ⟨-c, by rw [map_neg, hc, abs_of_nonpos h, neg_smul]⟩

/-- The integral and rational motivic groups, the actual finite extensions,
and their rationalization in the same geometric realization. -/
structure Origin (H : Subgroup Gamma) (w : ℕ) (X : Type) where
  /-- Integral motivic cohomology. -/
  integral : GroupData
  /-- Convergent spectral sequence and coefficient data. -/
  sequence : Sequence w integral
  /-- Rational extension group. -/
  motivic : GroupData
  /-- Rational scalar action. -/
  [rational : Module ℚ motivic]
  /-- Map to rational coefficients. -/
  rat : integral →+ motivic
  /-- Generation under rationalization. -/
  span : Submodule.span ℚ (Set.range rat) = ⊤
  /-- Hodge realization in every embedding. -/
  hodge : motivic →+ (X → ℝ)
  /-- Class of the rational arithmetic realization. -/
  etale : motivic →+ ClassesQ H w
  /-- Finite-coefficient comparison in continuous cohomology. -/
  coefficients : ∀ a, FiniteLevel H w a integral
  /-- Finite extension systems obtained by reducing a single integral class. -/
  system : integral → Tower H w
  /-- Local constancy of the finite arithmetic actions. -/
  action : ∀ c a (g : H) x, ∀ᶠ k in 𝓝 g,
    ((system c).level a).act k x = ((system c).level a).act g x
  /-- The connecting class of the reduced triangle is its image in finite H¹. -/
  fiber : ∀ c a, 0 < a → ∃ x : ((system c).level a).Lift,
    (coefficients a).compare ((coefficients a).reduce c) =
      (principal H w a).mkQ (connecting _ (action c a) x)
  /-- Inverting two on the completed extension. -/
  rationalization : ∀ c, (system c).Rationalization
  /-- The rational triangle represents the image of the original extension. -/
  image : ∀ c, ∃ x : (rationalization c).ext.Lift,
    (coboundary H w).range.mkQ ((rationalization c).ext.entry x) = etale (rat c)

attribute [instance] Origin.rational

namespace Origin

variable (D : Origin H w X)

/-- The actual arithmetic comparison, assembled using compatible sections.
In particular the cochain representative is constructed from the finite
extensions and the rational equality is checked modulo coboundaries. -/
def realization : Realization H w X where
  integral := D.integral
  sequence := D.sequence
  motivic := D.motivic
  rat := D.rat
  rationalize := clear_class D.rat D.span
  hodge := D.hodge
  etale := D.etale
  z c := (D.system c).cochain
  rationalClass c := by
    obtain ⟨x,hx⟩ := D.image c
    exact ((D.rationalization c).rational_class x).trans hx
  coefficients a := (D.coefficients a).comparison
  finiteClass a ha c := by
    obtain ⟨x,hx⟩ := D.fiber c a ha
    change forget H w a ((D.coefficients a).compare ((D.coefficients a).reduce c)) = _
    rw [hx]
    exact (D.system c).class_eq a x

/-- All constructed representatives are continuous in the Krull topology. -/
theorem continuous (c : D.integral) : Continuous (D.realization.z c) :=
  (D.system c).continuous (D.action c)

/-- They also obey the integral cocycle equation before passage to any quotient. -/
theorem cocycle (c : D.integral) (g h : H) :
    D.realization.z c (g*h) = D.realization.z c g + (chi g.val).val ^ w * D.realization.z c h :=
  (D.system c).crossed g h

end Origin


end OddZeta.V3.Character.Motivic

#lint+ docBlameThm
