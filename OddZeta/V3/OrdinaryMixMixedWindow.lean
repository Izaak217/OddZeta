module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixWindowSelection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixMixedWindow · v3.0.0

The fourteen ordinary targets from the mixed multiplier of order seven.
Their algebraic independence follows from the actual conductor-one theorem.
Multiplying the six shift-one entries by 1/p produces the unscaled Li values.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace WindowValues.Seven

open Quotient.Window Quotient.EulerWindow Examples

variable {p : ℕ}

/-- The single positive rational pole. -/
def poles (p : ℕ) : Finset ℚ := {(p:ℚ)⁻¹}

/-- The six interior entries, ordered by decreasing weight 7 to 2. -/
abbrev InteriorSix (p : ℕ) := Interior (poles p) (fun _ => 1) (fun _ => 6)

/-- The exact fourteen real period values before conversion to ordinary slopes. -/
def readings (p : ℕ) := pointList 7 (poles p) (fun _ => 6)

/-- The reciprocal singleton meets every regularity requirement. -/
theorem regular (hp : p.Prime) :
    Regular 7 (poles p) (fun _ => 1) (fun _ => 6) id := by
  have h : (1:ℚ) < p := by exact_mod_cast hp.one_lt
  apply point_grid (by decide) (singleton_nonempty _)
  · intro t ht
    rw [mem_singleton.mp ht]
    exact inv_pos.mpr (one_pos.trans h)
  · intro t ht
    rw [mem_singleton.mp ht]
    exact inv_lt_one_of_one_lt₀ h
  · exact fun _ _ => by decide
  · exact fun _ _ => by decide

/-- Exactly the retained shift-one slots for an odd prime. -/
def slot (hp : p.Prime) (ho : 2 < p) (i : InteriorSix p) : Lerch.Kept :=
  ⟨⟨⟨p,7-i.2.2.val,1,1,1,hp,by have h : i.2.2.val < 6 := i.2.2.isLt; omega,by norm_num,le_rfl,by decide,
    DirichletCharacter.isPrimitive_one_level_one⟩,rfl⟩,
    Or.inr (Or.inr ⟨rfl,Or.inl ⟨ho,by change 2 ≤ 7-i.2.2.val; have h : i.2.2.val < 6 := i.2.2.isLt; omega⟩⟩)⟩

/-- The six weights are distinct. -/
theorem slot_injective (hp : p.Prime) (ho : 2 < p) :
    Function.Injective (slot hp ho) := by
  rintro ⟨x,t,j⟩ ⟨y,u,k⟩ he
  have hxy : x = y := Subtype.ext ((mem_singleton.mp x.property).trans
    (mem_singleton.mp y.property).symm)
  subst y
  have htu : t = u := Subsingleton.elim _ _
  subst u
  have hk : 7-j.val = 7-k.val := congrArg (fun i : Lerch.Kept => i.val.val.k) he
  have hj : j.val < 6 := j.isLt
  have hk' : k.val < 6 := k.isLt
  have h : j = k := Fin.ext (by omega)
  rw [h]

/-- The argument 1/p is the multiplier between Φ at one and Li. -/
theorem slot_value (hp : p.Prime) (ho : 2 < p) (i : InteriorSix p) :
    (p:ℂ)⁻¹ * Lerch.keptValue (slot hp ho i) = readings p (some (.inr i)) := by
  rcases i with ⟨x,t,j⟩
  change (p:ℂ)⁻¹ * Lerch.dirichlet (1 : DirichletCharacter ℂ 1) p (7-j.val)
    ((1:ℚ):ℝ) = Lerch.li (x.val:ℂ) (7-j.val)
  rw [Lerch.dirichlet_one,Rat.cast_one,mem_singleton.mp x.property,
    Rat.cast_inv,Rat.cast_natCast,Lerch.li_eq_mul_phi]

/-- The actual list, with log 2 and all six unscaled Li entries,
is algebraically independent under the ordinary comparison. -/
theorem independent (hp : p.Prime) (ho : 2 < p) (D : Lerch.OrdinaryConclusion) :
    AlgebraicIndependent ℚ (readings p) := by
  apply pointList_independent (g := fun i => (p:ℂ)⁻¹ * Lerch.keptValue i)
    (slot_injective hp ho) (slot_value hp ho)
  let a : Lerch.Kept ⊕ Examples.Old → AlgNumbers :=
    Sum.elim (fun _ => (p:AlgNumbers)⁻¹) (fun _ => 1)
  have ha : ∀ i, a i ≠ 0 := by
    rintro (i|i)
    · exact inv_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero)
    exact one_ne_zero
  convert affine_powers D.joint a (fun _ => 0) (fun _ => 1) ha (fun _ => one_ne_zero)
    using 1
  funext i
  rcases i with i|i <;> simp [a]

/-- The ordinary fourteen-entry selection and the fifteen-entry selection
including the order-seven grid at two. -/
theorem selected (C : CoordinateSubspace) (hp : p.Prime) (ho : 2 < p)
    (A : Character.Systems) (t : ∀ p J, (A.rows p J).FixedLine)
    (L : Lerch.Canonical.DirectOrdinary) :
    Selected 14 (labels (readings p)) ∧
      Selected 15 (extend two (labels (readings p))) := by
  have h := independent hp ho (Lerch.Canonical.ordinary_direct A t L)
  simpa [readings,Width,poles] using points C (regular hp) h

end WindowValues.Seven

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
