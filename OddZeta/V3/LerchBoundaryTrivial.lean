module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchBoundaryIndex
public import OddZeta.V3.LerchBoundaryQuadratic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The actual conductor-one rows and the unique omission · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open Finset


namespace Boundary

variable {V P I : Type} [AddCommGroup V] [Module ℂ V] (D : Places V P)
    {q : Nat.Primes} {k : ℕ}

/-- The character of conductor one has its unique Fourier coefficient equal to one. -/
theorem coefficient_trivial (χ : DirichletCharacter ℂ 1) (j : ZMod 1) :
    coefficients 1 χ j = 1 := by
  have h (u : ZMod 1) : χ u = 1 := (congrArg χ (Subsingleton.elim u 1)).trans (map_one χ)
  have h0 (u : ZMod 1) : ZMod.stdAddChar u = 1 :=
    (congrArg ZMod.stdAddChar (Subsingleton.elim u 0)).trans (AddChar.map_zero_eq_one _)
  rw [coefficients_apply, ZMod.dft_apply, Fintype.sum_unique, h,
    h0, one_smul,
    Nat.cast_one, inv_one, mul_one]

omit [Module ℂ V] in
/-- The two square roots of the trivial phase give +1 and -1 in either order. -/
theorem trivial_signs (f : ℂ → V) (j : ZMod 1) :
    ∑ s : ZMod 2, f (phaseRoot j s) = f 1 + f (-1) := by
  have he : liftPhase 2 j ^ 2 = 1 := by
    rw [liftPhase_pow, Subsingleton.elim j 0, AddChar.map_zero_eq_one]
  rw [sum_signs, phaseRoot, phaseRoot, AddChar.map_zero_eq_one, phase_two, mul_one,
    mul_neg_one]
  rcases sq_eq_one_iff.mp he with h | h
  · rw [h]
  · rw [h, neg_neg, add_comm]

/-- At conductor one the half shift gives the difference and the whole shift
gives the sum. This fixes their signs in the chosen Fourier convention. -/
theorem trivial_class (q : Nat.Primes) (χ : DirichletCharacter ℂ 1) (h : ℕ)
    (hh : h = 1 ∨ h = 2) :
    endpointClass D.v q.val h χ = if h = 1 then difference D q else total D q := by
  rw [endpointClass, Fintype.sum_unique, coefficient_trivial]
  have ht := trivial_signs (fun z => (1 * (z ^ h)⁻¹ : ℂ) •
    D.v ((Real.sqrt q.val : ℂ) - z)) default
  refine ht.trans ?_
  rcases hh with rfl | rfl <;> norm_num [difference, total, sub_eq_add_neg]

/-- At p = 2 the discarded whole-shift column actually vanishes before projection. -/
theorem trivial_dyadic_zero (χ : DirichletCharacter ℂ 1) :
    endpointClass D.v 2 2 χ = 0 := by
  rw [trivial_class D ⟨2, Nat.prime_two⟩ χ 2 (.inr rfl), ite_eq_right (by decide),
    total_eq D ⟨2, Nat.prime_two⟩]
  change D.v ((1 : ℕ) : ℂ) = 0
  rw [Nat.cast_one, IsBracket.one D.bracket]

/-- The two positive representatives are distinct as coordinates in Fin 2. -/
def slot (h : ℕ) : Fin 2 := if h = 1 then 0 else 1

/-- Every included untwisted endpoint column is an actual member of the tested pair. -/
theorem trivial_base (i : Index) (hp : i.prime = q) (he : i.Endpoint)
    (hf : i.f = 1) (hn : i.h = 2 → i.p ≠ 2) :
    D.endpointBase i = pair D q (slot i.h) := by
  rw [i.atLevel_base D hp hf, trivial_class D _ _ _ (i.boundary_h he)]
  rcases i.boundary_h he with h | h
  · rw [ite_eq_left h, slot, ite_eq_left h]
    rfl
  · have hq : q.val ≠ 2 := by rw [← hp]; exact hn h
    rw [ite_eq_right (by omega), slot, ite_eq_right (by omega)]
    change _ = if q.val = 2 then D.v (q.val : ℂ) else D.removePrime q (total D q)
    rw [ite_eq_right hq]

/-- Untwisted endpoint independence after exactly the prescribed omission. -/
theorem trivial_independent (hc : Conjugates D q) (x : I → Index)
    (hx : Function.Injective x) (he : ∀ i, (x i).Endpoint) (hp : ∀ i, (x i).prime = q)
    (hk : ∀ i, (x i).k = k) (hf : ∀ i, (x i).f = 1)
    (hn : ∀ i, (x i).h = 2 → (x i).p ≠ 2) :
    LinearIndependent ℂ (fun i => D.endpointBase (x i)) := by
  have ht (i) := trivial_base D (x i) (hp i) (he i) (hf i) (hn i)
  simp only [ht]
  apply (pair_independent D q hc).comp (fun i => slot (x i).h)
  intro i j hij
  apply level_injective x hx he hp hk hf
  apply Prod.ext _ (Subsingleton.elim _ _)
  change (x i).h = (x j).h
  change slot (x i).h = slot (x j).h at hij
  rcases (x i).boundary_h (he i) with hi | hi <;>
    rcases (x j).boundary_h (he j) with hj | hj
  · exact hi.trans hj.symm
  · norm_num [slot, hi, hj] at hij
  · norm_num [slot, hi, hj] at hij
  · exact hi.trans hj.symm

end Boundary

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
