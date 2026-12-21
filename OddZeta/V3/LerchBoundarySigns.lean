module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchBoundaryReduction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two sign tests including the split dyadic orbit · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open Finset ZMod


namespace Boundary

variable {m p : ℕ} [NeZero m] {V P : Type} [AddCommGroup V] [Module ℂ V]
    {D : Places V P} {I : Type} [Fintype I]

/-- At levels divisible by four, negating the additive phase preserves primitive
frequencies. The half-period shift has square zero in the residue ring. -/
theorem primitive_opposite (hm : 4 ∣ m) (j : ZMod m) (hj : IsUnit j) :
    ∃ j' : ZMod m, IsUnit j' ∧ stdAddChar j' = -stdAddChar j := by
  obtain ⟨d, hd⟩ := hm
  have hm' := NeZero.pos m
  let u : ZMod m := ↑(2 * d : ℕ)
  have hu : u ≠ 0 := by
    intro hu
    have hv : 2 * d = 0 := by
      rw [← ZMod.val_natCast_of_lt (by omega : 2 * d < m)]
      exact (congrArg ZMod.val hu).trans ZMod.val_zero
    omega
  have hu2 : u ^ 2 = 0 := by
    unfold u
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact ⟨d, by rw [hd]; ring⟩
  have he : stdAddChar u ^ 2 = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    unfold u
    rw [← Nat.cast_mul, show 2 * (2 * d) = m by omega, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  have hs : stdAddChar u = -1 := (sq_eq_one_iff.mp he).resolve_left (fun h =>
    hu (ZMod.injective_stdAddChar (h.trans (AddChar.map_zero_eq_one _).symm)))
  refine ⟨j + u, isUnit_of_mul_isUnit_left (y := j - u) ?_, ?_⟩
  · rw [← sq_sub_sq, hu2, sub_zero]
    exact hj.pow _
  · rw [AddChar.map_add_eq_mul, hs, mul_neg_one]

/-- Local prime input. Ordinarily either sign can be realized at a primitive
prime. In the split dyadic case one sign at each primitive phase suffices. -/
def Supplied (D : Places V P) (p m : ℕ) [NeZero m] : Prop :=
  (∀ j : ZMod m, IsUnit j → ∀ s : ZMod 2, ∃ R : Place D p m, R.Hit j s) ∨
    (4 ∣ m ∧ ∀ j : ZMod m, IsUnit j → ∃ s : ZMod 2, ∃ R : Place D p m, R.Hit j s)

/-- The two signs are nonzero and different regardless of the initial choice of lift. -/
theorem phase_ne (j : ZMod m) : phaseRoot j (0 : ZMod 2) ≠ phaseRoot j (1 : ZMod 2) := by
  intro h
  exact zero_ne_one ((phaseRoot_unique j (phaseRoot_pow j (1 : ZMod 2))).unique h rfl)

/-- Neither sign of a phase can vanish. -/
theorem phase_nonzero (j : ZMod m) (s : ZMod 2) : phaseRoot j s ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [phaseRoot_norm]; exact one_ne_zero)

/-- A test at every available sign kills the entire list of coefficients at this
conductor, including both possible shifts and both parities of the character. -/
theorem Supplied.detect_all (hs : Supplied D p m) (x : I → DirichletCharacter ℂ m)
    (h : I → ℕ) (hh : ∀ i, h i = 1 ∨ h i = 2) (hp : ∀ i, (x i).IsPrimitive)
    (hx : Function.Injective (fun i => (h i, x i))) (c : I → ℂ)
    (ht : ∀ (j : ZMod m) (s : ZMod 2) (R : Place D p m), R.Hit j s →
      equation x h c j (phaseRoot j s) = 0) : ∀ i, c i = 0 := by
  apply detect x h hh hp hx c
  intro j hj
  rcases hs with both | ⟨hm, one⟩
  · obtain ⟨R, hr⟩ := both j hj 0
    obtain ⟨S, hs⟩ := both j hj 1
    exact ⟨_, _, phase_nonzero j 0, phase_nonzero j 1, phase_ne j,
      ht j 0 R hr, ht j 1 S hs⟩
  · obtain ⟨j', hj', hneg⟩ := primitive_opposite hm j hj
    obtain ⟨r, R, hr⟩ := one j hj
    obtain ⟨s, S, hs⟩ := one j' hj'
    have hne : phaseRoot j r ≠ phaseRoot j' s := by
      intro he
      have hz : stdAddChar j = -stdAddChar j := by
        calc
          _ = phaseRoot j r ^ 2 := (phaseRoot_pow _ _).symm
          _ = _ := by rw [he, phaseRoot_pow, hneg]
      have hj0 : stdAddChar j ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [phase_norm]; exact one_ne_zero)
      exact mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) hj0 (by
        rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp hz)
    have hm' : Even m := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) hm)
    refine ⟨_, _, phase_nonzero j r, phase_nonzero j' s, hne, ht j r R hr, ?_⟩
    have he := ht j' s S hs
    rw [opposite_equation x h c hm' hneg, neg_eq_zero] at he
    exact he

end Boundary

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
