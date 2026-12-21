module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveOddRows
public import OddZeta.V3.LerchPrimitiveObstruction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Ruling out all paired rows and the small odd conductors · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {V P : Type} [AddCommGroup V] [Module ℂ V] {J : Finset Index} {D : Places V P}
    {m : ℕ}

namespace Failure

variable (R : Failure J D.v)

/-- The full level is nonzero, so the residue component is nonzero too. -/
theorem residue_pos : NeZero (2 * R.M) := by
  exact ⟨fun h => (NeZero.ne R.Q) (by rw [R.B.full',h,mul_zero])⟩

/-- Realize a putative failure as a logarithmic solution in the coprime
coordinates. -/
theorem solution (H : Ordinary.Archimedean D) (hc : R.e.Coprime (2 * R.M)) :
    ∃ C : Chart R.e (2 * R.M) R.Q, ∃ S : C.Solution R.q, S.w = R.B.w := by
  obtain ⟨χ,hi,he⟩ := R.B.eigen
  have h : χ 1 ^ R.e = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one]
  obtain ⟨s,hphase,_⟩ := phase_unique h
  exact ⟨⟨R.B.full', hc, χ, hi, s, hphase⟩, ⟨R.B.w, he, R.kernel H⟩, rfl⟩

/-- The small odd and paired rows cannot carry any failed rank test. -/
theorem exclude_odd (H : Ordinary.Archimedean D) (h : OddRows R.q.val R.e R.M m)
    (hm : m ∈ R.S) : False := by
  obtain ⟨hp,hc,hn,hs⟩ := odd_table h
  have : Fact m.Prime := ⟨hp⟩
  have : NeZero (2 * R.M) := R.residue_pos
  obtain ⟨C,S,hw⟩ := R.solution H hc
  exact R.B.excludes_prime C S hw hn hs (mem_filter.mp hm).1

end Failure

/-- The remaining conductor and period possibilities after all odd and
paired small-prime rows are removed. -/
abbrev Remaining (p M e : ℕ) : Prop :=
  (p = 2 ∧ ((M = 4 ∧ (e = 5 ∨ e = 15)) ∨ (M = 8 ∧ e = 17) ∨
    (M = 12 ∧ (e = 13 ∨ e = 65)) ∨ (M = 20 ∧ (e = 41 ∨ e = 123)))) ∨
  (p = 3 ∧ ((M = 4 ∧ (e = 5 ∨ e = 15)) ∨ (M = 8 ∧ e = 41))) ∨
  (p = 5 ∧ ((M = 4 ∧ e = 13) ∨ (M = 5 ∧ e = 11)))

/-- Exactly one maximal conductor remains. Its prime and period are
among the even rows or the single split order five. -/
theorem Failure.remaining (R : Failure J D.v) (H : Ordinary.Archimedean D)
    (A : Supply J D.v) : R.S = {R.M} ∧ Remaining R.q.val R.M R.e := by
  obtain ⟨n,ht⟩ := R.candidates H A
  rcases ht.shape with ⟨a,ha⟩ | ⟨b,hb,hp⟩
  · have hM : R.M = a := by rw [← R.lcm, ha, lcm_singleton, id_eq]; simp
    rw [← hM] at ha
    have hn : ¬OddRows R.q.val R.e R.M R.M := fun ho =>
      R.exclude_odd H ho (by rw [ha]; simp)
    have hs := ht.single ha
    refine ⟨ha, ?_⟩
    rcases hs with ⟨hp, h | h | h | h | h | h⟩ | ⟨hp, h | h | h⟩ | h
    · exact (hn (Or.inl ⟨hp, h.2, h.1, h.1⟩)).elim
    · exact Or.inl ⟨hp, Or.inl h⟩
    · exact (hn (Or.inr (Or.inl ⟨hp, h.2, h.1, h.1⟩))).elim
    · exact Or.inl ⟨hp, Or.inr (Or.inl h)⟩
    · exact Or.inl ⟨hp, Or.inr (Or.inr (Or.inl h))⟩
    · exact Or.inl ⟨hp, Or.inr (Or.inr (Or.inr h))⟩
    · exact (hn (Or.inr (Or.inr (Or.inl ⟨hp, h.2, h.1, h.1⟩)))).elim
    · exact Or.inr (Or.inl ⟨hp, Or.inl h⟩)
    · exact Or.inr (Or.inl ⟨hp, Or.inr h⟩)
    · exact Or.inr (Or.inr h)
  · obtain ⟨hp,hl,he⟩ := ht.double hb hp
    rw [R.lcm] at hl
    exfalso
    apply R.exclude_odd H (m := 3) _ (by rw [hb]; simp)
    unfold Double at he
    unfold OddRows
    omega

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
