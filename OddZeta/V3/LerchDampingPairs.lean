module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDampingPairSteps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Symbol isolation for conjugate bases modulo radial and circle ladders · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Damping

open Finset
open scoped Classical

open Symbols

variable {P V J O : Type} [AddCommGroup V] [Module ℂ V]

namespace Pairs

variable (D : Pairs P V)

/-- The individual old steps killed at weight r + 3. The circle alternative
requires an additional slot and therefore r > 0. -/
def oldStep (r : ℕ) (z : V) : Prop := D.σ z = z ∨ (0 < r ∧ D.σ z = -z)

/-- One final letter selects the odd direction of the pair. All remaining
letters are even, so the circle is killed from weight four on. -/
def probe (r : ℕ) (p : P) (b : Bool) (f : Module.Dual ℂ V) : Test V ℂ (r + 1) where
  a := f
  b := D.sideTest p b
  ls := D.oddTest p :: List.replicate r (D.evenTest p)
  size := by rw [List.length_cons, List.length_replicate]

/-- Every individual old row is zero under the selected test. -/
theorem probe_old {r : ℕ} (p : P) (b : Bool) (f : Module.Dual ℂ V)
    (y z : V) (hz : D.oldStep r z) : symbol y z (D.probe r p b f) = 0 := by
  simp only [symbol, probe, List.map_cons, List.prod_cons, List.map_replicate,
    List.prod_replicate]
  rcases hz with h | ⟨hr, h⟩
  · rw [D.odd_fixed p h, zero_mul, mul_zero]
  · rw [D.even_anti p h, zero_pow hr.ne', mul_zero, mul_zero]

/-- The scalar of a selected symbol after all remaining slots are evaluated. -/
def scale (r : ℕ) (b : Bool) (s : ℂ) : ℂ := s * (s * sign b * s ^ r)

/-- A nonzero scalar on the step remains nonzero after testing. -/
theorem scale_ne_zero (r : ℕ) (b : Bool) {s : ℂ} (hs : s ≠ 0) : scale r b s ≠ 0 :=
  mul_ne_zero hs (mul_ne_zero (mul_ne_zero hs (sign_ne_zero b)) (pow_ne_zero _ hs))

/-- Exactly one pair and one side survive the alternating test. The first
functional vanishes on both members of that pair. -/
theorem probe_value (r : ℕ) (p : P) (b : Bool) (f : Module.Dual ℂ V)
    (hf : ∀ c, f (D.step p c) = 0) (q : P) (c : Bool) (s : ℂ) (y : V) :
    symbol y (s • D.step q c) (D.probe r p b f) =
      if q = p ∧ c = b then f y * scale r b s else 0 := by
  simp only [symbol, probe, List.map_cons, List.prod_cons, List.map_replicate,
    List.prod_replicate, map_smul, smul_eq_mul, odd_step]
  by_cases h : q = p
  · subst q
    simp only [hf, side_step, even_step, ite_true, true_and]
    by_cases hb : c = b
    · subst c
      rw [ite_eq_left rfl, ite_eq_left rfl, scale]
      ring
    · rw [ite_eq_right hb, ite_eq_right hb]
      ring
  · simp [h]

/-- Indices carried by a particular conjugate base. -/
abbrev Fiber (key : J → P) (side : J → Bool) (p : P) (b : Bool) :=
  {j : J // key j = p ∧ side j = b}

/-- Complementary classes are tested modulo the allowed subspace for each
individual base. This subspace contains both steps of the selected pair. -/
def Ranks (key : J → P) (side : J → Bool) (y : J → V)
    (U : P → Bool → Submodule ℂ V) : Prop :=
  (∀ p b c, D.step p c ∈ U p b) ∧
  ∀ p b, LinearIndependent ℂ
    (fun j : Fiber key side p b => (U p b).mkQ (y j.val))

/-- A quotient coordinate on the chosen base lifts to an ambient functional
that kills both step directions. -/
theorem first_slot (key : J → P) (side : J → Bool) (y : J → V)
    (U : P → Bool → Submodule ℂ V) (hr : D.Ranks key side y U) (i : J) :
    ∃ f : Module.Dual ℂ V, (∀ c, f (D.step (key i) c) = 0) ∧
      ∀ j, key j = key i ∧ side j = side i → f (y j) = if j = i then 1 else 0 := by
  let a : Fiber key side (key i) (side i) := ⟨i, rfl, rfl⟩
  obtain ⟨g, hg⟩ := firstMotion_surjective (hr.2 (key i) (side i)) (fun _ => 0) (Pi.single a 1)
  refine ⟨g.comp (U (key i) (side i)).mkQ, ?_, ?_⟩
  · intro c
    have h := hr.1 (key i) (side i) c
    rw [← Submodule.Quotient.mk_eq_zero] at h
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, h, map_zero]
  · intro j hj
    have he := congrFun hg (⟨j, hj⟩ : Fiber key side (key i) (side i))
    simpa only [LinearMap.comp_apply, firstMotion, zero_add, Pi.single_apply, a,
      Subtype.mk.injEq] using he

/-- At each selected row there is one test which sees that row alone. -/
theorem isolate (key : J → P) (side : J → Bool) (y : J → V)
    (U : P → Bool → Submodule ℂ V) (hr : D.Ranks key side y U)
    (s : J → ℂ) (r : ℕ) (i : J) :
    ∃ f : Module.Dual ℂ V, ∀ j, symbol (y j) (s j • D.step (key j) (side j))
      (D.probe r (key i) (side i) f) = if j = i then scale r (side i) (s i) else 0 := by
  obtain ⟨f, hf, hcoord⟩ := D.first_slot key side y U hr i
  refine ⟨f, fun j => ?_⟩
  rw [D.probe_value _ _ _ _ hf]
  by_cases hj : j = i
  · subst j
    simp only [and_self, ite_true, hcoord i ⟨rfl, rfl⟩, one_mul]
  · rw [ite_eq_right hj]
    split_ifs with h
    · rw [hcoord j h, ite_eq_right hj, zero_mul]
    · rfl

/-- Joint independence of the symbols modulo individual radial symbols at
weight r + 3, also modulo every individual circle symbol when r > 0. -/
theorem free [Fintype J] [Fintype O] (key : J → P) (side : J → Bool) (y : J → V)
    (U : P → Bool → Submodule ℂ V) (hr : D.Ranks key side y U)
    (s : J → ℂ) (hs : ∀ j, s j ≠ 0) (r : ℕ)
    (oldY oldZ : O → V) (ho : ∀ o, D.oldStep r (oldZ o)) :
    FreeMod (fun j t => symbol (y j) (s j • D.step (key j) (side j)) t)
      (fun o (t : Test V ℂ (r + 1)) => symbol (oldY o) (oldZ o) t) := by
  intro a b h i
  obtain ⟨f, hf⟩ := D.isolate key side y U hr s r i
  have he := h (D.probe r (key i) (side i) f)
  simp only [hf, D.probe_old _ _ _ _ _ (ho _), mul_zero, sum_const_zero, add_zero,
    mul_ite, sum_ite_eq', mem_univ, ite_true] at he
  exact (mul_eq_zero.mp he).resolve_right (scale_ne_zero _ _ (hs i))

end Pairs


end OddZeta.V3.Lerch.Damping
end

#lint+ docBlameThm
