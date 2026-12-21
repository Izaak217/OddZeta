module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchBenchmark
public import OddZeta.V3.LerchSymbols
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Primitive damped indices and the actual phase comparison · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

/-- A distinct index in the enlarged family. Conductor one is included and both
parities are allowed at every positive weight. -/
structure Index where
  /-- The damping denominator. -/
  p : ℕ
  /-- The order of the series. -/
  k : ℕ
  /-- The rational shift, represented in lowest terms. -/
  a : ℚ
  /-- The conductor of the primitive twist. -/
  f : ℕ
  /-- The twist, with its periodic value at zero. -/
  χ : DirichletCharacter ℂ f
  /-- Only prime damping denominators are used here. -/
  hp : p.Prime
  /-- The weight is positive. -/
  hk : 0 < k
  /-- The shift avoids the pole at zero. -/
  ha : 0 < a
  /-- Larger shifts are reduced by the shift identity. -/
  ha1 : a ≤ 1
  /-- Positive modulus. -/
  hf : 0 < f
  /-- Each primitive character occurs at its conductor. -/
  prim : χ.IsPrimitive

namespace Index

variable (i : Index)

/-- The phase group is finite at every indexed conductor. -/
instance : NeZero i.f := ⟨i.hf.ne'⟩

/-- The actual absolutely convergent complex value at the index. -/
def value : ℂ := dirichlet i.χ i.p i.k i.a

/-- The two shifts at which the complementary classes are abelian. -/
def Endpoint : Prop := i.a = 1 / 2 ∨ i.a = 1

/-- One specified order among the endpoints. -/
def Low (n : ℕ) : Prop := i.Endpoint ∧ i.k = n

/-- The ordinary exceptional cubic at argument one half. -/
def Cubic : Prop := i.p = 2 ∧ i.k = 3 ∧ i.a = 1 ∧ i.f = 1

/-- Every nonendpoint and every endpoint of order at least three other than the cubic. -/
def Regular : Prop := ¬i.Low 1 ∧ ¬i.Low 2 ∧ ¬i.Cubic

/-- The regular set is exactly the high-weight and nonendpoint part of the main statement. -/
theorem regular_iff : i.Regular ↔ ¬i.Endpoint ∨ (3 ≤ i.k ∧ ¬i.Cubic) := by
  have hc : i.Cubic → i.Endpoint := fun h => .inr h.2.2.1
  have hk := i.hk
  unfold Regular Low
  by_cases he : i.Endpoint
  · simp only [he, true_and, not_true_eq_false, false_or]
    have h : i.k ≠ 1 ∧ i.k ≠ 2 ↔ 3 ≤ i.k := by omega
    rw [← and_assoc, h]
  · exact iff_of_true ⟨fun h => he h.1, fun h => he h.1, fun h => he (hc h)⟩ (.inl he)

/-- Disjoint logical alternatives for the proof of the rank formula. -/
theorem cases : i.Regular ∨ i.Low 1 ∨ i.Low 2 ∨ i.Cubic := by
  by_cases h1 : i.Low 1
  · exact .inr (.inl h1)
  by_cases h2 : i.Low 2
  · exact .inr (.inr (.inl h2))
  by_cases hc : i.Cubic
  · exact .inr (.inr (.inr hc))
  exact .inl ⟨h1, h2, hc⟩

/-- Whole and half shifts at conductor one use the ordinary formula as well. -/
theorem value_at_one (hf : i.f = 1) :
    i.value = dirichlet (1 : DirichletCharacter ℂ 1) i.p i.k i.a := by
  rcases i with ⟨p, k, a, f, χ, hp, hk, ha, ha1, hf', hχ⟩
  change f = 1 at hf
  subst f
  exact congrArg (fun ξ : DirichletCharacter ℂ 1 => dirichlet ξ p k a)
    (Subsingleton.elim χ 1)

/-- The cubic exception is a proven constant relative to the benchmark. -/
theorem cubic_mem (hc : i.Cubic) : i.value ∈ comparisonField := by
  rw [i.value_at_one hc.2.2.2, hc.1, hc.2.1, hc.2.2.1, Rat.cast_one]
  exact exception_mem_comparison (by norm_num) (.inr (.inr ⟨rfl, rfl, .inr rfl⟩))

/-- The positive numerator of twice the shift at nonendpoints, and 1 or 2 at the endpoints. -/
def h : ℕ := (2 * i.a).num.toNat

/-- Twice the reduced denominator of twice the shift, as required by the rotation test. -/
def level : ℕ := 2 * (2 * i.a).den

/-- The denominator level never vanishes. -/
instance : NeZero i.level := ⟨Nat.mul_ne_zero (by decide) (2 * i.a).den_ne_zero⟩

/-- Positive indexing starts at one in the root filter. -/
theorem h_pos : 0 < i.h := by
  have hp := Rat.num_pos.mpr (show 0 < 2 * i.a by have := i.ha; positivity)
  unfold h
  omega

/-- The reduced level and the positive numerator give precisely the original shift. -/
theorem shift_eq : (i.a : ℝ) = (i.h : ℝ) / i.level := by
  have hp := Rat.num_pos.mpr (show 0 < 2 * i.a by have := i.ha; positivity)
  have he : ((2 * i.a).num : ℝ) / ((2 * i.a).den : ℝ) = 2 * (i.a : ℝ) := by
    rw [← Rat.cast_def, Rat.cast_mul, Rat.cast_ofNat]
  rw [h, level, ← Int.cast_natCast, Int.toNat_of_nonneg hp.le, Nat.cast_mul, Nat.cast_ofNat,
    mul_comm (2 : ℝ), ← div_div, he]
  ring

/-- The last shift is allowed and corresponds to the positive index equal to the level. -/
theorem h_le : i.h ≤ i.level := by
  have ha : (i.a : ℝ) ≤ 1 := by exact_mod_cast i.ha1
  rw [i.shift_eq, div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne i.level)),
    one_mul] at ha
  exact_mod_cast ha

/-- The two endpoints have level two, with the positive representatives 1 and 2. -/
theorem endpoint_data (he : i.Endpoint) :
    i.level = 2 ∧ ((i.a = 1 / 2 ∧ i.h = 1) ∨ (i.a = 1 ∧ i.h = 2)) := by
  rcases he with ha | ha <;> norm_num [h, level, ha]

/-- Synthesis (5) at the specified even level. Both signs and every phase occur once. -/
theorem value_eq_li_sum :
    i.value = (i.level : ℂ) ^ (i.k - 1) * (radial i.p i.level ^ i.h)⁻¹ *
      ∑ j : ZMod i.f, ∑ r : ZMod i.level,
        coefficients i.f i.χ j * (phaseRoot j r ^ i.h)⁻¹ *
          li (radial i.p i.level * phaseRoot j r) i.k := by
  rw [value, i.shift_eq]
  exact dirichlet_eq_li_sum i.level i.χ i.hp.one_lt i.h_pos i.h_le i.hk

/-- Analytic identification of the endpoint row in the same coordinates as its symbol. -/
theorem endpoint_eq (he : i.Endpoint) :
    i.value = endpointSymbol (fun x => li x i.k) i.p i.k i.h i.χ := by
  have hh := i.h_le
  have ha := i.shift_eq
  rw [(i.endpoint_data he).1] at hh ha
  rw [Nat.cast_ofNat] at ha
  rw [value, ha]
  exact (endpointSymbol_li i.χ i.hp.one_lt i.h_pos hh i.hk).symm

/-- The full affine correction at order one in the indexed family. -/
theorem low_one_eq (he : i.Low 1) :
    i.value = (Real.sqrt i.p : ℂ) ^ i.h *
      ((if i.h = 2 then i.χ (-1) * Real.log i.p else 0) - endpointLog i.p i.h i.χ) := by
  have hh := i.h_le
  have ha := i.shift_eq
  rw [(i.endpoint_data he.1).1] at hh ha
  rw [Nat.cast_ofNat] at ha
  rw [value, ha, he.2]
  exact dirichlet_endpoint_one i.χ i.hp.one_lt i.h_pos hh

end Index

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
