module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreQuintic
public import OddZeta.V3.LegendreQuinticProjection
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreQuinticClasses · v3.0.4

The two nonconstant formal classes in Example 8.5 have different images
in the original logarithmic quotient. The marked class is old. The
quintic class gives exactly one new direction and its reading is real.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.LogBridge

open Forms.Quarter Lerch Lerch.Primitive Set

variable {a : ℝ}

private theorem one_third_mem : (1/3:ℝ) ∈ Ioo 0 1 := by norm_num

private theorem mul_bracket {x y : ℂ} (hx : x ∈ AlgNumbers) (hy : y ∈ AlgNumbers)
    (hx' : x ≠ 0) (hy' : y ≠ 0) : bracket (x*y) = bracket x + bracket y := by
  apply embed_injective
  rw [map_add, embed_bracket, embed_bracket, embed_bracket]
  exact bracketTensor_bracket hx hy hx' hy'

private theorem prime_prior (p : ℕ) (hp : p.Prime) : bracket (p:ℂ) ∈ prior :=
  Submodule.subset_span ⟨Sum.inl (⟨p,hp⟩ : Nat.Primes), rfl⟩

/-- The normalization 1/(2N) at the order-four pole has N = 2. -/
def quarterPole (s : ℝ) : V :=
  (4:AlgNumbers)⁻¹ • bracket ((g (1/3) s / g (1/3) 0 : ℝ):ℂ)

/-- The marked argument satisfies the precise multiplicative relation
d² · 3 = 2 in the algebraic logarithm space. -/
theorem marked_bracket :
    (2:AlgNumbers) • bracket (d (1/3) : ℂ) = bracket 2 - bracket 3 := by
  have hd := d_algebraic one_third_mem third_algebraic
  have hn := Complex.ofReal_ne_zero.mpr (d_pos one_third_mem).ne'
  have he : (d (1/3):ℂ) * (d (1/3):ℂ) * 3 = 2 := by
    rw [← sq, ← Complex.ofReal_pow, d_sq one_third_mem]
    norm_num
  rw [two_smul, eq_sub_iff_add_eq, ← mul_bracket hd hd hn hn,
    ← mul_bracket (y := 3) (mul_mem hd hd) (by simp) (mul_ne_zero hn hn) (by norm_num), he]

/-- L_tt belongs to the actual old space, already using just the two
prime directions. -/
theorem quarterPole_mark_mem : quarterPole (t (1/3)) ∈ prior := by
  rw [quarterPole, tangent_at_mark one_third_mem]
  apply prior.smul_mem
  apply (prior.smul_mem_iff (by norm_num : (2:AlgNumbers) ≠ 0)).mp
  rw [marked_bracket]
  apply prior.sub_mem
  · simpa using prime_prior 2 (by decide)
  · simpa using prime_prior 3 (by decide)

/-- L_st is outside the entire old span, with no comparison assumption. -/
theorem quarterPole_quintic_not_mem (ha : 1 < a) (hp : a^5 - a - 1 = 0) :
    quarterPole (1/(2*a)) ∉ prior := by
  rw [quarterPole, prior.smul_mem_iff (by norm_num : (4:AlgNumbers)⁻¹ ≠ 0)]
  exact bracket_not_prior_of_powers (quintic_argument_algebraic ha hp)
    (fun _ hn ↦ quintic_argument_zpow ha hp hn)

/-- The projected formal pole class is nonzero. -/
theorem quarterPole_quintic_ne (ha : 1 < a) (hp : a^5 - a - 1 = 0) :
    prior.mkQ (quarterPole (1/(2*a))) ≠ 0 :=
  fun h ↦ quarterPole_quintic_not_mem ha hp ((Submodule.Quotient.mk_eq_zero prior).mp h)

/-- The real branch has no rational turn correction. -/
theorem read_quintic_bracket (ha : 1 < a) (hp : a^5 - a - 1 = 0) :
    reading (bracket (quinticArgument a : ℂ)) = (Real.log (quinticArgument a) : ℂ) := by
  have hn := Complex.ofReal_ne_zero.mpr (quintic_argument_pos ha).ne'
  rw [read_bracket (quintic_argument_algebraic ha hp) hn]
  exact Abelian.adjusted_real (quintic_argument_pos ha).le

/-- The normalized class has exactly one fourth of the ordinary real log
as its actual complex reading. -/
theorem read_quarterPole_quintic (ha : 1 < a) (hp : a^5 - a - 1 = 0) :
    reading (quarterPole (1/(2*a))) = (Real.log (quinticArgument a) : ℂ) / 4 := by
  change reading ((4:AlgNumbers)⁻¹ • bracket (quinticArgument a : ℂ)) = _
  rw [map_smul, read_quintic_bracket ha hp, Algebra.smul_def, map_inv₀, map_ofNat]
  ring

/-- This is the logarithmic correction in the identity for the actual
third-kind integral. -/
theorem read_quarterPole_integral (ha : 1 < a) (hp : a^5 - a - 1 = 0) :
    reading (quarterPole (1/(2*a))) =
      ((d (1/3)*Forms.P (1/3) (1/(2*a)) (t (1/3)) -
        (1+d (1/3))/2 * Forms.F (1/3) (1/(2*a)) : ℝ) : ℂ) := by
  rw [read_quarterPole_quintic ha hp, show (4:ℂ) = ((4:ℝ):ℂ) by norm_num,
    ← Complex.ofReal_div]
  apply congrArg Complex.ofReal
  linear_combination -(1/4) * quintic_integral ha

/-- A table with these two pole classes and the zero basis column has
one-dimensional image modulo the original old space. Repeated entries
and arbitrary label types are allowed. -/
theorem quintic_pole_rank {I : Type*} (ha : 1 < a) (hp : a^5 - a - 1 = 0) (L : I → V)
    (hs : quarterPole (1/(2*a)) ∈ Set.range L)
    (he : ∀ i, L i = 0 ∨ L i = quarterPole (t (1/3)) ∨ L i = quarterPole (1/(2*a))) :
    Module.finrank AlgNumbers (Submodule.span AlgNumbers (Set.range (prior.mkQ ∘ L))) = 1 := by
  let w := prior.mkQ (quarterPole (1/(2*a)))
  have h : Submodule.span AlgNumbers (Set.range (prior.mkQ ∘ L)) =
      Submodule.span AlgNumbers {w} := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      rw [Function.comp_apply]
      rcases he i with hi | hi | hi
      · rw [hi, map_zero]
        exact zero_mem _
      · have hz : prior.mkQ (quarterPole (t (1/3))) = 0 :=
          (Submodule.Quotient.mk_eq_zero prior).mpr quarterPole_mark_mem
        rw [hi, hz]
        exact zero_mem _
      · rw [hi]
        exact Submodule.mem_span_singleton_self w
    · apply Submodule.span_mono
      obtain ⟨i, hi⟩ := hs
      exact Set.singleton_subset_iff.mpr ⟨i, congrArg prior.mkQ hi⟩
  rw [h]
  exact finrank_span_singleton (quarterPole_quintic_ne ha hp)

end OddZeta.V3.Legendre.LogBridge

#lint+ docBlameThm
