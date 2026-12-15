module

import Batteries.Tactic.Lint
public import OddZeta.PrimitiveDivision
public import OddZeta.IntegralRows
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.PrimitiveLinear · v0.3.1

The homogeneous subspace estimate of §8.2 requires linear independence
with 1. In this argument the individual slopes need not be transcendental.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Asym.Primitive

open Filter Finset Curve Approx
open scoped Topology

variable {ι : Type} [Fintype ι] {α β γ : ι → ℝ} {y : ι → ℕ → ℝ}

/-- The slopes of a homogeneous system are irrational. -/
theorem irrational (hi : LinearIndependent ℚ (fun j : Option ι => j.elim 1 α)) (i : ι) :
    Irrational (α i) := by
  classical
  rintro ⟨q, hq⟩
  let f : Option ι → ℚ := fun j => j.elim (-q) (fun k => if k = i then 1 else 0)
  have E : (∑ j, f j • j.elim (1 : ℝ) α) = 0 := by
    rw [Fintype.sum_option]
    simp [f, Rat.smul_def, hq]
  have h := Fintype.linearIndependent_iff.mp hi f E (some i)
  simp [f] at h

/-- A linear sequence has identically zero remainder. -/
theorem linear_exp (a : ℝ) : Approx.Expansion (fun n : ℕ => a * n) a 0 0 := by
  refine ⟨1, one_pos, ?_⟩
  filter_upwards with n
  simp only [add_zero, sub_self, mul_zero, abs_zero]
  positivity

/-- Independence of the limiting slopes rules out every nonconstant rational
relation on all sufficiently large rows. -/
theorem escape (h : ∀ i, Approx.Expansion (y i) (α i) (β i) (γ i))
    (hi : LinearIndependent ℚ (fun j : Option ι => j.elim 1 α)) :
    Escapes (fun n => affine n (fun i => round (y i n))) := by
  intro a ha
  let x := fun n => affine n (fun i => round (y i n))
  have hd (j : Option ι) :
      Tendsto (fun n : ℕ => (x n (some j) : ℝ)/n) atTop (𝓝 (direction α j)) := by
    cases j with
    | none =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      simp [x, affine, direction, hn.ne']
    | some i => exact (h i).slope
  by_cases h0 : (∑ j, (a (some j):ℝ) * direction α j) = 0
  · have hz : ∀ j, a (some j) = 0 := by
      apply Fintype.linearIndependent_iff.mp hi (fun j => a (some j))
      simpa only [direction, Rat.smul_def] using h0
    have hn : a none ≠ 0 := by
      intro he
      apply ha
      ext j
      cases j
      · exact he
      · exact hz _
    exact .of_forall (fun n => by simp [Fintype.sum_option, hz, affine, hn])
  have ht : Tendsto (fun n : ℕ => (a none : ℝ)/n +
      ∑ j, (a (some j):ℝ) * ((x n (some j):ℝ)/n)) atTop
      (𝓝 (∑ j, (a (some j):ℝ) * direction α j)) := by
    have h1 : Tendsto (fun n : ℕ => (a none : ℝ)/n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [zero_add] using h1.add
      (tendsto_finsetSum univ (fun j _ => (hd j).const_mul (a (some j):ℝ)))
  filter_upwards [ht.eventually_ne h0] with n hn
  intro he
  apply hn
  change (∑ j, (a j:ℝ) * (x n j:ℝ)) = 0 at he
  rw [Fintype.sum_option, show x n none = 1 from rfl, Int.cast_one, mul_one] at he
  simp only [← mul_div_assoc, ← Finset.sum_div, ← add_div, he, zero_div]

/-- All affine coordinates have at most quadratic height, uniformly over the
finite family of slopes. -/
theorem height (h : ∀ i, Approx.Expansion (y i) (α i) (β i) (γ i)) :
    ∀ᶠ n : ℕ in atTop, affine n (fun i => round (y i n)) ≠ 0 ∧
      ‖affine n (fun i => round (y i n))‖ ≤ (n:ℝ)^2 := by
  have hh : ∀ᶠ n : ℕ in atTop, ∀ i, |(round (y i n) : ℝ)| ≤ (n:ℝ)^2 :=
    eventually_all.mpr (fun i => (h i).height)
  filter_upwards [hh, eventually_ge_atTop (1:ℕ)] with n hn hn1
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn1
  constructor
  · intro e
    have he := congrFun e none
    simp [affine] at he
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  rintro (_ | (_ | i))
  · simpa [affine] using (one_le_pow₀ h1 : 1 ≤ (n:ℝ)^2)
  · simpa [affine, Int.norm_eq_abs] using le_self_pow₀ h1 (by decide : (2:ℕ) ≠ 0)
  · exact (Int.norm_eq_abs _).trans_le (hn i)


/-- The homogeneous lower bound, with the full finite-place weights of
the primitive-vector problem. -/
theorem homogeneous (C : CoordinateSubspace) (S : Finset Nat.Primes)
    (hF : ∀ i, (α i : ℂ) ∈ curvePeriodField)
    (hi : LinearIndependent ℚ (fun j : Option ι => j.elim 1 α)) :
    LocalProductLower S (linRows α) := by
  classical
  intro ε hε
  have hd : 2 ≤ Fintype.card (Option (Option ι)) := by
    simp only [Fintype.card_option]
    omega
  have h0 := (escape (fun i => linear_exp (α i)) hi).product C hd S
    (affineMatrix α 0) (affine_independent _ _) (affine_mem hF (fun _ => by simp))
    2 (by decide) (height (fun i => linear_exp (α i))) ε hε
  have hm : ∀ᶠ n : ℕ in atTop, ∀ i, round (linRows α n i) ≠ 0 := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [(linear_exp (α i)).slope.eventually_ne (irrational hi i).ne_zero]
      with n hn
    intro hz
    exact hn (by simp [← show linRows α n i = α i * n from rfl, hz])
  filter_upwards [h0, hm, eventually_gt_atTop (0:ℕ)] with n hn hne hpos
  have hp : 0 < (sPart S n : ℝ) * ∏ i, (sPart S (round (linRows α n i)).natAbs : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (sPart_pos S n))
      (prod_pos fun _ _ => Nat.cast_pos.mpr (sPart_pos S _))
  rw [affine_product, affine_local_exact S hpos.ne' (fun i => round (α i * n)) hne, ← div_eq_mul_inv] at hn
  refine ⟨hne, ?_⟩
  rw [mul_assoc]
  have h' := (lt_div_iff₀ hp).mp hn
  simp only [Pi.zero_apply, add_zero] at h'
  refine h'.trans_eq ?_
  congr 1
  exact Finset.prod_congr rfl (fun _ _ => abs_sub_comm _ _)

/-- The local discrepancy input for every collection of independent
linear slopes, including algebraic members of the period field. -/
theorem boxes (C : CoordinateSubspace) (S : Finset Nat.Primes)
    (hF : ∀ i, (α i : ℂ) ∈ curvePeriodField)
    (hi : LinearIndependent ℚ (fun j : Option ι => j.elim 1 α)) :
    ExactDiscrepancy S (linRows α) := by
  classical
  apply exact_discrepancy C S (b := 0) hF hi
  intro i
  simp [linRows, Err]
  exact Asymptotics.isBigO_zero _ _

end OddZeta.Asym.Primitive
end

#lint+ docBlameThm
