module

import Batteries.Tactic.Lint
public import OddZeta.FreeStartsProjection
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.FreeStartsAffine · v0.3.1

The simultaneous affine subspace estimate with independent delayed offsets.
-/

@[expose] public section

noncomputable section
namespace OddZeta.FreeStarts

open Filter Finset Curve Topology


variable {v : Ultrafilter ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Integer low coordinates, the common row index, and rational corrections. -/
def vector (g : κ → ℕ → ℤ) (m : ι → ℕ → ℚ) (n : ℕ) : κ ⊕ Option ι → ℚ :=
  Sum.elim (fun j => g j n) (fun j => j.elim n (fun i => m i n))

/-- The low coordinates and the index are retained. Each correction is
translated by its slope and a linear combination of the low coordinates. -/
def matrix [DecidableEq κ] [DecidableEq ι] (α : ι → ℝ) (B : ι → κ → ℝ) :
    Matrix (κ ⊕ Option ι) (κ ⊕ Option ι) ℂ :=
  Matrix.of fun i j => match i with
  | .inl a => Sum.elim (fun b => if a = b then 1 else 0) (fun _ => 0) j
  | .inr none => Sum.elim (fun _ => 0) (fun k => k.elim 1 (fun _ => 0)) j
  | .inr (some a) => Sum.elim (fun b => -(B a b : ℂ))
      (fun k => k.elim (-(α a:ℂ)) (fun b => if a = b then 1 else 0)) j

section
variable [DecidableEq κ] [DecidableEq ι] {α : ι → ℝ} {B : ι → κ → ℝ}

omit [Fintype ι] [Fintype κ] in
/-- The coefficients are in the field after the rational projection. -/
theorem matrix_mem (ha : ∀ i, (α i:ℂ) ∈ curvePeriodField)
    (hb : ∀ i j, (B i j:ℂ) ∈ curvePeriodField) :
    ∀ i j, matrix α B i j ∈ curvePeriodField := by
  rintro (i | (_ | i)) (j | (_ | j)) <;> simp [matrix,ha,hb] <;> split <;> simp

/-- Back substitution recovers each coefficient of a vanishing row relation. -/
theorem matrix_independent (α : ι → ℝ) (B : ι → κ → ℝ) :
    LinearIndependent ℂ (matrix α B).row := by
  apply Fintype.linearIndependent_iff.mpr
  intro a h
  have hz (j : ι) : a (.inr (some j)) = 0 := by
    have h' := congrFun h (.inr (some j))
    simpa [Fintype.sum_sum_type, Fintype.sum_option, matrix, Finset.sum_apply, smul_eq_mul] using h'
  rintro (i | (_ | i))
  · have h' := congrFun h (.inl i)
    simpa [Fintype.sum_sum_type, Fintype.sum_option, matrix, Finset.sum_apply, smul_eq_mul, hz] using h'
  · have h' := congrFun h (.inr none)
    simpa [Fintype.sum_sum_type, Fintype.sum_option, matrix, Finset.sum_apply, smul_eq_mul, hz] using h'
  · exact hz i

/-- The low factors cost only their product and the remaining factors are
precisely the affine deviations on the same row. -/
theorem matrix_product (g : κ → ℕ → ℤ) (m : ι → ℕ → ℚ) (n : ℕ) {b : ι → ℝ}
    (hb : ∀ i, b i = ∑ j, B i j * (g j n:ℝ)) :
    (∏ i, ‖(matrix α B).mulVec (fun j => vector g m n j) i‖) =
      (∏ j, |(g j n:ℝ)|) * ((n:ℝ) * ∏ i, |(m i n:ℝ) - (α i*n + b i)|) := by
  have he : (matrix α B).mulVec (fun j => vector g m n j) =
      (fun j => ((Sum.elim (fun k => (g k n:ℝ))
        (fun i : Option ι => i.elim n (fun k => (m k n:ℝ) - (α k*n + b k))) j:ℝ):ℂ)) := by
    funext j
    rcases j with j | (_ | i) <;>
      simp [matrix, vector, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_option,
        hb, Finset.sum_neg_distrib]
    ring
  rw [he]
  simp [Fintype.prod_sum_type, Fintype.prod_option, Complex.norm_real, Real.norm_eq_abs]

end

variable {m : ι → ℕ → ℚ} {g : κ → ℕ → ℤ} {α : ι → ℝ}

/-- The finite factors of the small integer coordinates may be discarded.
The index and all correction factors are retained. -/
theorem vector_local (S : Finset Nat.Primes) (g : κ → ℕ → ℤ)
    (m : ι → ℕ → ℚ) (n : ℕ) :
    (∏ j, localWeight S (vector g m n j)) =
      (∏ j, localWeight S (g j n)) * (localWeight S n * ∏ i, localWeight S (m i n)) := by
  simp only [Fintype.prod_sum_type, Fintype.prod_option, vector, Sum.elim_inl, Sum.elim_inr,
    Option.elim_none, Option.elim_some]

/-- No rational relation occurs repeatedly among the projected low coordinates,
the index and the corrections. Independence of the slopes kills the latter block. -/
theorem vector_free (hu : (v:Filter ℕ) ≤ atTop)
    (hfree : Free v (fun n j => (g j n:ℚ))) (hg : ∀ j, Slow v (fun n => (g j n:ℝ)))
    (hi : LinearIndependent ℚ (fun j : Option ι => j.elim 1 α))
    (hm : ∀ i, Tendsto (fun n : ℕ => (m i n:ℝ)/n) (v:Filter ℕ) (𝓝 (α i))) :
    Free v (vector g m) := by
  apply free_of_relations
  intro a h
  let d := fun j : Option ι => j.elim 1 α
  let f := fun n => ∑ j, (a (.inl j):ℝ) * (g j n:ℝ)
  have hs : Slow v f := Slow.sum hu (x := fun j n => (a (.inl j):ℝ) * (g j n:ℝ))
    (fun j => (Slow.const hu _).mul (hg j) hu) univ
  have hd (j : Option ι) : Tendsto
      (fun n : ℕ => (vector g m n (.inr j):ℝ) / n) (v:Filter ℕ) (𝓝 (d j)) := by
    cases j with
    | none =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [index_ge hu] with n hn
      have hpos : (n:ℝ) ≠ 0 := by linarith
      simp only [vector, d, Sum.elim_inr, Option.elim_none, Rat.cast_natCast, div_self hpos]
    | some i => exact hm i
  have ht := ((hs.over_index hu).limit hu).add
    (tendsto_finsetSum univ fun j _ => (hd j).const_mul (a (.inr j):ℝ))
  rw [zero_add] at ht
  have hz : ∑ j, (a (.inr j):ℝ) * d j = 0 := by
    apply tendsto_nhds_unique ht
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h] with n hn
    rw [Fintype.sum_sum_type] at hn
    simp only [← mul_div_assoc, ← Finset.sum_div, ← add_div]
    have he : f n + ∑ j, (a (.inr j):ℝ) * (vector g m n (.inr j):ℝ) = 0 := by
      simpa only [f,vector,Sum.elim_inl,Sum.elim_inr,Rat.cast_intCast] using hn
    rw [he, zero_div]
  have hhigh : ∀ j, a (.inr j) = 0 := by
    apply Fintype.linearIndependent_iff.mp hi (fun j => a (.inr j))
    simpa only [Rat.smul_def, d] using hz
  have hlow : (fun j => a (.inl j)) = 0 := by
    by_contra hn
    obtain ⟨n,h1,h2⟩ := (h.and (hfree _ hn)).exists
    apply h2
    simpa only [Fintype.sum_sum_type, vector, Sum.elim_inl, hhigh, Rat.cast_zero, zero_mul,
      sum_const_zero, add_zero] using h1
  funext i
  rcases i with i | i
  · exact congrFun hlow i
  · exact hhigh i

/-- Apply (C) after projection. The retained integer coordinates cost a
subpolynomial product. Their finite weights can only improve the estimate. -/
theorem affine_no_saving [Nonempty ι] (C : CoordinateSubspace)
    (hu : (v:Filter ℕ) ≤ atTop) {S : Finset Nat.Primes}
    (J : ι → Jet) (e : ι → ℕ → ℕ)
    (hi : LinearIndependent ℚ (fun j : Option ι => j.elim 1 (fun i => (J i).a)))
    (he : ∀ i, Slow v (fun n => (e i n:ℝ)))
    (hm : ∀ i, Admissible v S (m i))
    (hl : ∀ i, Tendsto (fun n : ℕ => (m i n:ℝ)/n) (v:Filter ℕ) (𝓝 (J i).a)) :
    ¬ Saving v (fun n => (n:ℝ) * localWeight S n *
      ∏ i, (|(J i).dev n (e i n) (m i n)| * localWeight S (m i n))) := by
  classical
  intro hs
  obtain ⟨κ',fk,g',B,hfree,hg,hB,hb⟩ := project_offsets J e hu he
  have hd : 2 ≤ Fintype.card (κ' ⊕ Option ι) := by
    rw [Fintype.card_sum, Fintype.card_option]
    have hp : 0 < Fintype.card ι := Fintype.card_pos
    omega
  have hc : ∀ i, Admissible v S (fun n => vector g' m n i) := by
    rintro (i | (_ | i))
    · exact (hg i).integer hu S
    · exact Admissible.index hu
    · exact hm i
  have hv := vector_free hu hfree hg hi hl
  apply hv.noSaving hu C hd hc (matrix (fun i => (J i).a) B)
    (matrix_independent _ _) (matrix_mem (fun i => (J i).ha) hB)
  have hw (j : κ') : Slow v (fun n => localWeight S (g' j n)) := by
    apply (Slow.const hu 1).mono
    filter_upwards with n
    rw [abs_of_nonneg (weight_nonneg _ _), abs_one]
    exact weight_int_le S _
  have hg' := Slow.prod (x := fun j n => |(g' j n:ℝ)|) hu (fun j => (hg j).abs) univ
  have hw' := Slow.prod (x := fun j n => localWeight S (g' j n)) hu hw univ
  apply (hs.mul (hg'.mul hw' hu) hu).mono
  filter_upwards [hb] with n hn
  rw [matrix_product g' m n hn, vector_local, prod_mul_distrib]
  apply le_of_eq
  congr 1
  unfold Jet.dev
  ring

/-- For any nonempty family, the single-coordinate bounds absorb the discrepancy
between the affine forms and the true rescaled phases in their common product. -/
theorem simultaneous_no_saving [Nonempty ι] (C : CoordinateSubspace)
    (hu : (v:Filter ℕ) ≤ atTop) {S : Finset Nat.Primes}
    (J : ι → Jet) (e : ι → ℕ → ℕ) (z : ι → ℕ → ℝ)
    (hi : LinearIndependent ℚ (fun j : Option ι => j.elim 1 (fun i => (J i).a)))
    (he : ∀ i, Slow v (fun n => (e i n:ℝ)))
    (hm : ∀ i, Admissible v S (m i))
    (hw : ∀ i, ∀ᶠ n in (v:Filter ℕ), jointWeight S n (m i n) ≤ 1)
    (hl : ∀ i, Tendsto (fun n : ℕ => (m i n:ℝ)/n) (v:Filter ℕ) (𝓝 (J i).a))
    (hr : ∀ i, Saving v (fun n => (J i).remainder n (e i n) (z i n))) :
    ¬ Saving v (fun n => (n:ℝ) * localWeight S n *
      ∏ i, (|(m i n:ℝ) - z i n| * localWeight S (m i n))) := by
  intro hs
  choose p hp hg using (fun i => (J i).charge C hu (hm i) (hw i) (hl i) (he i) (hr i))
  have hp' := Slow.prod (x := fun i n => |p i n|) hu (fun i => (hp i).abs) univ
  apply affine_no_saving C hu J e hi he hm hl
  apply (hs.mul hp' hu).mono
  filter_upwards [eventually_all.mpr hg] with n hn
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (weight_nonneg _ _))
      (prod_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (weight_nonneg _ _))))]
  apply le_trans _ (le_abs_self _)
  rw [mul_assoc ((n:ℝ) * localWeight S n), ← prod_mul_distrib]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) (weight_nonneg _ _))
  apply prod_le_prod₀ (fun _ _ => mul_nonneg (abs_nonneg _) (weight_nonneg _ _))
  intro i _
  rw [mul_comm _ |p i n|, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hn i) (weight_nonneg _ _)

end OddZeta.FreeStarts
end

#lint+ docBlameThm
