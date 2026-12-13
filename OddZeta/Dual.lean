module

import Batteries.Tactic.Lint
public import OddZeta.Subspace
public import OddZeta.Equidistribution
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Logic.Equiv.Option
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.GCongr
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum

/-! # OddZeta.Dual · v0.2.0 -/

@[expose] public section

/-! ## Exact elimination of one coordinate in a rational subspace (§7) -/

namespace OddZeta.Asym

open Finset Curve

variable {d : Type} [Fintype d] [DecidableEq d]

/-- Splitting a finite sum at one chosen coordinate. -/
theorem split_sum {R : Type} [AddCommMonoid R] (f : d → R) (i : d) :
    (∑ j, f j) = f i + ∑ j : {j // j ≠ i}, f j := by
  rw [← Equiv.sum_comp (Equiv.optionSubtypeNe i) f, Fintype.sum_option]
  rfl

/-- A proper rational subspace allows solving for one coordinate. -/
theorem eliminate (U : Submodule ℚ (d → ℚ)) (hU : U ≠ ⊤) :
    ∃ (i : d) (a : {j // j ≠ i} → ℚ), ∀ y ∈ U,
      y i = ∑ j : {j // j ≠ i}, y j * a j := by
  obtain ⟨f,hf,hK⟩ := U.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hU)
  let l := fun i => f (Pi.single i 1)
  have hsum (y : d → ℚ) : f y = ∑ j, y j * l j := by
    have hid : (∑ i, y i • (Pi.single i 1 : d → ℚ)) = y := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      f y = f (∑ i, y i • (Pi.single i 1 : d → ℚ)) := congrArg f hid.symm
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, l]
  obtain ⟨i,hi⟩ : ∃ i, l i ≠ 0 := by
    by_contra! hz
    apply hf
    ext y
    simp [hsum, hz]
  refine ⟨i, fun j => -l j / l i, ?_⟩
  intro y hy
  have h : f y = 0 := hK hy
  rw [hsum, split_sum _ i] at h
  apply mul_right_cancel₀ hi
  rw [sum_mul, eq_neg_of_add_eq_zero_left h, ← sum_neg_distrib]
  exact sum_congr rfl (fun j _ => by field_simp)

/-- Coefficients after substituting the solved coordinate. -/
noncomputable def reduced (β : d → ℝ) (i : d) (a : {j // j ≠ i} → ℚ) :
    {j // j ≠ i} → ℝ := fun j => β j + a j * β i

omit [Fintype d] [DecidableEq d] in
/-- Rational substitution keeps every coefficient in the period field. -/
theorem reduced_mem {β : d → ℝ} (h : ∀ j, (β j : ℂ) ∈ curvePeriodField)
    (i : d) (a : {j // j ≠ i} → ℚ) (j : {j // j ≠ i}) :
    (reduced β i a j : ℂ) ∈ curvePeriodField := by
  unfold reduced
  push_cast
  exact curvePeriodField.add_mem (h _) (curvePeriodField.mul_mem
    (SubfieldClass.ratCast_mem curvePeriodField _) (h _))

/-- Independence survives the substitution, since the remaining coordinates
are unchanged in the graph map. -/
theorem reduced_independent {β : d → ℝ} (h : LinearIndependent ℚ β)
    (i : d) (a : {j // j ≠ i} → ℚ) : LinearIndependent ℚ (reduced β i a) := by
  let e := Equiv.optionSubtypeNe i
  have hi := h.comp e e.injective
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  let b : Option {j // j ≠ i} → ℚ := fun o => o.elim (∑ j, c j * a j) c
  suffices ∑ o, b o • (β ∘ e) o = 0 from
    Fintype.linearIndependent_iff.mp hi b this (some j)
  rw [Fintype.sum_option]
  simp only [b, e, Function.comp_apply, Equiv.optionSubtypeNe_none, Equiv.optionSubtypeNe_some,
    Option.elim_none, Option.elim_some, Rat.smul_def, Rat.cast_sum, Rat.cast_mul, sum_mul]
  simp only [reduced, Rat.smul_def, mul_add, sum_add_distrib, ← mul_assoc] at hc
  rwa [add_comm]

/-- Exact preservation of the real linear form on the subspace. -/
theorem reduced_freq (β : d → ℝ) (i : d) (a : {j // j ≠ i} → ℚ) (x : d → ℤ)
    (hx : (x i : ℚ) = ∑ j : {j // j ≠ i}, (x j : ℚ) * a j) :
    freq x β = freq (fun j : {j // j ≠ i} => x j) (reduced β i a) := by
  have he := congrArg (fun y : ℚ => (y:ℝ)) hx
  push_cast at he
  rw [freq, split_sum _ i, he, sum_mul, freq]
  simp only [reduced, mul_add, sum_add_distrib, ← mul_assoc, add_comm]

/-- The restricted integer vector remains nonzero. -/
theorem reduced_nonzero (i : d) (a : {j // j ≠ i} → ℚ) {x : d → ℤ} (hn : x ≠ 0)
    (hx : (x i : ℚ) = ∑ j : {j // j ≠ i}, (x j : ℚ) * a j) :
    (fun j : {j // j ≠ i} => x j) ≠ 0 := by
  intro hz
  have hz' : ∀ j : {j // j ≠ i}, x j = 0 := fun j => congrFun hz j
  apply hn
  ext j
  by_cases hj : j = i
  · subst j
    simpa [hz'] using hx
  · exact hz' ⟨j,hj⟩

end OddZeta.Asym

/-! ## Products for a single exceptional archimedean row (§7) -/

namespace OddZeta.Asym

open Finset Curve

/-- The local norms in (C) have a prime index. -/
local instance primeFactDual (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩

/-- Weight of a single integer after allowing for the finite places.
The value one at zero permits restriction to any set of coordinates. -/
noncomputable def freeWeight (S : Finset Nat.Primes) (z : ℤ) : ℝ :=
  max 1 (‖z‖ / (sPart S z.natAbs : ℝ))

/-- Every scalar weight is at least one. -/
theorem freeWeight_one (S : Finset Nat.Primes) (z : ℤ) : 1 ≤ freeWeight S z := le_max_left _ _

/-- The combined factor of a coordinate form is controlled even at zero. -/
theorem freeWeight_bound (S : Finset Nat.Primes) (z : ℤ) :
    ‖(z : ℂ)‖ * (∏ p : S, ‖(z : ℚ_[p.val.val])‖) ≤ freeWeight S z := by
  refine le_trans ?_ (le_max_right _ _)
  by_cases hz : z = 0
  · simp [hz]
  rw [local_product S hz, Complex.norm_intCast, Int.norm_eq_abs, div_eq_mul_inv]

variable {d : Type} [Fintype d] [DecidableEq d]

/-- The product of scalar weights with one coordinate omitted. -/
noncomputable def skipProd (S : Finset Nat.Primes) (x : d → ℤ) (k : d) : ℝ :=
  ∏ i, if i = k then 1 else freeWeight S (x i)

/-- Omitting the exceptional row leaves a positive product. -/
theorem skipProd_one (S : Finset Nat.Primes) (x : d → ℤ) (k : d) : 1 ≤ skipProd S x k := by
  apply one_le_prod₀
  intro i _
  split
  · exact le_rfl
  · exact freeWeight_one _ _

/-- All rows except the distinguished one are coordinate projections. -/
noncomputable def dualMatrix (β : d → ℝ) (k : d) : Matrix d d ℂ :=
  Matrix.of (fun i j => if i = k then (β j:ℂ) else if i = j then 1 else 0)

omit [Fintype d] in
/-- The entries are in the required field. -/
theorem dualMatrix_mem {β : d → ℝ} (hF : ∀ i, (β i:ℂ) ∈ curvePeriodField) (k i j : d) :
    dualMatrix β k i j ∈ curvePeriodField := by
  simp only [dualMatrix, Matrix.of_apply]
  split
  · exact hF _
  · split
    · exact curvePeriodField.one_mem
    · exact curvePeriodField.zero_mem

/-- The pivot entry in the distinguished row is nonzero by independence. -/
theorem dualMatrix_independent {β : d → ℝ} (hβ : LinearIndependent ℚ β) (k : d) :
    LinearIndependent ℂ (dualMatrix β k).row := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have he (j : d) : c k * β j + (if j = k then 0 else c j) = 0 := by
    have h := congrFun hc j
    have hi (i : d) : c i * dualMatrix β k i j =
        (if i = k then c i * (β j : ℂ) else 0) +
        (if i = j then if i = k then 0 else c i else 0) := by
      by_cases hik : i = k <;> simp [dualMatrix,hik, mul_ite]
    rw [Finset.sum_apply] at h
    simpa only [Pi.smul_apply, smul_eq_mul, Matrix.row_apply, hi, sum_add_distrib,
      sum_ite_eq', mem_univ, ite_true, Pi.zero_apply] using h
  have hk : c k = 0 :=
    (mul_eq_zero.mp (show c k * (β k : ℂ) = 0 by simpa using he k)).resolve_right
      (Complex.ofReal_ne_zero.mpr (hβ.ne_zero k))
  intro j
  by_cases hj : j = k
  · exact hj.symm ▸ hk
  · simpa [hk,hj] using he j

/-- Real exceptional form and untouched coordinate forms. -/
theorem dualMatrix_apply (β : d → ℝ) (k : d) (x : d → ℤ) (i : d) :
    (dualMatrix β k).mulVec (fun j => x j) i =
      if i = k then (freq x β:ℂ) else (x i:ℂ) := by
  by_cases h : i = k
  · simp only [Matrix.mulVec, dotProduct, dualMatrix, Matrix.of_apply, h, ite_true, freq]
    push_cast
    exact sum_congr rfl (fun j _ => mul_comm _ _)
  · simp [Matrix.mulVec, dotProduct, dualMatrix, h, ite_mul]

/-- The product in the precise specialization of (C) never exceeds our weight. -/
theorem dualMatrix_bound (S : Finset Nat.Primes) (β : d → ℝ) (k : d) (x : d → ℤ) :
    (∏ i, ‖(dualMatrix β k).mulVec (fun j => x j) i‖) *
        (∏ p : S, ∏ i, ‖(x i : ℚ_[p.val.val])‖) ≤ |freq x β| * skipProd S x k := by
  rw [prod_comm (s := (univ : Finset S)), ← prod_mul_distrib]
  have hf : (∏ i : d, if i = k then |freq x β| else 1) = |freq x β| := by simp
  rw [← hf, skipProd, ← prod_mul_distrib]
  apply prod_le_prod₀ (fun i _ => mul_nonneg (norm_nonneg _) (prod_nonneg fun _ _ => norm_nonneg _))
  intro i _
  rw [dualMatrix_apply]
  by_cases h : i = k
  · simp only [h, ite_true, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => Padic.norm_int_le_one _))
      (abs_nonneg _)
  · simpa only [ite_eq_right h, one_mul] using freeWeight_bound S (x i)

end OddZeta.Asym

/-! ## Finite descent for the dual bound (§7) -/

namespace OddZeta.Asym

open Curve Finset

variable {d : Type} [Fintype d]

/-- A nonzero integer has norm at least one. -/
theorem int_one_norm {x : ℤ} (hx : x ≠ 0) : 1 ≤ ‖x‖ := by
  rw [Int.norm_eq_abs]
  exact_mod_cast Int.one_le_abs hx

/-- Nonzero lattice vectors have sup norm at least one. -/
theorem vector_one_norm {x : d → ℤ} (hx : x ≠ 0) : 1 ≤ ‖x‖ := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! hz
    exact hx (funext hz)
  exact (int_one_norm hi).trans (norm_le_pi_norm x i)

/-- Minimize positive constants over the finite list supplied by (C). -/
theorem finite_constants {A X : Type} (U : Finset A) (good : A → X → Prop)
    (v w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (h : ∀ W ∈ U, ∃ c : ℝ, 0 < c ∧ ∀ x, good W x → c * w x ≤ v x) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ x, (∃ W ∈ U, good W x) → c * w x ≤ v x := by
  classical
  induction U using Finset.induction_on with
  | empty => exact ⟨1,one_pos,le_rfl,by simp⟩
  | @insert W U _ ih =>
    obtain ⟨a,ha,ha'⟩ := h W (mem_insert_self _ _)
    obtain ⟨b,hb,hb1,hb'⟩ := ih (fun V hV => h V (mem_insert_of_mem hV))
    refine ⟨min a b,lt_min ha hb,(min_le_right _ _).trans hb1,?_⟩
    rintro x ⟨V,hV,hx⟩
    rcases mem_insert.mp hV with rfl | he
    · exact (mul_le_mul_of_nonneg_right (min_le_left a b) (hw x)).trans (ha' x hx)
    · exact (mul_le_mul_of_nonneg_right (min_le_right a b) (hw x)).trans
        (hb' x ⟨V,he,hx⟩)

variable [DecidableEq d]

/-- When deleting a coordinate we keep the omitted index if it survives,
and otherwise omit any one of the remaining indices. -/
theorem skip_restriction (hd : 2 ≤ Fintype.card d) (S : Finset Nat.Primes) (i k : d) :
    ∃ k' : {j // j ≠ i}, ∀ x : d → ℤ,
      skipProd S (fun j : {j // j ≠ i} => x j) k' ≤ skipProd S x k := by
  obtain ⟨k',hk⟩ : ∃ k' : {j // j ≠ i}, ∀ j : {j // j ≠ i}, j.val = k → j = k' := by
    by_cases h : k = i
    · have : Nontrivial d := Fintype.one_lt_card_iff_nontrivial.mp hd
      obtain ⟨t,ht⟩ := exists_ne i
      exact ⟨⟨t,ht⟩,fun j hj => (j.2 (hj.trans h)).elim⟩
    · exact ⟨⟨k,h⟩,fun _ hj => Subtype.ext hj⟩
  refine ⟨k',fun x => ?_⟩
  let v : d → ℝ := fun j => if j = k then 1 else freeWeight S (x j)
  have hv (j : d) : 1 ≤ v j := by
    simp only [v]
    split
    · exact le_rfl
    · exact freeWeight_one _ _
  change _ ≤ ∏ j, v j
  rw [← Equiv.prod_comp (Equiv.optionSubtypeNe i) v, Fintype.prod_option]
  refine le_trans ?_ (le_mul_of_one_le_left
    (prod_nonneg (fun j _ => zero_le_one.trans (hv _))) (hv i))
  apply prod_le_prod₀
  · intro j _
    split
    · exact zero_le_one
    · exact zero_le_one.trans (freeWeight_one _ _)
  · intro j _
    change _ ≤ v j.val
    by_cases hj : j = k'
    · simpa only [hj,ite_true] using hv k'
    · simp only [v,ite_eq_right hj, ite_eq_right (mt (hk j) hj), le_refl]

/-- A one-dimensional form on the integer lattice has a positive lower bound. -/
theorem dual_line (S : Finset Nat.Primes) (η : ℝ) (hη : 0 < η) (hd : Fintype.card d ≤ 1)
    {β : d → ℝ} (hβ : LinearIndependent ℚ β) (k : d) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : d → ℤ, x ≠ 0 →
      c * ‖x‖^(-η) ≤ |freq x β| * skipProd S x k := by
  have : Subsingleton d := Fintype.card_le_one_iff_subsingleton.mp hd
  refine ⟨|β k|,abs_pos.mpr (hβ.ne_zero k),fun x hx => ?_⟩
  have hk : x k ≠ 0 := fun hz => hx (funext (fun i => by rw [Subsingleton.elim i k,hz]; rfl))
  have hf : freq x β = x k * β k :=
    Fintype.sum_eq_single k (fun i hi => (hi (Subsingleton.elim i k)).elim)
  calc
    |β k| * ‖x‖^(-η) ≤ |β k| :=
      mul_le_of_le_one_right (abs_nonneg _)
        (Real.rpow_le_one_of_one_le_of_nonpos (vector_one_norm hx) (neg_nonpos.mpr hη.le))
    _ ≤ |freq x β| := by
      rw [hf, abs_mul, ← Int.norm_eq_abs]
      exact le_mul_of_one_le_left (abs_nonneg _) (int_one_norm hk)
    _ ≤ _ := le_mul_of_one_le_right (abs_nonneg _) (skipProd_one _ _ _)

/-- The coordinate product bound follows from (C) in all finite dimensions.
Use the same exponent at every stage of descent. Restricting to a shorter
tuple only lowers its norm and coordinate weight. -/
theorem dual_by_card (H : CoordinateSubspace) (S : Finset Nat.Primes) (η : ℝ)
    (hη : 0 < η) (N : ℕ) :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι ≤ N →
    ∀ β : ι → ℝ, (∀ j, (β j:ℂ) ∈ curvePeriodField) → LinearIndependent ℚ β →
    ∀ k : ι, ∃ c : ℝ, 0 < c ∧ ∀ x : ι → ℤ, x ≠ 0 →
      c * ‖x‖^(-η) ≤ |freq x β| * skipProd S x k := by
  induction N with
  | zero =>
    intro ι _ _ hd _ _ _ k
    have hp := Fintype.card_pos_iff.mpr (show Nonempty ι from ⟨k⟩)
    omega
  | succ N ih =>
    intro ι _ _ hd β hF hβ k
    by_cases ht : 2 ≤ Fintype.card ι
    · obtain ⟨U,hU,h⟩ := H.coordinate S ι ht (dualMatrix β k)
        (dualMatrix_independent hβ k) (dualMatrix_mem hF k) η hη
      let good := fun (W : Submodule ℚ (ι → ℚ)) (x : ι → ℤ) =>
        x ≠ 0 ∧ (fun j => (x j : ℚ)) ∈ W
      let v := fun x : ι → ℤ => |freq x β| * skipProd S x k
      let w := fun x : ι → ℤ => ‖x‖^(-η)
      have hsub (W : Submodule ℚ (ι → ℚ)) (hW : W ∈ U) :
          ∃ c : ℝ, 0 < c ∧ ∀ x, good W x → c * w x ≤ v x := by
        obtain ⟨i,a,ha⟩ := eliminate W (hU W hW)
        obtain ⟨k',hk⟩ := skip_restriction ht S i k
        have hcard : Fintype.card {j // j ≠ i} < Fintype.card ι :=
          Fintype.card_subtype_lt (x := i) (by simp)
        obtain ⟨c,hc,hc'⟩ := ih {j // j ≠ i} (by omega) (reduced β i a)
          (reduced_mem hF i a) (reduced_independent hβ i a) k'
        refine ⟨c,hc,?_⟩
        rintro x ⟨hx,hxW⟩
        let y : {j // j ≠ i} → ℤ := fun j => x j
        have hy : y ≠ 0 := reduced_nonzero i a hx (ha _ hxW)
        have hnorm : ‖y‖ ≤ ‖x‖ :=
          (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr (fun j => norm_le_pi_norm x j.val)
        have hw : w x ≤ ‖y‖^(-η) := Real.rpow_le_rpow_of_nonpos
          (norm_pos_iff.mpr hy) hnorm (neg_nonpos.mpr hη.le)
        refine le_trans (mul_le_mul_of_nonneg_left hw hc.le) ((hc' y hy).trans ?_)
        unfold v
        rw [reduced_freq β i a x (ha _ hxW)]
        exact mul_le_mul_of_nonneg_left (hk x) (abs_nonneg _)
      obtain ⟨c,hc,hc1,hc'⟩ := finite_constants U good v w
        (fun x => Real.rpow_nonneg (norm_nonneg x) _) hsub
      refine ⟨c,hc,fun x hx => ?_⟩
      by_cases hx' : v x ≤ w x
      · obtain ⟨W,hW,hxW⟩ := h x hx ((dualMatrix_bound S β k x).trans hx')
        exact hc' x ⟨W,hW,hx,hxW⟩
      · exact le_trans (mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _) hc1)
          (le_of_not_ge hx')
    · exact dual_line S η hη (by omega) hβ k

end OddZeta.Asym

/-! ## Dual estimate for supported moduli (§7) -/

namespace OddZeta.Asym

open Finset Curve

/-- S-supported scaling leaves at most the unsubstituted scalar factor. -/
theorem supported_weight (S : Finset Nat.Primes) {D : ℕ} (hD : sPart S D = D) (z : ℤ) :
    freeWeight S (D*z) ≤ max 1 ‖z‖ := by
  have hd : 0 < D := hD ▸ sPart_pos S D
  unfold freeWeight
  refine max_le_max le_rfl ?_
  by_cases hz : z = 0
  · simp [hz]
  have he : (D:ℤ).natAbs = D := rfl
  rw [Int.natAbs_mul, he, sPart_mul S hd.ne' (Int.natAbs_ne_zero.mpr hz), hD, Nat.cast_mul,
    norm_mul, Int.norm_natCast, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hd.ne')]
  exact div_le_self (norm_nonneg _) (by exact_mod_cast (sPart_pos S z.natAbs))

variable {ι : Type} [Fintype ι]

/-- The product weight r on integer frequencies. -/
noncomputable def freqWeight (h : ι → ℤ) : ℝ := ∏ i, max 1 ‖h i‖

/-- The weight is never less than one. -/
theorem freqWeight_one (h : ι → ℤ) : 1 ≤ freqWeight h :=
  one_le_prod₀ (fun _ _ => le_max_left _ _)

/-- Absolute estimate for an integer frequency in the sup norm. -/
theorem freq_bound (h : ι → ℤ) (α : ι → ℝ) : |freq h α| ≤ ‖h‖ * ∑ i, |α i| := by
  rw [freq,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  rw [abs_mul, ← Int.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (norm_le_pi_norm _ _) (abs_nonneg _)

/-- Append the negative nearest integer to the scaled frequency. -/
noncomputable def dualVector (D : ℕ) (h : ι → ℤ) (α : ι → ℝ) : Option ι → ℤ :=
  fun o => o.elim (-round (D * freq h α)) (fun i => D * h i)

/-- A nonzero frequency produces a nonzero extended vector. -/
theorem dualVector_ne {D : ℕ} (hD : 0 < D) {h : ι → ℤ} (hh : h ≠ 0) (α : ι → ℝ) :
    dualVector D h α ≠ 0 := by
  intro hz
  apply hh
  ext i
  exact (mul_eq_zero.mp (show (D : ℤ) * h i = 0 from congrFun hz (some i))).resolve_left
    (Int.natCast_ne_zero.mpr hD.ne')

/-- The residual after adjoining the exceptional coordinate is the distance. -/
theorem dualVector_freq (D : ℕ) (h : ι → ℤ) (α : ι → ℝ) :
    |freq (dualVector D h α) (fun o => o.elim 1 α)| = distZ (D * freq h α) := by
  rw [freq, Fintype.sum_option, distZ]
  simp only [dualVector, Option.elim_none, Option.elim_some, Int.cast_neg, mul_one, Int.cast_mul,
    Int.cast_natCast, mul_assoc, ← mul_sum]
  rw [add_comm, sub_eq_add_neg]
  rfl

/-- Sup norm comparison, including the exceptional coordinate. -/
theorem dualVector_norm {D : ℕ} (hD : 0 < D) {h : ι → ℤ} (hh : h ≠ 0) (α : ι → ℝ) :
    ‖dualVector D h α‖ ≤ (1 + ∑ i, |α i|) * (D * ‖h‖) := by
  have ha : 0 ≤ ∑ i, |α i| := sum_nonneg (fun _ _ => abs_nonneg _)
  have hd : 1 ≤ (D:ℝ) * ‖h‖ := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast hD) (vector_one_norm hh)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  rintro (_ | i)
  · change ‖-round (D * freq h α)‖ ≤ _
    rw [norm_neg, Int.norm_eq_abs]
    let t := D * freq h α
    have hb : |t| ≤ D * (‖h‖ * ∑ i, |α i|) := by
      rw [show t = _ from rfl, abs_mul, abs_of_nonneg (Nat.cast_nonneg D)]
      exact mul_le_mul_of_nonneg_left (freq_bound h α) (Nat.cast_nonneg _)
    calc
      |(round t : ℝ)| = |t - (t - (round t : ℝ))| := by rw [sub_sub_cancel]
      _ ≤ |t| + |t - (round t : ℝ)| := abs_sub _ _
      _ ≤ D * (‖h‖ * ∑ i, |α i|) + 1/2 := add_le_add hb (abs_sub_round _)
      _ ≤ _ := by linarith
  · change ‖(D:ℤ) * h i‖ ≤ _
    rw [norm_mul, Int.norm_natCast]
    exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm h i) (Nat.cast_nonneg D)).trans
      (le_mul_of_one_le_left (by positivity) (by simpa using ha))

variable [DecidableEq ι]

/-- Bounding the entire coordinate product after supported scaling. -/
theorem dualVector_weight (S : Finset Nat.Primes) {D : ℕ} (hD : sPart S D = D)
    (h : ι → ℤ) (α : ι → ℝ) : skipProd S (dualVector D h α) none ≤ freqWeight h := by
  simp only [skipProd, Fintype.prod_option, ite_true, Option.some_ne_none, ite_false,
    one_mul, dualVector, Option.elim_some, freqWeight]
  exact prod_le_prod₀ (fun i _ => zero_le_one.trans (freeWeight_one _ _))
    (fun i _ => supported_weight S hD (h i))

/-- Dual estimate in §7, uniform in all supported moduli and frequencies. -/
theorem dual (H : CoordinateSubspace) (S : Finset Nat.Primes) {α : ι → ℝ}
    (hF : ∀ i, (α i:ℂ) ∈ curvePeriodField)
    (hα : LinearIndependent ℚ (fun i : Option ι => i.elim 1 α)) {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ D : ℕ, sPart S D = D → ∀ h : ι → ℤ, h ≠ 0 →
      c * ((D:ℝ) * ‖h‖)^(-η) ≤ freqWeight h * distZ (D * freq h α) := by
  let β : Option ι → ℝ := fun i => i.elim 1 α
  have hb (i : Option ι) : (β i : ℂ) ∈ curvePeriodField := by
    cases i with
    | none => simp [β]
    | some i => exact hF i
  obtain ⟨c,hc,h⟩ := dual_by_card H S η hη _ (Option ι) le_rfl β hb hα none
  let B := 1 + ∑ i, |α i|
  have hB : 0 < B := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨c * B^(-η), by positivity, fun D hD a ha => ?_⟩
  have hd : 0 < D := hD ▸ sPart_pos S D
  have he := dualVector_ne hd ha α
  have hp := Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr he) (dualVector_norm hd ha α)
    (neg_nonpos.mpr hη.le)
  rw [mul_assoc, ← Real.mul_rpow hB.le (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))]
  refine le_trans (mul_le_mul_of_nonneg_left hp hc.le) ((h _ he).trans ?_)
  rw [show β = _ from rfl, dualVector_freq, mul_comm]
  exact mul_le_mul_of_nonneg_right (dualVector_weight S hD a α) (distZ_bounds _).1

end OddZeta.Asym

/-! ## Reciprocal sums of separated circle points (§7) -/

namespace OddZeta.Asym

open Finset Real

/-- Telescoping logarithmic majorant for a harmonic sum. -/
theorem harmonic_estimate (n : ℕ) :
    ∑ i ∈ Icc 1 n, (i : ℝ)⁻¹ ≤ 1 + log n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : (Icc 1 (n+1) : Finset ℕ) = insert (n+1) (Icc 1 n) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    rw [hs, sum_insert (by simp)]
    by_cases he : n = 0
    · simp [he]
    have hp : 0 < (n:ℝ) := by positivity
    have ht := Real.log_le_sub_one_of_pos (div_pos hp (show 0 < (n:ℝ)+1 by positivity))
    rw [Real.log_div hp.ne' (by positivity)] at ht
    have hi : (n:ℝ)/(n+1) + ((n:ℝ)+1)⁻¹ = 1 := by field_simp
    push_cast
    linarith

/-- The difference can be tested with the difference of the nearest integers. -/
theorem distZ_diff (x y : ℝ) :
    distZ (x-y) ≤ |(x - (round x:ℤ)) - (y - (round y:ℤ))| := by
  have h := distZ_le (x-y) (round x - round y)
  rw [Int.cast_sub] at h
  exact h.trans_eq (congrArg abs (by ring))

/-- On either half of the circle, separation survives taking the distance to zero. -/
theorem distZ_same_half {x y : ℝ} (h : (0 ≤ x - (round x:ℤ)) ↔ (0 ≤ y - (round y:ℤ))) :
    distZ (x-y) ≤ |distZ x - distZ y| := by
  refine (distZ_diff x y).trans_eq ?_
  unfold distZ
  by_cases hx : 0 ≤ x - (round x:ℤ)
  · rw [abs_of_nonneg hx, abs_of_nonneg (h.mp hx)]
  · rw [abs_of_neg (lt_of_not_ge hx), abs_of_neg (lt_of_not_ge (mt h.mpr hx)),
      neg_sub_neg, abs_sub_comm]

/-- The scaled unit bins are disjoint on one half of the circle. -/
theorem bins_distinct {x y T : ℝ} (hT : 0 ≤ T)
    (h : (0 ≤ x - (round x:ℤ)) ↔ (0 ≤ y - (round y:ℤ)))
    (he : 1 ≤ T * distZ (x-y)) :
    ⌊T * distZ x⌋₊ ≠ ⌊T * distZ y⌋₊ := by
  intro hf
  have hxy := he.trans (mul_le_mul_of_nonneg_left (distZ_same_half h) hT)
  rw [← abs_of_nonneg hT, ← abs_mul, mul_sub] at hxy
  have hx := Nat.floor_le (mul_nonneg hT (distZ_bounds x).1)
  have hy := Nat.floor_le (mul_nonneg hT (distZ_bounds y).1)
  have hX := Nat.lt_floor_add_one (T * distZ x)
  have hY := Nat.lt_floor_add_one (T * distZ y)
  rw [hf] at hx hX
  exact (not_lt_of_ge hxy) (abs_lt.mpr ⟨by linarith, by linarith⟩)

variable {γ : Type}

/-- One half of the separated reciprocal sum, with a lower bound for the weights. -/
theorem half_reciprocals (G : Finset γ) (φ w : γ → ℝ) {R A U : ℝ}
    (hR : 0 < R) (hA : 0 < A) (hU : A*R ≤ U) (hu : 1 ≤ U)
    (hw : ∀ i ∈ G, R ≤ w i)
    (hz : ∀ i ∈ G, 1 ≤ A*R*distZ (φ i))
    (hs : ∀ i ∈ G, ∀ j ∈ G, i ≠ j → 1 ≤ A*R*distZ (φ i - φ j))
    (hc : ∀ i ∈ G, ∀ j ∈ G, (0 ≤ φ i - (round (φ i):ℤ)) ↔ (0 ≤ φ j - (round (φ j):ℤ))) :
    ∑ i ∈ G, (w i * distZ (φ i))⁻¹ ≤ A * (1 + log U) := by
  let b := fun i => ⌊A*R*distZ (φ i)⌋₊
  have hb (i : γ) (hi : i ∈ G) : b i ∈ Icc 1 ⌊U⌋₊ := by
    refine mem_Icc.mpr ⟨Nat.le_floor (by simpa using hz i hi), Nat.floor_mono ?_⟩
    exact le_trans (mul_le_of_le_one_right (by positivity)
      ((distZ_bounds _).2.trans (by norm_num))) hU
  calc
    _ ≤ ∑ k ∈ Icc 1 ⌊U⌋₊, A * (k:ℝ)⁻¹ := by
      apply sum_le_sum_of_injOn b
      · intro i hi j hj he
        by_contra neq
        exact bins_distinct (by positivity) (hc i hi j hj) (hs i hi j hj neq) he
      · rintro _ hk
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
        exact hb i hi
      · intro i hi
        have hp : 0 < distZ (φ i) := pos_of_mul_pos_right
          (zero_lt_one.trans_le (hz i hi)) (by positivity)
        have hk : 0 < (b i : ℝ) := Nat.cast_pos.mpr (mem_Icc.mp (hb i hi)).1
        have hwi := hR.trans_le (hw i hi)
        rw [inv_le_iff_one_le_mul₀ (mul_pos hwi hp), mul_right_comm, ← div_eq_mul_inv,
          one_le_div hk]
        exact (Nat.floor_le (by positivity : 0 ≤ A*R*distZ (φ i))).trans
          (by rw [← mul_assoc]; gcongr; exact hw i hi)
      · intro _ _ _
        positivity
    _ = A * ∑ k ∈ Icc 1 ⌊U⌋₊, (k:ℝ)⁻¹ := (mul_sum _ _ _).symm
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ((harmonic_estimate _).trans (add_le_add le_rfl ?_)) hA.le
      exact Real.log_le_log (Nat.cast_pos.mpr (Nat.floor_pos.mpr hu))
        (Nat.floor_le (zero_le_one.trans hu))

/-- The two halves give a logarithmic loss independent of the number of points. -/
theorem separated_reciprocals (G : Finset γ) (φ w : γ → ℝ) {R A U : ℝ}
    (hR : 0 < R) (hA : 0 < A) (hU : A*R ≤ U) (hu : 1 ≤ U)
    (hw : ∀ i ∈ G, R ≤ w i)
    (hz : ∀ i ∈ G, 1 ≤ A*R*distZ (φ i))
    (hs : ∀ i ∈ G, ∀ j ∈ G, i ≠ j → 1 ≤ A*R*distZ (φ i - φ j)) :
    ∑ i ∈ G, (w i * distZ (φ i))⁻¹ ≤ 2 * (A * (1 + log U)) := by
  let p := fun i => 0 ≤ φ i - (round (φ i):ℤ)
  rw [← sum_filter_add_sum_filter_not G p, two_mul]
  refine add_le_add (half_reciprocals _ _ _ hR hA hU hu
    (fun i hi => hw i (mem_filter.mp hi).1) (fun i hi => hz i (mem_filter.mp hi).1)
    (fun i hi j hj => hs i (mem_filter.mp hi).1 j (mem_filter.mp hj).1) ?_)
    (half_reciprocals _ _ _ hR hA hU hu
    (fun i hi => hw i (mem_filter.mp hi).1) (fun i hi => hz i (mem_filter.mp hi).1)
    (fun i hi j hj => hs i (mem_filter.mp hi).1 j (mem_filter.mp hj).1) ?_)
  · exact fun i hi j hj => iff_of_true (mem_filter.mp hi).2 (mem_filter.mp hj).2
  · exact fun i hi j hj => iff_of_false (mem_filter.mp hi).2 (mem_filter.mp hj).2

end OddZeta.Asym

/-! ## Dyadic grouping of all nonzero frequencies (§7) -/

namespace OddZeta.Asym

open Finset Curve

/-- Scalar dyadic index with zero placed together with the unit frequencies. -/
def dyadic (z : ℤ) : ℕ := Nat.log 2 (max 1 z.natAbs)

/-- Sharp scalar comparison, ignoring the sign. -/
theorem dyadic_bounds (z : ℤ) :
    (2:ℝ)^dyadic z ≤ max 1 ‖z‖ ∧ max 1 ‖z‖ ≤ 2 * (2:ℝ)^dyadic z := by
  have he : ((max 1 z.natAbs : ℕ):ℝ) = max 1 ‖z‖ := by
    rw [Nat.cast_max, Nat.cast_one, Nat.cast_natAbs, Int.cast_abs, Int.norm_eq_abs]
  rw [← he, dyadic]
  constructor
  · exact_mod_cast Nat.pow_log_le_self 2 (by omega : max 1 z.natAbs ≠ 0)
  · have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (max 1 z.natAbs)
    rw [pow_succ'] at ht
    exact_mod_cast ht.le

variable {ι : Type} [Fintype ι]

/-- Product of the lower endpoints of the dyadic intervals. -/
noncomputable def dyadicMass (g : ι → ℕ) : ℝ := ∏ i, (2:ℝ)^(g i)

/-- The lower endpoint of each group is positive. -/
theorem dyadicMass_pos (g : ι → ℕ) : 0 < dyadicMass g :=
  prod_pos (fun _ _ => by positivity)

/-- The class controls the product weight from below. -/
theorem mass_le_weight {g : ι → ℕ} {h : ι → ℤ} (hg : dyadic ∘ h = g) :
    dyadicMass g ≤ freqWeight h := by
  subst g
  exact prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => (dyadic_bounds (h i)).1)

/-- The same class controls the product weight from above. -/
theorem weight_le_mass {g : ι → ℕ} {h : ι → ℤ} (hg : dyadic ∘ h = g) :
    freqWeight h ≤ 4^Fintype.card ι * dyadicMass g := by
  subst g
  rw [dyadicMass, ← card_univ, ← prod_const, ← prod_mul_distrib]
  apply prod_le_prod₀ (fun _ _ => zero_le_one.trans (le_max_left _ _))
  intro i _
  exact (dyadic_bounds (h i)).2.trans
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

/-- This upper comparison still holds for differences inside one group. -/
theorem weight_sub_mass {g : ι → ℕ} {h t : ι → ℤ}
    (hg : dyadic ∘ h = g) (tg : dyadic ∘ t = g) :
    freqWeight (h-t) ≤ 4^Fintype.card ι * dyadicMass g := by
  rw [dyadicMass, ← card_univ, ← prod_const, ← prod_mul_distrib]
  apply prod_le_prod₀ (fun _ _ => zero_le_one.trans (le_max_left _ _))
  intro i _
  have hh := (dyadic_bounds (h i)).2
  have ht := (dyadic_bounds (t i)).2
  rw [show dyadic (h i) = _ from congrFun hg i] at hh
  rw [show dyadic (t i) = _ from congrFun tg i] at ht
  rw [Pi.sub_apply]
  have hx := (le_max_left _ _).trans hh
  have hy := (le_max_right _ _).trans hh
  have hz := (le_max_right _ _).trans ht
  exact max_le (by linarith) ((norm_sub_le _ _).trans (by linarith))

/-- Additivity of the phase evaluated on a difference. -/
theorem freq_sub (h t : ι → ℤ) (α : ι → ℝ) :
    freq (h-t) α = freq h α - freq t α := by
  simp only [freq, Pi.sub_apply, Int.cast_sub, sub_mul, sum_sub_distrib]

/-- Multiplying the truncated dual bound by the group weight gives circle separation. -/
theorem separation {A R : ℝ} (ha : 0 ≤ A) (x : ℝ) (h : ι → ℤ)
    (hr : freqWeight h ≤ 4^Fintype.card ι * R)
    (he : 4^Fintype.card ι ≤ A * (freqWeight h * distZ x)) :
    1 ≤ A * R * distZ x := by
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < 4^Fintype.card ι)).mp
  rw [mul_one]
  refine he.trans ?_
  calc
    _ ≤ A * (4^Fintype.card ι * R * distZ x) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr (distZ_bounds _).1) ha
    _ = _ := by ring

/-- Reciprocal cost of any group of frequencies in the truncation. -/
theorem dyadic_reciprocals (G : Finset (ι → ℤ)) (α : ι → ℝ) (D N : ℕ)
    {A U : ℝ} (hA : 0 < A) (hu : 1 ≤ U)
    (ht : ∀ h : ι → ℤ, h ≠ 0 → ‖h‖ ≤ 2 * N →
      4^Fintype.card ι ≤ A * (freqWeight h * distZ (D * freq h α)))
    (g : ι → ℕ) (hU : A*dyadicMass g ≤ U)
    (hc : ∀ h ∈ G, dyadic ∘ h = g) (hz : ∀ h ∈ G, h ≠ 0) (hb : ∀ h ∈ G, ‖h‖ ≤ N) :
    ∑ h ∈ G, (freqWeight h * distZ (D * freq h α))⁻¹ ≤ 2 * (A * (1 + Real.log U)) := by
  refine separated_reciprocals G (fun h => D * freq h α) freqWeight
    (dyadicMass_pos g) hA hU hu (fun h hh => mass_le_weight (hc h hh)) ?_ ?_
  · intro h hh
    exact separation hA.le _ h (weight_le_mass (hc h hh))
      (ht h (hz h hh) ((hb h hh).trans (by linarith)))
  · intro h hh t h' hne
    rw [← mul_sub, ← freq_sub]
    exact separation hA.le _ (h-t) (weight_sub_mass (hc h hh) (hc t h'))
      (ht (h-t) (sub_ne_zero.mpr hne)
        ((norm_sub_le _ _).trans (by linarith [hb h hh, hb t h'])))

variable [DecidableEq ι]

/-- The finite set of possible dyadic classes at cutoff N. -/
def classes (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) : Finset (ι → ℕ) :=
  Fintype.piFinset (fun _ => range (Nat.log 2 N + 1))

/-- Exact cardinality of the class set. -/
theorem classes_card (N : ℕ) :
    (classes ι N).card = (Nat.log 2 N + 1)^Fintype.card ι := by
  simp [classes, Fintype.card_piFinset]

/-- A vector in the truncation maps to an allowed class. -/
theorem mem_classes {N : ℕ} (hN : 0 < N) {h : ι → ℤ} (hh : ‖h‖ ≤ N) :
    dyadic ∘ h ∈ classes ι N := by
  apply Fintype.mem_piFinset.mpr
  intro i
  apply mem_range.mpr
  apply Nat.lt_succ_of_le
  simp only [Function.comp_apply,dyadic]
  apply Nat.log_mono_right
  have hi := (norm_le_pi_norm h i).trans hh
  refine max_le hN ?_
  have he : ((h i).natAbs:ℝ) = ‖h i‖ := by rw [Nat.cast_natAbs, Int.cast_abs, Int.norm_eq_abs]
  rw [← he] at hi
  exact_mod_cast hi

/-- Uniform upper bound for the class mass. -/
theorem class_mass_bound {N : ℕ} (hN : 0 < N) {g : ι → ℕ} (hg : g ∈ classes ι N) :
    dyadicMass g ≤ (N:ℝ)^Fintype.card ι := by
  rw [← card_univ, ← prod_const]
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro i _
  have hi : g i ≤ Nat.log 2 N := Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp hg i))
  exact_mod_cast ((Nat.pow_le_pow_right (by decide : 0 < 2) hi).trans
    (Nat.pow_log_le_self 2 hN.ne'))

/-- Sum of the reciprocal terms in the discrepancy inequality, with a
fully explicit loss due to the number of classes and spacing. -/
theorem all_reciprocals (G : Finset (ι → ℤ)) (α : ι → ℝ) (D N : ℕ) (hN : 0 < N)
    {A : ℝ} (ha : 1 ≤ A)
    (ht : ∀ h : ι → ℤ, h ≠ 0 → ‖h‖ ≤ 2 * N →
      4^Fintype.card ι ≤ A * (freqWeight h * distZ (D * freq h α)))
    (hz : ∀ h ∈ G, h ≠ 0) (hb : ∀ h ∈ G, ‖h‖ ≤ N) :
    ∑ h ∈ G, (freqWeight h * distZ (D * freq h α))⁻¹ ≤
      ((Nat.log 2 N : ℝ) + 1)^Fintype.card ι *
        (2 * (A * (1 + Real.log (A * (N:ℝ)^Fintype.card ι)))) := by
  have hA := zero_lt_one.trans_le ha
  have hu : 1 ≤ A * (N:ℝ)^Fintype.card ι :=
    one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ (by exact_mod_cast hN))
  have hm : ∀ h ∈ G, dyadic ∘ h ∈ classes ι N := fun h hh => mem_classes hN (hb h hh)
  rw [← sum_fiberwise_of_maps_to hm]
  have ht' (g : ι → ℕ) (hg : g ∈ classes ι N) :=
    dyadic_reciprocals (G.filter fun h => dyadic ∘ h = g) α D N hA hu ht g
      (mul_le_mul_of_nonneg_left (class_mass_bound hN hg) hA.le)
      (fun _ hi => (mem_filter.mp hi).2) (fun i hi => hz i (mem_filter.mp hi).1)
      (fun i hi => hb i (mem_filter.mp hi).1)
  exact (sum_le_sum ht').trans_eq (by rw [sum_const,nsmul_eq_mul,classes_card]; push_cast; rfl)

end OddZeta.Asym

/-! ## From the dual inequality to a power-saving discrepancy sum (§7) -/

namespace OddZeta.Asym

open Curve Finset Real

/-- The number of dyadic blocks per coordinate loses any prescribed power. -/
theorem dyadic_count {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 < t) :
    (Nat.log 2 N:ℝ) + 1 ≤ (1/t/log 2 + 1) * (N:ℝ)^t := by
  have hp : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hpow : (2:ℝ)^Nat.log 2 N ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 hN.ne'
  have he := (Real.log_le_log (by positivity) hpow).trans (log_le_rpow_div (Nat.cast_nonneg _) ht)
  rw [Real.log_pow] at he
  rw [add_mul, one_mul]
  apply add_le_add _ (Real.one_le_rpow hp ht.le)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul]
  exact (le_div_iff₀ hl).mpr he

/-- Harmonic loss in the separation estimate, bounded by a small power. -/
theorem dyadic_log {N : ℝ} (hN : 1 ≤ N) {A η t : ℝ} (ha : 1 ≤ A) (hη : 0 < η)
    (ht : 0 < t) (d : ℕ) :
    1 + log (A * N^(2*η) * N^d) ≤ (1 + log A + (2*η + d)/t) * N^t := by
  have hn := zero_lt_one.trans_le hN
  have hp := zero_lt_one.trans_le ha
  have he := Real.log_le_rpow_div hn.le ht
  have he' := Real.one_le_rpow hN ht.le
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hp.ne' (by positivity),
    Real.log_rpow hn, Real.log_pow]
  calc
    _ = (1 + log A) + (2*η + d) * log N := by ring
    _ ≤ (1 + log A) * N^t + (2*η + d) * (N^t/t) :=
      add_le_add (le_mul_of_one_le_right (add_nonneg zero_le_one (log_nonneg ha)) he')
        (mul_le_mul_of_nonneg_left he (by positivity))
    _ = _ := by ring

/-- Elementary accounting of the two polynomial losses and logarithms. -/
theorem dyadic_power {N : ℕ} (hN : 0 < N) {A η t : ℝ} (ha : 1 ≤ A) (hη : 0 < η)
    (ht : 0 < t) (d : ℕ) :
    ((Nat.log 2 N:ℝ)+1)^d * (2 * (A * (N:ℝ)^(2*η) * (1 + log (A * (N:ℝ)^(2*η) * (N:ℝ)^d)))) ≤
      ((1/t/log 2 + 1)^d * (2 * (A * (1 + log A + (2*η+d)/t)))) * (N:ℝ)^(t*d+2*η+t) := by
  have hnx : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hn := zero_lt_one.trans_le hnx
  have hp := zero_lt_one.trans_le ha
  have hl : 0 ≤ log (A * (N:ℝ)^(2*η) * (N:ℝ)^d) :=
    log_nonneg (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le ha (one_le_rpow hnx (by positivity))) (one_le_pow₀ hnx))
  calc
    _ ≤ ((1/t/log 2+1)*(N:ℝ)^t)^d *
        (2 * (A * (N:ℝ)^(2*η) * ((1 + log A + (2*η+d)/t) * (N:ℝ)^t))) := by
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (dyadic_count hN ht) d)
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (dyadic_log hnx ha hη ht d) (by positivity)) (by positivity))
        (by positivity) (pow_nonneg
          (mul_nonneg (add_nonneg (div_nonneg (by positivity) (log_nonneg (by norm_num)))
            zero_le_one) (by positivity)) _)
    _ = _ := by
      rw [Real.rpow_add hn, Real.rpow_add hn, Real.rpow_mul_natCast hn.le, mul_pow]
      ring

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A single dual constant suffices for all cutoffs, including differences. -/
theorem truncated_dual (H : CoordinateSubspace) (S : Finset Nat.Primes) {α : ι → ℝ}
    (hF : ∀ i, (α i:ℂ) ∈ curvePeriodField)
    (hα : LinearIndependent ℚ (fun i : Option ι => i.elim 1 α)) {η : ℝ} (hη : 0 < η) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ N D : ℕ, D ≤ N → sPart S D = D →
      ∀ h : ι → ℤ, h ≠ 0 → ‖h‖ ≤ 2 * N →
        4^Fintype.card ι ≤ A*(N:ℝ)^(2*η) * (freqWeight h * distZ (D * freq h α)) := by
  obtain ⟨c,hc,he⟩ := dual H S hF hα hη
  let B := ((4:ℝ)^Fintype.card ι * (2:ℝ)^η)/c
  refine ⟨max 1 B,le_max_left _ _,fun N D hN hD h hh hb => ?_⟩
  have hd : 0 < D := hD ▸ sPart_pos S D
  have hn : 0 < N := hd.trans_le hN
  have hp : 0 < (D:ℝ)*‖h‖ := mul_pos (by positivity) (norm_pos_iff.mpr hh)
  have hnd : (D:ℝ)*‖h‖ ≤ 2*(N:ℝ)^2 := by
    calc
      _ ≤ (N:ℝ)*(2*N) := mul_le_mul (by exact_mod_cast hN) hb (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hz := (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hp hnd
    (neg_nonpos.mpr hη.le)) hc.le).trans (he D hD h hh)
  have hr : ((N:ℝ)^2)^η = (N:ℝ)^(2*η) := by
    simpa using (Real.rpow_natCast_mul (Nat.cast_nonneg (α := ℝ) N) 2 η).symm
  rw [Real.rpow_neg (by positivity), Real.mul_rpow (by norm_num) (by positivity), hr] at hz
  calc
    _ = B * (N:ℝ)^(2*η) * (c * ((2:ℝ)^η * (N:ℝ)^(2*η))⁻¹) := by
      unfold B
      field_simp
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      hz (by positivity) (by positivity)

/-- The reciprocal denominator sum in the Erdős–Turán–Koksma estimate.
The statement is uniform over all subsets of the truncated frequencies. -/
theorem reciprocal_power (H : CoordinateSubspace) (S : Finset Nat.Primes) {α : ι → ℝ}
    (hF : ∀ i, (α i:ℂ) ∈ curvePeriodField)
    (hα : LinearIndependent ℚ (fun i : Option ι => i.elim 1 α)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N D : ℕ, D ≤ N → sPart S D = D →
      ∀ G : Finset (ι → ℤ), (∀ h ∈ G, h ≠ 0) → (∀ h ∈ G, ‖h‖ ≤ N) →
      ∑ h ∈ G, (freqWeight h * distZ (D * freq h α))⁻¹ ≤ C*(N:ℝ)^ε := by
  let d := Fintype.card ι
  let t := ε/(2*(d+1:ℝ))
  let η := ε/4
  have ht : 0 < t := by unfold t; positivity
  have hη : 0 < η := by unfold η; positivity
  have hr : t*d+2*η+t = ε := by unfold η t; field_simp; ring
  obtain ⟨A,ha,he⟩ := truncated_dual H S hF hα hη
  have hl := log_nonneg ha
  have hA := zero_lt_one.trans_le ha
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨(1/t/log 2 + 1)^d * (2 * (A * (1 + log A + (2*η+d)/t))),by positivity,?_⟩
  intro N D hnd hD G hz hb
  have hd : 0 < D := hD ▸ sPart_pos S D
  have hn : 0 < N := hd.trans_le hnd
  have he' := dyadic_power hn ha hη ht d
  rw [hr] at he'
  exact (all_reciprocals G α D N hn
    (one_le_mul_of_one_le_of_one_le ha (one_le_rpow (by exact_mod_cast hn) (by positivity)))
    (he N D hnd hD) hz hb).trans he'

end OddZeta.Asym

#lint+ docBlameThm
