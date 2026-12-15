module

import Batteries.Tactic.Lint
public import OddZeta.Dual
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-! # OddZeta.ScaledDual · v0.3.0

The coordinate subspace hypothesis gives a multiplicative estimate in
which even the exceptional coordinate retains its finite-place factor.
Clearing a different supported denominator in each coordinate then gives
a uniform lower bound on the distance from an integer.
-/

@[expose] public section

namespace OddZeta.Asym

open Curve Finset

/-- Local primality for the coordinate norms at the finite places. -/
local instance primeFactScaledDual (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩

variable {d : Type} [Fintype d]

/-- Product of all finite-place adjusted coordinate weights. -/
noncomputable def fullWeight (S : Finset Nat.Primes) (x : d → ℤ) : ℝ :=
  ∏ i, freeWeight S (x i)

/-- Every nonzero coordinate contributes at least one, and zeros have weight one. -/
theorem fullWeight_one (S : Finset Nat.Primes) (x : d → ℤ) : 1 ≤ fullWeight S x :=
  one_le_prod₀ (fun _ _ => freeWeight_one _ _)

variable [DecidableEq d]

/-- Multiplying the exceptional row by its real coordinate norm restores
the complete product of finite and real coordinate weights. -/
theorem scaledMatrix_bound (S : Finset Nat.Primes) (β : d → ℝ) (k : d) (x : d → ℤ) :
    (∏ i, ‖(dualMatrix β k).mulVec (fun j => x j) i‖) *
        (∏ p : S, ∏ i, ‖(x i : ℚ_[p.val.val])‖) * ‖x k‖ ≤ |freq x β| * fullWeight S x := by
  rw [prod_comm (s := (univ : Finset S)), ← prod_mul_distrib]
  have hf : (∏ i : d, if i = k then |freq x β| else 1) = |freq x β| := by simp
  have hn : (∏ i : d, if i = k then ‖x k‖ else 1) = ‖x k‖ := by simp
  rw [← hf, ← hn, fullWeight, ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_le_prod₀
  · intro i _
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (prod_nonneg fun _ _ => norm_nonneg _))
      (by split <;> positivity)
  intro i _
  rw [dualMatrix_apply]
  by_cases h : i = k
  · subst i
    simp only [ite_true, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    rw [mul_comm (∏ p : S, ‖(x k : ℚ_[p.val.val])‖)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    simpa only [Complex.norm_intCast, Int.norm_eq_abs] using freeWeight_bound S (x k)
  · simpa only [ite_eq_right h, one_mul, mul_one] using freeWeight_bound S (x i)

/-- Restriction to the graph coordinates decreases the full weight. -/
theorem fullWeight_restrict (S : Finset Nat.Primes) (x : d → ℤ) (i : d) :
    fullWeight S (fun j : {j // j ≠ i} => x j) ≤ fullWeight S x := by
  unfold fullWeight
  rw [← Equiv.prod_comp (Equiv.optionSubtypeNe i) (fun j => freeWeight S (x j)),
    Fintype.prod_option]
  exact le_mul_of_one_le_left (zero_le_one.trans (fullWeight_one S _)) (freeWeight_one S _)

/-- Height comparison on a fixed rational graph. -/
theorem graph_height (i : d) (a : {j // j ≠ i} → ℚ) (x : d → ℤ)
    (hx : (x i : ℚ) = ∑ j : {j // j ≠ i}, (x j : ℚ) * a j) :
    ‖x‖ ≤ (1 + ∑ j, |(a j : ℝ)|) * ‖fun j : {j // j ≠ i} => x j‖ := by
  let y : {j // j ≠ i} → ℤ := fun j => x j
  have ha : 0 ≤ ∑ j, |(a j : ℝ)| := sum_nonneg fun _ _ => abs_nonneg _
  have hB : 1 ≤ 1 + ∑ j, |(a j : ℝ)| := le_add_of_nonneg_right ha
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (zero_le_one.trans hB) (norm_nonneg _))).mpr
  intro j
  by_cases hj : j = i
  · subst j
    have he := congrArg (fun z : ℚ => (z:ℝ)) hx
    push_cast at he
    rw [Int.norm_eq_abs, he]
    refine (freq_bound y (fun j => (a j:ℝ))).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
  · exact (norm_le_pi_norm y ⟨j,hj⟩).trans
      (le_mul_of_one_le_left (norm_nonneg _) hB)

omit [DecidableEq d] in
/-- Uniformize the choice of a coordinate realizing the maximum norm. -/
theorem max_constants (v w : (d → ℤ) → ℝ) (hw : ∀ x, 0 ≤ w x)
    (h : ∀ k : d, ∃ c : ℝ, 0 < c ∧ ∀ x, x ≠ 0 ∧ ‖x k‖ = ‖x‖ → c * w x ≤ v x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, x ≠ 0 → c * w x ≤ v x := by
  obtain ⟨c,hc,_,he⟩ := finite_constants univ
    (fun k (x : d → ℤ) => x ≠ 0 ∧ ‖x k‖ = ‖x‖) v w hw (fun k _ => h k)
  refine ⟨c,hc,fun x hx => he x ?_⟩
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! hz
    exact hx (funext hz)
  obtain ⟨k,hk,hm⟩ := exists_max_image univ (fun i => ‖x i‖) ⟨i,mem_univ _⟩
  refine ⟨k,hk,hx,le_antisymm (norm_le_pi_norm x k) ?_⟩
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun j => hm j (mem_univ _))

omit [DecidableEq d] in
/-- Height loss on one graph is absorbed into the lower-bound constant. -/
theorem graph_loss {A c X Y η : ℝ} (ha : 0 < A) (hc : 0 < c) (hy : 0 < Y)
    (hη : 0 < η) (hle : Y ≤ X) (hge : X ≤ A * Y) :
    c / A * (X^(-η) * X) ≤ c * (Y^(-η) * Y) := by
  calc
    _ ≤ c / A * (Y^(-η) * (A * Y)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul
        (Real.rpow_le_rpow_of_nonpos hy hle (neg_nonpos.mpr hη.le)) hge
        (hy.le.trans hle) (by positivity)) (by positivity)
    _ = _ := by field_simp

/-- Lower bound with all finite-place factors kept. The maximal
coordinate can change after each rational graph substitution. -/
theorem full_dual_by_card (H : CoordinateSubspace) (S : Finset Nat.Primes) (η : ℝ)
    (hη : 0 < η) (N : ℕ) :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι ≤ N →
    ∀ β : ι → ℝ, (∀ j, (β j:ℂ) ∈ curvePeriodField) → LinearIndependent ℚ β →
    ∃ c : ℝ, 0 < c ∧ ∀ x : ι → ℤ, x ≠ 0 →
      c * (‖x‖^(-η) * ‖x‖) ≤ |freq x β| * fullWeight S x := by
  induction N with
  | zero =>
    intro ι _ _ hd β _ _
    refine ⟨1,one_pos,fun x hx => (hx ?_).elim⟩
    ext i
    have hp := Fintype.card_pos_iff.mpr (show Nonempty ι from ⟨i⟩)
    omega
  | succ N ih =>
    intro ι _ _ hd β hF hβ
    let v := fun x : ι → ℤ => |freq x β| * fullWeight S x
    let w := fun x : ι → ℤ => ‖x‖^(-η) * ‖x‖
    have hw (x) : 0 ≤ w x := by unfold w; positivity
    refine max_constants v w hw ?_
    intro k
    by_cases ht : 2 ≤ Fintype.card ι
    · obtain ⟨U,hU,h⟩ := H.coordinate S ι ht (dualMatrix β k)
        (dualMatrix_independent hβ k) (dualMatrix_mem hF k) η hη
      let good := fun (W : Submodule ℚ (ι → ℚ)) (x : ι → ℤ) =>
        x ≠ 0 ∧ (fun j => (x j : ℚ)) ∈ W
      have hsub (W : Submodule ℚ (ι → ℚ)) (hW : W ∈ U) :
          ∃ c : ℝ, 0 < c ∧ ∀ x, good W x → c * w x ≤ v x := by
        obtain ⟨i,a,ha⟩ := eliminate W (hU W hW)
        have hcard : Fintype.card {j // j ≠ i} < Fintype.card ι :=
          Fintype.card_subtype_lt (x := i) (by simp)
        obtain ⟨c,hc,hc'⟩ := ih {j // j ≠ i} (by omega) (reduced β i a)
          (reduced_mem hF i a) (reduced_independent hβ i a)
        let A := 1 + ∑ j, |(a j : ℝ)|
        have hA : 0 < A := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => abs_nonneg _)
        refine ⟨c / A,by positivity,?_⟩
        rintro x ⟨hx,hxW⟩
        let y : {j // j ≠ i} → ℤ := fun j => x j
        have hy : y ≠ 0 := reduced_nonzero i a hx (ha _ hxW)
        have hnorm : ‖y‖ ≤ ‖x‖ :=
          (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun j => norm_le_pi_norm x j
        refine le_trans (graph_loss hA hc (norm_pos_iff.mpr hy) hη hnorm
          (graph_height i a x (ha _ hxW))) ((hc' y hy).trans ?_)
        unfold v
        rw [reduced_freq β i a x (ha _ hxW)]
        exact mul_le_mul_of_nonneg_left (fullWeight_restrict _ _ _) (abs_nonneg _)
      obtain ⟨c,hc,hc1,hc'⟩ := finite_constants U good v w hw hsub
      refine ⟨c,hc,?_⟩
      rintro x ⟨hx,hk⟩
      by_cases hx' : v x ≤ w x
      · have he := (scaledMatrix_bound S β k x).trans hx'
        rw [hk] at he
        obtain ⟨W,hW,hxW⟩ := h x hx (le_of_mul_le_mul_right he (norm_pos_iff.mpr hx))
        exact hc' x ⟨W,hW,hx,hxW⟩
      · exact le_trans (mul_le_of_le_one_left (hw x) hc1) (le_of_not_ge hx')
    · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      refine ⟨|β k|,abs_pos.mpr (hβ.ne_zero k),?_⟩
      rintro x ⟨hx,hk⟩
      have hf : freq x β = x k * β k :=
        Fintype.sum_eq_single k (fun i hi => (hi (Subsingleton.elim i k)).elim)
      calc
        _ ≤ |β k| * ‖x‖ := mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (norm_nonneg _)
            (Real.rpow_le_one_of_one_le_of_nonpos (vector_one_norm hx) (neg_nonpos.mpr hη.le)))
          (abs_nonneg _)
        _ = |freq x β| := by rw [hf, abs_mul, ← Int.norm_eq_abs, hk, mul_comm]
        _ ≤ _ := le_mul_of_one_le_right (abs_nonneg _) (fullWeight_one _ _)

/-- Products of supported integers, including any complementary product,
are again supported. -/
theorem supported_prod {ι : Type} (S : Finset Nat.Primes) {P : ι → ℕ}
    (hP : ∀ i, sPart S (P i) = P i) (I : Finset ι) :
    sPart S (∏ i ∈ I, P i) = ∏ i ∈ I, P i := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [sPart]
  | @insert i I hi ih =>
    have hp : 0 < P i := hP i ▸ sPart_pos S _
    have hq : 0 < ∏ j ∈ I, P j := ih ▸ sPart_pos S _
    rw [prod_insert hi, sPart_mul S hp.ne' hq.ne', ih, hP]

/-- Any nonzero coordinate pays for the common denominator via its
own width. This includes the case where the nearest integer is zero. -/
theorem fullWeight_scaled (S : Finset Nat.Primes) (L : ℕ) (m a : d → ℕ) (x y : d → ℤ)
    (hx : x ≠ 0) (he : ∀ i, x i = m i * y i) (hm : ∀ i, sPart S (m i) = m i)
    (ha : ∀ i, 1 ≤ a i) (hb : ∀ i, L ≤ m i * a i) :
    (L:ℝ) * fullWeight S x ≤ ‖x‖ * ∏ i, max (a i:ℝ) ‖y i‖ := by
  obtain ⟨k,hk⟩ : ∃ k, x k ≠ 0 := by
    by_contra! hz
    exact hx (funext hz)
  have hy : y k ≠ 0 := by
    intro h
    exact hk (by rw [he, h, mul_zero])
  have hz (i : d) : freeWeight S (x i) ≤ max 1 ‖y i‖ := by
    rw [he]
    exact supported_weight S (hm i) _
  have hK : (L:ℝ) * freeWeight S (x k) ≤ ‖x‖ * max (a k:ℝ) ‖y k‖ := by
    calc
      _ ≤ (m k:ℝ) * a k * max 1 ‖y k‖ := mul_le_mul (by exact_mod_cast hb k) (hz k)
        (zero_le_one.trans (freeWeight_one _ _)) (by positivity)
      _ = ‖x k‖ * a k := by
        rw [max_eq_right (int_one_norm hy), he, norm_mul, Int.norm_natCast, mul_right_comm]
      _ ≤ _ := mul_le_mul (norm_le_pi_norm x k) (le_max_left _ _) (by positivity) (norm_nonneg _)
  unfold fullWeight
  rw [← mul_prod_erase univ _ (mem_univ k),
    ← mul_prod_erase univ (fun i => max (a i:ℝ) ‖y i‖) (mem_univ k), ← mul_assoc, ← mul_assoc]
  apply mul_le_mul hK _ (prod_nonneg (fun _ _ => zero_le_one.trans (freeWeight_one _ _)))
    (by positivity)
  exact prod_le_prod₀ (fun _ _ => zero_le_one.trans (freeWeight_one _ _))
    (fun i _ => (hz i).trans (max_le_max (by exact_mod_cast ha i) le_rfl))

variable {ι : Type} [Fintype ι]

/-- Clear the denominators simultaneously, with the signed nearest
integer in the distinguished slot. The multipliers satisfy Mᵢ Pᵢ = L. -/
noncomputable def scaledVector (D L : ℕ) (M : ι → ℕ) (h : ι → ℤ) (φ : ι → ℝ) :
    Option ι → ℤ :=
  fun o => o.elim ((L:ℤ) * -round (D * freq h φ)) (fun i => ((D * M i : ℕ):ℤ) * h i)

/-- The original frequency is nonzero, so the cleared vector is nonzero. -/
theorem scaledVector_ne {D L : ℕ} (hd : 0 < D) {M : ι → ℕ} (hm : ∀ i, 0 < M i)
    {h : ι → ℤ} (hh : h ≠ 0) (φ : ι → ℝ) : scaledVector D L M h φ ≠ 0 := by
  intro hz
  apply hh
  ext i
  exact (mul_eq_zero.mp (show ((D * M i : ℕ):ℤ) * h i = 0 from congrFun hz (some i))).resolve_left
    (Int.natCast_ne_zero.mpr (mul_pos hd (hm i)).ne')

/-- The exceptional real form is exactly L times the distance. -/
theorem scaledVector_freq (D L : ℕ) {M P : ι → ℕ} (hp : ∀ i, 0 < P i)
    (he : ∀ i, M i * P i = L) (h : ι → ℤ) (α : ι → ℝ) :
    |freq (scaledVector D L M h (fun i => α i / P i)) (fun o => o.elim 1 α)| =
      L * distZ (D * freq h (fun i => α i / P i)) := by
  rw [distZ, ← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) L), ← abs_mul, freq, Fintype.sum_option]
  simp only [scaledVector, Option.elim_none, Option.elim_some, Int.cast_mul, Int.cast_neg,
    Int.cast_natCast, Nat.cast_mul, mul_one]
  apply congrArg abs
  rw [mul_sub, sub_eq_neg_add, mul_neg]
  congr 1
  rw [freq, mul_sum, mul_sum]
  refine sum_congr rfl ?_
  intro i _
  rw [← he i, Nat.cast_mul]
  have hi := hp i
  field_simp

/-- Adding the signed nearest integer does not enlarge the weighted
bound, regardless of whether this integer vanishes. -/
theorem scaledVector_weight [DecidableEq ι] (S : Finset Nat.Primes) {D L : ℕ}
    (hD : sPart S D = D) (hL : sPart S L = L) {M P : ι → ℕ}
    (hM : ∀ i, sPart S (M i) = M i) (hp : ∀ i, 0 < P i) (he : ∀ i, M i * P i = L)
    (h : ι → ℤ) (φ : ι → ℝ) (hx : scaledVector D L M h φ ≠ 0) :
    (L:ℝ) * fullWeight S (scaledVector D L M h φ) ≤
      ‖scaledVector D L M h φ‖ * ∏ i, max (P i:ℝ) ‖h i‖ := by
  let m : Option ι → ℕ := fun o => o.elim L (fun i => D * M i)
  let a : Option ι → ℕ := fun o => o.elim 1 P
  let y : Option ι → ℤ := fun o => o.elim (-round (D * freq h φ)) h
  have hd : 0 < D := hD ▸ sPart_pos S _
  have hm (o) : sPart S (m o) = m o := by
    cases o with
    | none => exact hL
    | some i =>
      have hi : 0 < M i := hM i ▸ sPart_pos S _
      change sPart S (D * M i) = _
      rw [sPart_mul S hd.ne' hi.ne', hD, hM]
      rfl
  have ha (o) : 1 ≤ a o := by
    cases o with
    | none => exact le_rfl
    | some i => exact hp i
  have hb (o) : L ≤ m o * a o := by
    cases o with
    | none => exact (mul_one L).symm.le
    | some i =>
      change L ≤ D * M i * P i
      rw [mul_assoc, he]
      exact le_mul_of_one_le_left (Nat.zero_le _) hd
  by_cases hz : round (D * freq h φ) = 0
  · have hw := fullWeight_scaled S L m a _ y hx (by intro o; cases o <;> rfl) hm ha hb
    simpa only [Fintype.prod_option, y, a, Option.elim_none, Option.elim_some, hz, neg_zero,
      norm_zero, Nat.cast_one, max_eq_left zero_le_one, one_mul] using hw
  · rw [fullWeight, Fintype.prod_option, ← mul_assoc]
    have ht : (L:ℝ) * freeWeight S (scaledVector D L M h φ none) ≤ ‖scaledVector D L M h φ‖ := by
      refine le_trans ?_ (norm_le_pi_norm _ none)
      change (L:ℝ) * freeWeight S ((L:ℤ) * -round (D * freq h φ)) ≤ ‖(L:ℤ) * -round (D * freq h φ)‖
      rw [norm_mul, Int.norm_natCast]
      exact mul_le_mul_of_nonneg_left ((supported_weight S hL _).trans_eq
        (max_eq_right (int_one_norm (neg_ne_zero.mpr hz)))) (Nat.cast_nonneg _)
    refine mul_le_mul ht ?_ (prod_nonneg (fun _ _ => zero_le_one.trans (freeWeight_one _ _)))
      (norm_nonneg _)
    apply prod_le_prod₀ (fun _ _ => zero_le_one.trans (freeWeight_one _ _))
    intro i _
    exact (supported_weight S (hm (some i)) (h i)).trans
      (max_le_max (by exact_mod_cast hp i) le_rfl)

/-- The common product is at most Xᵈ. The two additional powers of X
come from the progression modulus and the frequency cutoff. -/
theorem scaledVector_norm {X D L : ℕ} (hd : 0 < D) (hD : D ≤ X)
    (hL : L ≤ X ^ Fintype.card ι) {M P : ι → ℕ}
    (hp : ∀ i, 0 < P i) (he : ∀ i, M i * P i = L)
    {h : ι → ℤ} (hh : h ≠ 0) (hb : ‖h‖ ≤ X) (α : ι → ℝ) :
    ‖scaledVector D L M h (fun i => α i / P i)‖ ≤
      (1 + ∑ i, |α i|) * (X:ℝ)^(Fintype.card ι + 2) := by
  let φ := fun i => α i / P i
  have hn : ‖scaledVector D L M h φ‖ ≤ (L:ℝ) * ‖dualVector D h φ‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro o
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ o) (Nat.cast_nonneg L))
    cases o with
    | none => simp [scaledVector, dualVector, norm_mul]
    | some i =>
      simp only [scaledVector, dualVector, Option.elim_some, norm_mul, Int.norm_natCast,
        Nat.cast_mul]
      rw [← mul_assoc, mul_comm (D:ℝ) (M i:ℝ)]
      have hi : M i ≤ L := (le_mul_of_one_le_right (Nat.zero_le _) (hp i)).trans_eq (he i)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (Nat.cast_nonneg _)) (norm_nonneg _)
  have hs : ∑ i, |φ i| ≤ ∑ i, |α i| := by
    apply sum_le_sum
    intro i _
    have hi : 1 ≤ (P i:ℝ) := by exact_mod_cast hp i
    have ha : |(P i:ℝ)| = P i := abs_of_nonneg (Nat.cast_nonneg _)
    change |α i / (P i:ℝ)| ≤ |α i|
    rw [abs_div, ha]
    exact div_le_self (abs_nonneg _) hi
  calc
    _ ≤ (L:ℝ) * ((1 + ∑ i, |φ i|) * (D * ‖h‖)) :=
      hn.trans (mul_le_mul_of_nonneg_left (dualVector_norm hd hh φ) (Nat.cast_nonneg _))
    _ ≤ (X:ℝ)^Fintype.card ι * ((1 + ∑ i, |α i|) * (X * (X:ℝ))) := by
      have hl : (L:ℝ) ≤ (X:ℝ)^Fintype.card ι := by exact_mod_cast hL
      have hx : (D:ℝ) ≤ (X:ℝ) := by exact_mod_cast hD
      gcongr
    _ = _ := by rw [pow_add, sq]; ring

/-- A negative power of the cleared height gives the prescribed
power of X upon reducing its exponent by the polynomial degree. -/
theorem scaled_height_power {B X Y η : ℝ} {n : ℕ} (hn : 0 < n)
    (hb : 0 < B) (hx : 0 < X) (hy : 0 < Y) (h : Y ≤ B * X ^ n) (hη : 0 < η) :
    B^(-(η/n)) * X^(-η) ≤ Y^(-(η/n)) := by
  refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow_of_nonpos hy h (by
    exact neg_nonpos.mpr (by positivity)))
  rw [Real.mul_rpow hb.le (by positivity), ← Real.rpow_natCast_mul hx.le]
  have he : (n:ℝ) * (-(η/n)) = -η := by field_simp
  rw [he]

variable [DecidableEq ι]

/-- Weighted dual estimate for simultaneous supported denominators.
The constant depends only on the period tuple, the set of primes and
the exponent. The cutoff may be one. -/
theorem scaled_dual (H : CoordinateSubspace) (S : Finset Nat.Primes) {α : ι → ℝ}
    (hF : ∀ i, (α i:ℂ) ∈ curvePeriodField)
    (hα : LinearIndependent ℚ (fun i : Option ι => i.elim 1 α)) {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ X D : ℕ, D ≤ X → sPart S D = D →
      ∀ P : ι → ℕ, (∀ i, P i ≤ X) → (∀ i, sPart S (P i) = P i) →
      ∀ h : ι → ℤ, h ≠ 0 → ‖h‖ ≤ X →
        c * (X:ℝ)^(-η) ≤ (∏ i, max (P i:ℝ) ‖h i‖) *
          distZ (D * freq h (fun i => α i / P i)) := by
  let β : Option ι → ℝ := fun i => i.elim 1 α
  have hf (i : Option ι) : (β i : ℂ) ∈ curvePeriodField := by
    cases i with
    | none => simp [β]
    | some i => exact hF i
  let n := Fintype.card ι + 2
  let B := 1 + ∑ i, |α i|
  let δ := η / n
  have hn : 0 < n := by unfold n; omega
  have hB : 0 < B := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => abs_nonneg _)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨c,hc,he⟩ := full_dual_by_card H S δ hδ _ (Option ι) le_rfl β hf hα
  refine ⟨c * B^(-δ),by positivity,?_⟩
  intro X D hX hD P hpx hP h hh hb
  let L := ∏ i, P i
  let M := fun i => ∏ j ∈ univ.erase i, P j
  let φ := fun i => α i / P i
  let x := scaledVector D L M h φ
  have hd : 0 < D := hD ▸ sPart_pos S _
  have hp (i) : 0 < P i := hP i ▸ sPart_pos S _
  have hL : sPart S L = L := supported_prod S hP _
  have hM (i) : sPart S (M i) = M i := supported_prod S hP _
  have hm (i) : 0 < M i := hM i ▸ sPart_pos S _
  have hmp (i) : M i * P i = L := prod_erase_mul univ P (mem_univ i)
  have hl : L ≤ X ^ Fintype.card ι := by
    simpa only [card_univ] using prod_le_pow_card univ P X (fun i _ => hpx i)
  have hxp : 0 < (X:ℝ) := by exact_mod_cast hd.trans_le hX
  have hx : x ≠ 0 := scaledVector_ne hd hm hh φ
  have ht : ‖x‖ ≤ B * (X:ℝ)^n := scaledVector_norm hd hX hl hp hmp hh hb α
  have hpow := scaled_height_power hn hB hxp (norm_pos_iff.mpr hx) ht hη
  have hw := scaledVector_weight S hD hL hM hp hmp h φ hx
  have hr : |freq x β| = L * distZ (D * freq h φ) := scaledVector_freq D L hp hmp h α
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx)
  calc
    _ = c * ((B^(-δ) * (X:ℝ)^(-η)) * ‖x‖) := by ring
    _ ≤ c * (‖x‖^(-δ) * ‖x‖) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)) hc.le
    _ ≤ |freq x β| * fullWeight S x := he x hx
    _ = (L * fullWeight S x) * distZ (D * freq h φ) := by rw [hr]; ring
    _ ≤ (‖x‖ * ∏ i, max (P i:ℝ) ‖h i‖) * distZ (D * freq h φ) :=
      mul_le_mul_of_nonneg_right hw (distZ_bounds _).1
    _ = _ := by unfold φ; ring

end OddZeta.Asym

#lint+ docBlameThm

