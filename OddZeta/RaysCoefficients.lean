module

import Batteries.Tactic.Lint
public import OddZeta.LogTwo
public import OddZeta.Equidistribution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases

/-! # OddZeta.RaysCoefficients · v0.3.1

Nonvanishing in Proposition `prop:rays` of §4.3. We use A ≥ 1 and B = A + 1,
k = s − 3 and e ≥ 0. The algebraic argument extends the conjugate-product
proof in OddZeta.LogTwo to consecutive integers of either parity.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Asym.Ray

open Finset Polynomial

variable {ι : Type} [Fintype ι]

/-- Zero exponents can be grouped even when subset sums collide. One odd term
and even weights elsewhere ensure a nonzero constant. -/
theorem with_zero (z : ι → AlgNumbers) (w : ι → ℤ)
    (hs : ∀ σ : Gamma, ∃ e : Equiv.Perm ι, (∀ i, σ (z i) = z (e i)) ∧ ∀ i, w i = w (e i))
    (j : ι) (hj : z j = 0) (hw : Odd (w j)) (he : ∀ i, i ≠ j → 2 ∣ w i) :
    ∑ i, (w i:ℂ) * Complex.exp (z i) ≠ 0 := by
  classical
  let U := {i : ι // z i = 0}
  let V := {i : ι // ¬ z i = 0}
  let j' : U := ⟨j,hj⟩
  let A := ∑ i : U, w i.val
  have ha : A ≠ 0 := by
    intro ha
    have h2 : (2:ℤ) ∣ ∑ i ∈ univ.erase j', w i.val := by
      apply Finset.dvd_sum
      intro i hi
      exact he i.val (fun e => (mem_erase.mp hi).1 (Subtype.ext e))
    have hh := univ.add_sum_erase (fun i : U => w i.val) (mem_univ j')
    rw [show (∑ i : U, w i.val) = 0 from ha] at hh
    rw [eq_neg_of_add_eq_zero_right hh] at h2
    exact Int.not_even_iff_odd.mpr hw (even_iff_two_dvd.mpr (dvd_neg.mp h2))
  have hv : ∀ σ : Gamma, ∃ e : Equiv.Perm V,
      (∀ i, σ (z i.val) = z (e i).val) ∧ ∀ i, w i.val = w (e i).val := by
    intro σ
    obtain ⟨e,hz,hc⟩ := hs σ
    have hp (i : ι) : (¬ z i = 0) ↔ ¬ z (e i) = 0 := by
      rw [← hz i, map_eq_zero_iff _ σ.injective]
    exact ⟨e.subtypeEquiv hp,fun i => hz i.val,fun i => hc i.val⟩
  have h0 : (∑ i : U, (w i.val:ℂ) * Complex.exp (z i.val)) = (A:ℂ) := by
    rw [show A = ∑ i : U, w i.val from rfl, Int.cast_sum]
    apply sum_congr rfl
    intro i _
    simp [i.property]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => z i = 0)
    (fun i => (w i:ℂ) * Complex.exp (z i)), h0]
  exact LogTwo.weighted_ne (fun i : V => z i.val) (fun i => w i.val) (fun i => i.property) hv ha

/-- The empty subset contributes an odd weight. Every nonempty subset has
an even weight, including any additional subsets with exponent zero. -/
theorem conjugate_product (x : ι → AlgNumbers)
    (h : ∀ σ : Gamma, ∃ e : Equiv.Perm ι, ∀ i, σ (x i) = x (e i))
    {c d : ℤ} (hc : Odd c) (hd : Even d) :
    (∏ i, ((d:ℂ) * Complex.exp (x i) + (c:ℂ))) ≠ 0 := by
  classical
  let z := fun t : Finset ι => ∑ i ∈ t, x i
  let w := fun t : Finset ι => d^t.card * c^(Fintype.card ι - t.card)
  have hs : ∀ σ : Gamma, ∃ e : Equiv.Perm (Finset ι),
      (∀ t, σ (z t) = z (e t)) ∧ ∀ t, w t = w (e t) := by
    intro σ
    obtain ⟨e,he⟩ := h σ
    refine ⟨e.finsetCongr, ?_, ?_⟩
    · intro t
      simp [z, Equiv.finsetCongr_apply, sum_map, he]
    · intro t
      simp [w, Equiv.finsetCongr_apply]
  have h0 : ∑ t, (w t:ℂ) * Complex.exp (z t) ≠ 0 := by
    refine with_zero z w hs ∅ (by simp [z]) (by simpa [w] using
      (hc.pow : Odd (c ^ Fintype.card ι))) ?_
    intro t ht
    exact dvd_mul_of_dvd_left ((even_iff_two_dvd.mp hd).trans
      (dvd_pow_self _ (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr ht)))) _
  rw [Fintype.prod_add]
  convert h0 using 2
  rename_i t ht
  unfold w z
  rw [prod_mul_distrib, prod_const, prod_const, card_compl]
  have hs' : (↑(∑ i ∈ t, x i) : ℂ) = ∑ i ∈ t, (x i:ℂ) := by simp
  rw [hs', Complex.exp_sum]
  push_cast
  ring

/-- An algebraic exponent cannot solve a linear exponential relation with
an odd integer constant and an even integer multiplier. -/
theorem exp_linear_ne (a : AlgNumbers) {c d : ℤ} (hc : Odd c) (hd : Even d) :
    (d:ℂ) * Complex.exp a + (c:ℂ) ≠ 0 := by
  classical
  let F := (minpoly ℚ a).aroots AlgNumbers
  let U := F.toFinset
  have h0 : minpoly ℚ a ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral _)
  have hm (z : AlgNumbers) : z ∈ U ↔ aeval z (minpoly ℚ a) = 0 := by
    rw [show U = F.toFinset from rfl, Multiset.mem_toFinset]
    exact mem_aroots.trans (and_iff_right h0)
  have ha : a ∈ U := (hm a).mpr (minpoly.aeval _ _)
  have he (σ : Gamma) : ∃ e : Equiv.Perm U, ∀ i : U, σ i.val = (e i).val := by
    have hv (x : AlgNumbers) : x ∈ U ↔ σ x ∈ U := by
      rw [hm, hm, aeval_algEquiv, AlgHom.comp_apply]
      exact (map_eq_zero_iff _ σ.injective).symm
    exact ⟨σ.toEquiv.subtypeEquiv hv, fun _ => rfl⟩
  have hh := conjugate_product (fun i : U => i.val) he hc hd
  intro hx
  exact hh (Finset.prod_eq_zero (mem_univ (⟨a,ha⟩ : U)) hx)

/-- The logarithm of the consecutive ratio is transcendental.
Negating the exponent exchanges the two possible parity patterns. -/
theorem log_ratio_transcendental {A : ℕ} (hA : 0 < A) :
    Transcendental ℚ (Real.log (((A:ℝ)+1) / A)) := by
  let t := Real.log (((A:ℝ)+1) / A)
  intro h
  have hc : IsAlgebraic ℚ (t:ℂ) := by
    obtain ⟨p,hp,he⟩ := h
    refine ⟨p,hp,?_⟩
    change aeval ((IsScalarTower.toAlgHom ℚ ℝ ℂ) t) p = 0
    rw [aeval_algHom, AlgHom.comp_apply, show aeval t p = 0 from he, map_zero]
  let a : AlgNumbers := ⟨(t:ℂ), mem_algebraicClosure_iff.mpr hc⟩
  have hx : Complex.exp a = ((A:ℂ)+1) / A := by
    change Complex.exp (t:ℂ) = _
    rw [← Complex.ofReal_exp, show Real.exp t = _ from Real.exp_log (by positivity)]
    push_cast
    rfl
  have hn : (A:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hA.ne'
  have hp : (A:ℂ)+1 ≠ 0 := by exact_mod_cast (by omega : A + 1 ≠ 0)
  rcases Nat.even_or_odd A with he | ho
  · have he' : Even (A:ℤ) := he.natCast
    apply exp_linear_ne a (odd_add_one.mpr he').neg he'
    rw [hx]
    push_cast
    field_simp
    ring
  · have ho' : Odd (A:ℤ) := ho.natCast
    apply exp_linear_ne (-a) ho'.neg ho'.add_one
    change (↑((A:ℤ)+1):ℂ) * Complex.exp (-(a:ℂ)) + ↑(-(A:ℤ)) = 0
    rw [Complex.exp_neg, hx, inv_div]
    push_cast
    field_simp
    ring

/-- Center for the ray with B = A + 1. -/
def point (A : ℕ) : ℝ := 4 * Real.log (((A:ℝ)+1) / A)

/-- Unconditional transcendence of the ray center. -/
theorem point_transcendental {A : ℕ} (hA : 0 < A) :
    Transcendental ℚ (point A) := by
  simpa [point] using scaled_power (log_ratio_transcendental hA)
    (by decide : (4:ℚ) ≠ 0) (by decide : 0 < 1)

/-! ## Arithmetic of the normalized reciprocal derivatives -/

/-- Rationals admitting an odd denominator. No reduced-fraction convention is needed. -/
def localTwo : Subring ℚ where
  carrier := {x | ∃ d n : ℤ, Odd d ∧ x * d = n}
  one_mem' := ⟨1,1,odd_one,by simp⟩
  zero_mem' := ⟨1,0,odd_one,by simp⟩
  add_mem' := by
    rintro x y ⟨d,n,hd,hx⟩ ⟨f,m,hf,hy⟩
    refine ⟨d*f,n*f+m*d,hd.mul hf,?_⟩
    push_cast
    rw [← hx, ← hy]
    ring
  mul_mem' := by
    rintro x y ⟨d,n,hd,hx⟩ ⟨f,m,hf,hy⟩
    refine ⟨d*f,n*m,hd.mul hf,?_⟩
    push_cast
    rw [← hx, ← hy]
    ring
  neg_mem' := by
    rintro x ⟨d,n,hd,hx⟩
    exact ⟨d,-n,hd, by rw [neg_mul, hx, Int.cast_neg]⟩

/-- A rational congruent to one modulo two in this ring cannot vanish. -/
theorem odd_ne {x : ℚ} (hx : x ∈ localTwo) : 1 + 2*x ≠ 0 := by
  obtain ⟨d,n,hd,he⟩ := hx
  intro h
  have hq : (d:ℚ) + 2*n = 0 := by rw [← he, ← mul_assoc]; linarith [congrArg (· * (d:ℚ)) h]
  have hi : d + 2*n = 0 := by exact_mod_cast hq
  obtain ⟨z,hz⟩ := hd
  omega

/-- The geometric ratio after removing the constant term of the reciprocal. -/
def ratio (A : ℕ) : ℚ := A^4 / (((A:ℚ)+1)^4 - A^4)

/-- The fourth-power difference is odd for every pair of consecutive integers. -/
theorem ratio_mem (A : ℕ) : ratio A ∈ localTwo := by
  have hd : Odd (((A:ℤ)+1)^4 - (A:ℤ)^4) := by
    refine ⟨2*(A:ℤ)^3 + 3*A^2 + 2*A, ?_⟩
    ring
  have hne : ((A:ℚ)+1)^4 - (A:ℚ)^4 ≠ 0 :=
    sub_ne_zero.mpr (pow_lt_pow_left₀ (by linarith : (A:ℚ) < A+1)
      (by positivity) (by decide : 4 ≠ 0)).ne'
  refine ⟨_,(A:ℤ)^4,hd,?_⟩
  push_cast
  exact div_mul_cancel₀ _ hne

/-- Normalized shifted derivatives of w, with the common value w removed.
The recurrence comes from differentiating the product with the denominator. -/
def entry (y e : ℚ) : ℕ → ℚ
  | 0 => 1
  | 1 => -e - y
  | 2 => e^2 + y * (1 - 2 * entry y e 1)
  | 3 => -e^3 + y * (-1 + 3 * entry y e 1 - 3 * entry y e 2)
  | _ + 4 => e^4 + y * (1 - 4 * entry y e 1 + 6 * entry y e 2 - 4 * entry y e 3)

/-- The three shifted derivatives used in the parity argument are integral at two. -/
theorem entry_mem (A e i : ℕ) (hi : i ≤ 3) : entry (ratio A) e i ∈ localTwo := by
  interval_cases i <;> simp only [entry] <;>
    repeat' first
      | exact ratio_mem _ | exact natCast_mem _ _ | apply add_mem | apply sub_mem | apply mul_mem
      | apply neg_mem

/-- The product AB appearing in the cumulants. -/
def prodAB (A : ℕ) : ℚ := (A:ℚ) * (A + 1)

/-- Twice the midpoint h, written with integral coefficients. -/
def twiceH (A : ℕ) : ℚ := 2*(A:ℚ) + 1

/-- The value of L'(D_e)w divided by w at the center. -/
def residue (A e : ℕ) : ℚ :=
  (4*prodAB A + 1) + 18*twiceH A*(2*prodAB A+1)*entry (ratio A) e 1 +
    6*(22*prodAB A+7)*entry (ratio A) e 2 + 24*twiceH A*entry (ratio A) e 3

/-- The ratio in the next-to-leading coefficient is one plus twice a
rational with odd denominator. This works also when the delay is zero. -/
theorem residue_ne (A e : ℕ) : residue A e ≠ 0 := by
  let x := 2*prodAB A + 9*twiceH A*(2*prodAB A+1)*entry (ratio A) e 1 +
    3*(22*prodAB A+7)*entry (ratio A) e 2 + 12*twiceH A*entry (ratio A) e 3
  rw [show residue A e = 1 + 2*x by unfold residue x; ring]
  apply odd_ne
  unfold x prodAB twiceH
  repeat' first
    | exact entry_mem _ _ _ (by decide) | exact natCast_mem _ _
    | apply add_mem | apply mul_mem

/-- The reciprocal is nonzero, as is its rational value after substitution. -/
theorem weight_pos (A : ℕ) : 0 < 1 + ratio A := by
  have hd : 0 < ((A:ℚ)+1)^4 - (A:ℚ)^4 :=
    sub_pos.mpr (pow_lt_pow_left₀ (by linarith : (A:ℚ) < A+1)
      (by positivity) (by decide : 4 ≠ 0))
  unfold ratio
  positivity

/-! ## Rational polynomials in the ray center -/

/-- Polynomial for the ith derivative of the shifted test function (i ≤ 4). -/
def shiftedPoly (A e k i : ℕ) : ℚ[X] :=
  ∑ j ∈ range (i+1), C ((i.choose j : ℚ) * (k.descFactorial j : ℚ) *
    ((1 + ratio A) * entry (ratio A) e (i-j))) * X^(k-j)

/-- Only j = 1 contributes to the coefficient of X^(k−1). For k = 1 the
potential collisions from truncated subtraction have zero falling factorial. -/
theorem shifted_coeff (A e : ℕ) {k i : ℕ} (hk : 0 < k) (hi : 0 < i) :
    (shiftedPoly A e k i).coeff (k-1) =
      i * (k:ℚ) * ((1 + ratio A) * entry (ratio A) e (i-1)) := by
  rw [shiftedPoly, finsetSum_coeff, sum_eq_single_of_mem 1 (mem_range.mpr (by omega))]
  · rw [coeff_C_mul_X_pow, ite_eq_left rfl, Nat.descFactorial_one, Nat.choose_one_right]
  intro j _ hj
  rw [coeff_C_mul_X_pow]
  by_cases h : k < j
  · simp [Nat.descFactorial_of_lt h]
  exact ite_eq_right (by omega)

/-- Numerator of the inverse-linear coefficient in Proposition `prop:rays`. -/
def numerator (A e k : ℕ) : ℚ[X] :=
  C (4*prodAB A + 1) * shiftedPoly A e k 1 +
  C (9*twiceH A*(2*prodAB A + 1)) * shiftedPoly A e k 2 +
  C (2*(22*prodAB A + 7)) * shiftedPoly A e k 3 +
  C (6*twiceH A) * shiftedPoly A e k 4

/-- Extraction of the specified rational coefficient in the numerator. -/
theorem numerator_coeff (A e : ℕ) {k : ℕ} (hk : 0 < k) :
    (numerator A e k).coeff (k-1) = k * (1 + ratio A) * residue A e := by
  simp only [numerator, coeff_add, coeff_C_mul, shifted_coeff A e hk (by decide : 0 < 1),
    shifted_coeff A e hk (by decide : 0 < 2), shifted_coeff A e hk (by decide : 0 < 3),
    shifted_coeff A e hk (by decide : 0 < 4), residue]
  norm_num [show entry (ratio A) e 0 = 1 from by rw [entry]]
  ring

/-- The polynomial does not vanish, for all integral delays and every k ≥ 1. -/
theorem numerator_ne (A e : ℕ) {k : ℕ} (hk : 0 < k) : numerator A e k ≠ 0 := by
  intro h
  have hc := numerator_coeff A e hk
  rw [h, coeff_zero] at hc
  exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hk.ne') (weight_pos A).ne')
    (residue_ne A e) hc.symm

/-- Nonvanishing survives evaluation at the actual logarithmic center. -/
theorem eval_numerator_ne {A k : ℕ} (hA : 0 < A) (hk : 0 < k) (e : ℕ) :
    aeval (point A) (numerator A e k) ≠ 0 :=
  fun he => point_transcendental hA ⟨_,numerator_ne A e hk,he⟩

/-! ## Identifying the polynomial with the analytic derivatives -/

open Filter Real
open scoped Topology

/-- Positive center for every admissible starting ratio. -/
theorem point_pos {A : ℕ} (hA : 0 < A) : 0 < point A := by
  unfold point
  exact mul_pos (by norm_num) (log_pos ((one_lt_div (by positivity : (0:ℝ) < A)).mpr
    (by linarith)))

/-- Exact substitution of the exponential of the center. -/
theorem exp_point {A : ℕ} (hA : 0 < A) :
    exp (-point A) = (A:ℝ)^4 / ((A:ℝ)+1)^4 := by
  rw [point, exp_neg, show (4:ℝ) = (↑(4:ℕ) : ℝ) by norm_num,
    exp_nat_mul, exp_log (by positivity), div_pow, inv_div]

/-- At the center, w exp(−t) equals w−1. -/
theorem ratio_exp {A : ℕ} (hA : 0 < A) :
    (1 + (ratio A:ℝ)) * exp (-point A) = (ratio A:ℝ) := by
  have hd : ((A:ℝ)+1)^4 - (A:ℝ)^4 ≠ 0 :=
    sub_ne_zero.mpr (pow_lt_pow_left₀ (by linarith : (A:ℝ) < A+1)
      (by positivity) (by decide : 4 ≠ 0)).ne'
  rw [exp_point hA, ratio]
  push_cast
  field_simp
  ring

/-- The function whose jth derivative at the center is D_e^j g. -/
def test (A e k : ℕ) (x : ℝ) : ℝ := exp (-(e:ℝ) * (x - point A)) * g k x

/-- Derivatives of the shifted test function at the ray center. -/
def shiftedJet (A e k i : ℕ) : ℝ := iteratedDeriv i (test A e k) (point A)

/-- Smoothness of the shifted function near the center. -/
theorem smooth {A : ℕ} (hA : 0 < A) (e k n : ℕ) :
    ContDiffAt ℝ n (test A e k) (point A) := by
  have hg : ContDiffAt ℝ n (g k) (point A) :=
    (((g_smooth k).of_le le_top) (point A) (point_pos hA)).contDiffAt
      (isOpen_Ioi.mem_nhds (point_pos hA))
  exact ContDiffAt.mul (by fun_prop : ContDiffAt ℝ n
    (fun x => exp (-(e:ℝ) * (x - point A))) (point A)) hg

/-- Multiplying the denominator by w(t_B) makes its constant term one. -/
def scaledDen (A : ℕ) (x : ℝ) : ℝ := (1 + (ratio A:ℝ)) * den x

/-- All derivatives of the scaled denominator at the center. -/
theorem scaledDen_iter {A : ℕ} (hA : 0 < A) (i : ℕ) :
    iteratedDeriv i (scaledDen A) (point A) =
      if i = 0 then (1:ℝ) else -(-1)^i * (ratio A:ℝ) := by
  by_cases hi : i = 0
  · subst i
    simp only [iteratedDeriv_zero, scaledDen, den, ite_true]
    rw [mul_sub, mul_one, ratio_exp hA]
    ring
  unfold scaledDen den
  rw [ite_eq_right hi, iteratedDeriv_const_mul_field,
    iteratedDeriv_const_sub (Nat.pos_of_ne_zero hi), iteratedDeriv_neg,
    show (fun x : ℝ => exp (-x)) = fun x => exp ((-1)*x)
      by funext x; rw [neg_one_mul], iteratedDeriv_exp_const_mul]
  simp only [neg_one_mul]
  rw [show ∀ x y z : ℝ, x * -(y*z) = -y * (x*z) by intros; ring, ratio_exp hA]

/-- The triangular recurrence for the shifted reciprocal follows by Leibniz's rule. -/
theorem jet_identity {A : ℕ} (hA : 0 < A) (e n : ℕ) :
    (∑ i ∈ range (n+1), (n.choose i : ℝ) *
      (if i = 0 then (1:ℝ) else -(-1)^i * (ratio A:ℝ)) * shiftedJet A e 0 (n-i)) =
        (1 + (ratio A:ℝ)) * (-(e:ℝ))^n := by
  have h : scaledDen A * test A e 0 =ᶠ[𝓝 (point A)]
      fun x => (1 + (ratio A:ℝ)) * (exp ((e:ℝ) * point A) * exp (-(e:ℝ)*x)) := by
    filter_upwards [isOpen_Ioi.eventually_mem (show point A ∈ Set.Ioi 0 from point_pos hA)]
      with x hx
    have hd := (denominator_pos hx).ne'
    rw [Pi.mul_apply, test, scaledDen, den, g, pow_zero, ← exp_add,
      show -(e:ℝ) * (x - point A) = e * point A + -(e:ℝ)*x by ring]
    field_simp
  have hd : ContDiffAt ℝ n (scaledDen A) (point A) := by unfold scaledDen den; fun_prop
  have he := h.iteratedDeriv_eq n
  rw [iteratedDeriv_mul hd (smooth hA e 0 n), iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul] at he
  simp only [scaledDen_iter hA, neg_mul, exp_neg] at he
  simp only [shiftedJet, neg_mul]
  rw [he]
  field_simp

/-- The rational table gives the actual derivatives of the shifted reciprocal. -/
theorem jet_zero {A : ℕ} (hA : 0 < A) (e i : ℕ) (hi : i ≤ 4) :
    shiftedJet A e 0 i = (((1 + ratio A) * entry (ratio A) e i : ℚ) : ℝ) := by
  have h0 := jet_identity hA e 0
  have h1 := jet_identity hA e 1
  have h2 := jet_identity hA e 2
  have h3 := jet_identity hA e 3
  have h4 := jet_identity hA e 4
  norm_num [sum_range_succ, Nat.choose] at h0 h1 h2 h3 h4
  rw [h0] at h1 h2 h3 h4
  have j1 := eq_sub_of_add_eq h1
  rw [j1] at h2 h3 h4
  rw [add_assoc] at h2
  have j2 := eq_sub_of_add_eq h2
  rw [j2] at h3 h4
  rw [add_assoc, add_assoc] at h3
  have j3 := eq_sub_of_add_eq h3
  rw [j3] at h4
  rw [add_assoc, add_assoc, add_assoc] at h4
  have j4 := eq_sub_of_add_eq h4
  interval_cases i <;> norm_num [h0,j1,j2,j3,j4,entry] <;> ring

/-- Evaluation at the logarithmic center returns the analytic shifted jet. -/
theorem eval_shifted {A : ℕ} (hA : 0 < A) (e k i : ℕ) (hi : i ≤ 4) :
    aeval (point A) (shiftedPoly A e k i) = shiftedJet A e k i := by
  have h : test A e k = (fun x : ℝ => x^k) * test A e 0 := by
    funext x
    simp only [test, g, Pi.mul_apply, pow_zero]
    ring
  have hp : ContDiffAt ℝ i (fun x : ℝ => x^k) (point A) := by fun_prop
  rw [shiftedPoly, map_sum, shiftedJet, h, iteratedDeriv_mul hp (smooth hA e 0 i)]
  refine sum_congr rfl ?_
  intro j _
  have ha (q : ℚ) : algebraMap ℚ ℝ q = (q:ℝ) := rfl
  rw [map_mul, aeval_C, ha, map_pow, aeval_X, iteratedDeriv_pow,
    show iteratedDeriv (i-j) (test A e 0) (point A) = shiftedJet A e 0 (i-j) from rfl,
    jet_zero hA e _ (by omega)]
  push_cast
  ring

/-- The analytic inverse-linear coefficient of the shifted ray. -/
def rho (A e k : ℕ) : ℝ :=
  let P := (A:ℝ) * (A+1)
  let h := (A:ℝ) + 1/2
  ((4*P+1)*shiftedJet A e k 1 + 18*h*(2*P+1)*shiftedJet A e k 2 +
    2*(22*P+7)*shiftedJet A e k 3 + 12*h*shiftedJet A e k 4) /
    (6*P^2*(k+2).factorial)

/-- The normalized analytic coefficient is a rational polynomial in t_B. -/
theorem rho_eq {A : ℕ} (hA : 0 < A) (e k : ℕ) :
    rho A e k = aeval (point A) (numerator A e k) /
      (6*((A:ℝ) * (A+1))^2*(k+2).factorial) := by
  have ha (q : ℚ) : algebraMap ℚ ℝ q = (q:ℝ) := rfl
  simp only [rho, numerator, map_add, map_mul, aeval_C, ha, twiceH, prodAB,
    eval_shifted hA e k 1 (by decide), eval_shifted hA e k 2 (by decide),
    eval_shifted hA e k 3 (by decide), eval_shifted hA e k 4 (by decide)]
  push_cast
  ring

/-- For every admissible ray, every integral delay and every order s = k + 3 ≥ 4,
the actual coefficient defined by the shifted derivatives is nonzero. -/
theorem rho_ne {A k : ℕ} (hA : 0 < A) (hk : 0 < k) (e : ℕ) :
    rho A e k ≠ 0 := by
  rw [rho_eq hA]
  exact div_ne_zero (eval_numerator_ne hA hk e) (by positivity)

/-! ## Polynomial dependence on the delay -/

/-- The outer variable is the delay. The inner variable is the logarithmic center. -/
def delayJet (A k i : ℕ) : Polynomial (Polynomial ℚ) :=
  ∑ j ∈ range (i+1), C (C ((i.choose j:ℚ) * (-1)^j) * shiftedPoly A 0 k (i-j)) * X^j

/-- The delay degree does not exceed the order of differentiation. -/
theorem delayJet_degree (A k i : ℕ) : (delayJet A k i).natDegree ≤ i := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans
    (Nat.le_of_lt_succ (mem_range.mp hj)))

/-- The exponential shift has derivative of order j equal to (−e)^j at the center. -/
theorem exp_jet (t : ℝ) (e j : ℕ) :
    iteratedDeriv j (fun x => exp (-(e:ℝ) * (x-t))) t = (-(e:ℝ))^j := by
  rw [show (fun x => exp (-(e:ℝ) * (x-t))) =
      fun x => exp ((e:ℝ)*t) * exp (-(e:ℝ)*x) by
        funext x; rw [← exp_add]; congr 1; ring,
    iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul]
  simp only [neg_mul, exp_neg]
  field_simp

/-- The bivariate polynomial evaluates to the actual shifted derivative. -/
theorem delayJet_eval {A : ℕ} (hA : 0 < A) (e k i : ℕ) (hi : i ≤ 4) :
    aeval (point A) ((delayJet A k i).eval (C (e:ℚ))) = shiftedJet A e k i := by
  have h : test A e k = (fun x => exp (-(e:ℝ) * (x-point A))) * test A 0 k := by
    funext x
    simp [test]
  have hp : ContDiffAt ℝ i (fun x => exp (-(e:ℝ) * (x-point A))) (point A) := by fun_prop
  rw [delayJet, eval_finsetSum, map_sum, shiftedJet, h, iteratedDeriv_mul hp (smooth hA 0 k i)]
  refine sum_congr rfl ?_
  intro j _
  have ha (q : ℚ) : algebraMap ℚ ℝ q = (q:ℝ) := rfl
  rw [eval_mul, eval_C, eval_pow, eval_X, map_mul, map_mul, aeval_C, ha, map_pow, aeval_C,
    ha, eval_shifted hA 0 k _ (by omega), exp_jet]
  unfold shiftedJet
  push_cast
  rw [show -(e:ℝ) = (-1:ℝ) * e by ring, mul_pow]
  ring

/-- Analytic constant term for the shifted ray. -/
def lambda (A e k : ℕ) : ℝ :=
  let P := (A:ℝ) * (A+1)
  ((3*P+1)*shiftedJet A e k 1 + (2*(A:ℝ)+1)*shiftedJet A e k 2) /
    (P*(k+2).factorial)

/-- Rational bivariate polynomial for the constant term. -/
def delayLambda (A k : ℕ) : Polynomial (Polynomial ℚ) :=
  C (C (1/(prodAB A*(k+2).factorial))) *
    (C (C (3*prodAB A+1)) * delayJet A k 1 + C (C (twiceH A)) * delayJet A k 2)

/-- Rational bivariate polynomial for the inverse-linear term. -/
def delayRho (A k : ℕ) : Polynomial (Polynomial ℚ) :=
  C (C (1/(6*(prodAB A)^2*(k+2).factorial))) *
    (C (C (4*prodAB A + 1)) * delayJet A k 1 +
     C (C (9*twiceH A*(2*prodAB A + 1))) * delayJet A k 2 +
     C (C (2*(22*prodAB A + 7))) * delayJet A k 3 +
     C (C (6*twiceH A)) * delayJet A k 4)

/-- Both degree bounds hold in the polynomial ring over ℚ[X]. -/
theorem delay_degrees (A k : ℕ) :
    (delayLambda A k).natDegree ≤ 2 ∧ (delayRho A k).natDegree ≤ 4 := by
  unfold delayLambda delayRho
  have h (i d : ℕ) (hi : i ≤ d) (x : ℚ[X]) :
      (C x * delayJet A k i).natDegree ≤ d :=
    (natDegree_C_mul_le x _).trans ((delayJet_degree _ _ _).trans hi)
  constructor
  · refine (natDegree_C_mul_le _ _).trans ?_
    exact natDegree_add_le_of_degree_le (h 1 2 (by decide) _) (h 2 2 le_rfl _)
  · refine (natDegree_C_mul_le _ _).trans ?_
    exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le (h 1 4 (by decide) _) (h 2 4 (by decide) _))
      (h 3 4 (by decide) _)) (h 4 4 le_rfl _)

/-- Both polynomials evaluate to the corresponding analytic coefficients. -/
theorem delay_eval {A : ℕ} (hA : 0 < A) (e k : ℕ) :
    aeval (point A) ((delayLambda A k).eval (C (e:ℚ))) = lambda A e k ∧
    aeval (point A) ((delayRho A k).eval (C (e:ℚ))) = rho A e k := by
  have ha (q : ℚ) : algebraMap ℚ ℝ q = (q:ℝ) := rfl
  simp only [delayLambda, delayRho, eval_mul, eval_add, eval_C, map_add, map_mul, aeval_C,
    ha, twiceH, prodAB, rho, lambda,
    delayJet_eval hA e k 1 (by decide), delayJet_eval hA e k 2 (by decide),
    delayJet_eval hA e k 3 (by decide), delayJet_eval hA e k 4 (by decide)]
  push_cast
  exact ⟨by ring, by ring⟩

end OddZeta.Asym.Ray
end

#lint+ docBlameThm

