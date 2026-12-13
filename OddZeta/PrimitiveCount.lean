module

import Batteries.Tactic.Lint
public import OddZeta.Lattice
public import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.Subspace
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Tauto
public import OddZeta.BettiRows
public import Mathlib.NumberTheory.Divisors

/-! # OddZeta.PrimitiveCount · v0.2.0 -/

@[expose] public section

/-! ## Reduced residue pairs and affine parametrization (§8) -/

noncomputable section
namespace OddZeta.Curve.Plane

open Finset Matrix

/-- Both coordinates are units modulo the squarefree modulus. -/
def units (B : ℕ) (i : Z2) : Prop :=
  (i 0).natAbs.Coprime B ∧ (i 1).natAbs.Coprime B

/-- Representatives in the standard nonnegative range. -/
def classes (B : ℕ) : Finset (ℕ × ℕ) :=
  let s := (range B).filter fun n => B.Coprime n
  s ×ˢ s

/-- Number of admissible classes. -/
theorem classes_card (B : ℕ) : (classes B).card = B.totient ^ 2 := by
  simp [classes, Nat.totient_eq_card_coprime, pow_two]

/-- The two least nonnegative residues, in denominator-numerator order. -/
def residue (B : ℕ) (i : Z2) : ℕ × ℕ := ((i 0 % B).natAbs,(i 1 % B).natAbs)

/-- The residue criterion works for either sign and for the empty set of primes. -/
theorem residue_mem {B : ℕ} (hB : 0 < B) (i : Z2) :
    residue B i ∈ classes B ↔ units B i := by
  have hb : 0 < (B : ℤ) := by exact_mod_cast hB
  have hr (a : ℤ) : (a % B).natAbs < B := by
    rw [← Int.ofNat_lt, Int.natAbs_of_nonneg (Int.emod_nonneg a hb.ne')]
    exact Int.emod_lt_of_pos a hb
  have hg (a : ℤ) : B.Coprime (a % B).natAbs ↔ a.natAbs.Coprime B := by
    have hh := Int.gcd_emod a B
    rw [Int.gcd_def,Int.gcd_def,Int.natAbs_natCast] at hh
    rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, hh, Nat.coprime_iff_gcd_eq_one]
  simp [residue,classes,units,hr,hg]

/-- Embed a residue pair or any pair of natural numbers. -/
def pair (r : ℕ × ℕ) : Z2 := ![(r.1 : ℤ), (r.2 : ℤ)]

/-- Reindex a coset in a chosen unimodular basis. -/
def affine (B : ℕ) (r : ℕ × ℕ) (u v z : Z2) : Z2 :=
  pair r + scale B (combo u v z)

/-- Positive dilation is injective. -/
theorem scale_injective {g : ℕ} (hg : 0 < g) : Function.Injective (scale g) := by
  intro a b h
  exact funext fun j => mul_left_cancel₀ (by exact_mod_cast hg.ne' : (g : ℤ) ≠ 0)
    (show g * a j = g * b j from congrFun h j)

/-- Each affine chart is one-to-one. -/
theorem affine_injective {B : ℕ} (hB : 0 < B) (r : ℕ × ℕ) {u v : Z2}
    (huv : area u v = 1) : Function.Injective (affine B r u v) := by
  intro a b h
  exact (combo_bijective huv).1 (scale_injective hB (add_left_cancel h))

/-- The chart always lands in its specified residue class. -/
theorem residue_affine {B : ℕ} {r : ℕ × ℕ} (hr : r ∈ classes B) (u v z : Z2) :
    residue B (affine B r u v z) = r := by
  simp only [classes, mem_product, mem_filter, mem_range] at hr
  have h1 : (r.1 : ℤ) < B := by exact_mod_cast hr.1.1
  have h2 : (r.2 : ℤ) < B := by exact_mod_cast hr.2.1
  simp [residue, affine, pair, scale, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) h1, Int.emod_eq_of_lt (Int.natCast_nonneg _) h2]

/-- Every index appears in the chart of its residues. -/
theorem affine_onto {B : ℕ} (hB : 0 < B) {u v : Z2} (huv : area u v = 1) (i : Z2) :
    ∃ z : Z2, affine B (residue B i) u v z = i := by
  obtain ⟨z,hz⟩ := (combo_bijective huv).2 (fun j => i j / B)
  have hb : (B : ℤ) ≠ 0 := by exact_mod_cast hB.ne'
  refine ⟨z, ?_⟩
  unfold affine
  rw [hz]
  ext j
  fin_cases j <;> simp [residue,pair,scale,Int.natAbs_of_nonneg (Int.emod_nonneg _ hb),
    Int.emod_add_mul_ediv]

end OddZeta.Curve.Plane
end

/-! ## Count an admissible sublattice by translation classes (§8) -/

noncomputable section
namespace OddZeta.Curve.Plane

open Finset Matrix

/-- The coordinates after a common divisor has been removed. -/
def samples (A : Mat2) (B g : ℕ) : Set Z2 :=
  {i | units B i ∧ inside (A *ᵥ point (scale g i))}

/-- The points from one residue class form a translated lattice. -/
theorem affine_point (A : Mat2) (B g : ℕ) (r : ℕ × ℕ) (u v z : Z2) :
    A *ᵥ point (scale g (affine B r u v z)) =
      A *ᵥ point (scale g (pair r)) +
        (((g : ℝ) * B) • columns (A *ᵥ point u) (A *ᵥ point v)) *ᵥ point z := by
  have he : point (affine B r u v z) = point (pair r) + (B : ℝ) • point (combo u v z) := by
    ext j
    simp [point,affine,scale]
  rw [point_scale, he, point_scale, mulVec_smul, mulVec_add, mulVec_smul, mulVec_smul,
    combo_point, smul_mulVec, smul_add, smul_smul]

/-- The admissible coordinates at one dilation form a finite set. -/
theorem samples_finite {A : Mat2} (hA : A.det ≠ 0) (B : ℕ) {g : ℕ} (hg : 0 < g) :
    (samples A B g).Finite := by
  refine Set.Finite.of_injOn (f := scale g) ?_ (scale_injective hg).injOn
    (hits_finite A 0 hA)
  intro i hi
  change inside (0 + _)
  rw [zero_add]
  exact hi.2

/-- The decomposition of one residue fiber as exact lattice hits. -/
theorem coset_bijective (A : Mat2) {B : ℕ} (hB : 0 < B) (g : ℕ) {r : ℕ × ℕ}
    (hr : r ∈ classes B) {u v : Z2} (huv : area u v = 1) :
    Set.BijOn (affine B r u v)
      (hits (((g : ℝ) * B) • columns (A *ᵥ point u) (A *ᵥ point v))
        (A *ᵥ point (scale g (pair r))))
      {i ∈ samples A B g | residue B i = r} := by
  refine ⟨?_,(affine_injective hB r huv).injOn,?_⟩
  · intro z hz
    have he := residue_affine hr u v z
    refine ⟨⟨(residue_mem hB _).mp (he.symm ▸ hr),?_⟩,he⟩
    rw [affine_point]
    exact hz
  · rintro i ⟨hi,hr'⟩
    obtain ⟨z,hz⟩ := affine_onto hB huv i
    rw [hr'] at hz
    refine ⟨z,?_,hz⟩
    change inside _
    rw [← affine_point,hz]
    exact hi.2

/-- Exact sum over all pairs of locally admissible residues. -/
theorem samples_eq_sum {A : Mat2} (hA : A.det ≠ 0) {B g : ℕ}
    (hB : 0 < B) (hg : 0 < g) {u v : Z2} (huv : area u v = 1) :
    (samples A B g).ncard =
      ∑ r ∈ classes B, (hits (((g : ℝ) * B) • columns (A *ᵥ point u) (A *ᵥ point v))
        (A *ᵥ point (scale g (pair r)))).ncard := by
  classical
  have hf := samples_finite hA B hg
  have hmap : ∀ i ∈ hf.toFinset, residue B i ∈ classes B :=
    fun i hi => (residue_mem hB i).mpr (hf.mem_toFinset.mp hi).1
  have hsum := sum_fiberwise_of_maps_to hmap (fun _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at hsum
  rw [Set.ncard_eq_toFinset_card _ hf, ← hsum]
  refine sum_congr rfl (fun r hr => ?_)
  rw [(coset_bijective A hB g hr huv).ncard_eq]
  have ht : {i ∈ samples A B g | residue B i = r}.Finite := hf.sep _
  rw [Set.ncard_eq_toFinset_card _ ht]
  congr 1
  ext i
  simp

end OddZeta.Curve.Plane
end

/-! ## Estimate for points with a prescribed common divisor (§8) -/

noncomputable section
namespace OddZeta.Curve.Plane

open Matrix Finset

/-- Removing the covolume factor from the geometric estimate, before summing
over residue classes. The parameter T is a bound on basis entries times √H. -/
theorem translate_estimate {A : Mat2} {H s T : ℝ}
    (hH : 0 < H) (hs : 0 < s) (hT : 0 < T) (hd : A.det = -(1/H))
    (hb : ∀ j k, |A j k| ≤ T / Real.sqrt H) (v : R2) :
    |((hits (s • A) v).ncard : ℝ) - 2 * H / s^2| ≤
      12 * T * Real.sqrt H / s + 16 * T^2 := by
  have hr := Real.sqrt_pos.mpr hH
  have he : |(s • A).det| = s^2 / H := by
    rw [det_smul, hd, Fintype.card_fin, abs_mul, abs_of_pos (by positivity : 0 < s^2),
      abs_neg, abs_of_pos (one_div_pos.mpr hH)]
    ring
  have hp : 0 < s^2 / H := by positivity
  have hn := abs_pos.mp (he.symm ▸ hp : 0 < |(s • A).det|)
  have hL : 0 < s * (T / Real.sqrt H) := by positivity
  have hA : ∀ j k, |(s • A) j k| ≤ s * (T / Real.sqrt H) := by
    intro j k
    rw [Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left (hb j k) hs.le
  have h := rectangle_estimate (s • A) v hn hL hA
  rw [he] at h
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, mul_sub,
    show s^2/H * (2*H/s^2) = 2 by field_simp]
  refine h.trans (le_of_eq ?_)
  have hu : H = (Real.sqrt H)^2 := (Real.sq_sqrt hH.le).symm
  conv_rhs => lhs; rhs; rw [hu]
  field_simp

/-- Local density of pairs whose coordinates are both units. -/
def density (B : ℕ) : ℝ := ((B.totient : ℝ) / B)^2

/-- A useful uniform nonnegative bound on the arithmetic progression error. -/
def sampleError (B : ℕ) (H T : ℝ) (g : ℕ) : ℝ :=
  (B.totient : ℝ)^2 * (12 * T * Real.sqrt H / g + 16 * T^2)

/-- For a given common factor the main term includes both local densities. -/
theorem Control.samples_estimate {S : Finset Nat.Primes} {ξ η K : ℝ}
    (h : Control S ξ η K) (w : Window S) {B g : ℕ} (hB : 0 < B) (hg : 0 < g) :
    |((samples (w.lattice ξ) B g).ncard : ℝ) - 2 * w.H * density B / (g : ℝ)^2|
      ≤ sampleError B w.H (K * w.X ^ η) g := by
  obtain ⟨u,v,huv,hb⟩ := h.basis w
  let A := columns (w.lattice ξ *ᵥ point u) (w.lattice ξ *ᵥ point v)
  let T := K * w.X ^ η
  let s := (g : ℝ) * B
  have ht : 0 < T := lt_of_lt_of_le (by norm_num) (h.bound_two w)
  have hs : 0 < s := by unfold s; positivity
  have hd : A.det = -(1/w.H) := by rw [show A.det = _ from det_columns _ huv, w.det]
  have he : 2 * w.H * density B / (g : ℝ)^2 = ∑ _ ∈ classes B, 2 * w.H / s^2 := by
    rw [Finset.sum_const, classes_card, nsmul_eq_mul]
    unfold density s
    push_cast
    field_simp
  rw [samples_eq_sum (w.nonsingular ξ) hB hg huv, Nat.cast_sum, he, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hb1 : 1 ≤ (B : ℝ) := by exact_mod_cast hB
  have hh : 12 * T * Real.sqrt w.H / s ≤ 12 * T * Real.sqrt w.H / g :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (le_mul_of_one_le_right (Nat.cast_nonneg _) hb1)
  have hz : sampleError B w.H T g =
      ∑ _ ∈ classes B, (12 * T * Real.sqrt w.H / g + 16 * T^2) := by
    rw [sampleError,Finset.sum_const,classes_card,nsmul_eq_mul,Nat.cast_pow]
  rw [hz]
  exact sum_le_sum fun _ _ =>
    (translate_estimate w.H_pos hs ht hd hb _).trans (add_le_add_left hh _)

end OddZeta.Curve.Plane
end

/-! ## The masked Möbius function and its absolutely convergent series (§8) -/

noncomputable section
namespace OddZeta.Curve.Plane

open Finset ArithmeticFunction

/-- The real Möbius multiplier away from the chosen modulus. -/
def weight (B g : ℕ) : ℝ := if g.Coprime B then (moebius g : ℝ) else 0

/-- Terms of the series in the leading density. -/
def term (B g : ℕ) : ℝ := weight B g / (g : ℝ)^2

/-- A bounded multiplier, including at zero. -/
theorem weight_bound (B g : ℕ) : |weight B g| ≤ 1 := by
  unfold weight
  split
  · exact_mod_cast (abs_moebius_le_one (n := g))
  · norm_num

/-- The zero term makes no contribution. -/
@[simp] theorem term_zero (B : ℕ) : term B 0 = 0 := by simp [term]

/-- The Euler series begins with the unit term. -/
@[simp] theorem term_one (B : ℕ) : term B 1 = 1 := by simp [term,weight]

/-- Comparison with the series for ζ(2). -/
theorem term_bound (B g : ℕ) : |term B g| ≤ 1 / (g : ℝ)^2 := by
  rw [term, abs_div, abs_of_nonneg (sq_nonneg (g : ℝ))]
  exact div_le_div_of_nonneg_right (weight_bound B g) (sq_nonneg _)

/-- Absolute convergence, uniformly dominated by the reciprocal squares. -/
theorem term_summable (B : ℕ) : Summable (term B) :=
  (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).of_norm_bounded
    (fun g => (Real.norm_eq_abs _).trans_le (term_bound B g))

/-- Multiplicativity on coprime pairs after deleting the prescribed primes. -/
theorem term_mul (B : ℕ) {m n : ℕ} (h : m.Coprime n) :
    term B (m*n) = term B m * term B n := by
  simp only [term,weight,Nat.coprime_mul_iff_left,
    isMultiplicative_moebius.map_mul_of_coprime h, Int.cast_mul, Nat.cast_mul, mul_pow]
  rw [div_mul_div_comm]
  split_ifs <;> first | rfl | simp
  all_goals tauto

/-- The support of a prime product is literally the indicated set. -/
theorem prime_coprime (S : Finset Nat.Primes) (p : Nat.Primes) :
    p.val.Coprime (primeBase S) ↔ p ∉ S := by
  rw [primeBase,Nat.coprime_prod_right_iff]
  constructor
  · intro h hp
    exact (Nat.coprime_primes p.property p.property).mp (h p hp) rfl
  · intro h q hq
    exact (Nat.coprime_primes p.property q.property).mpr fun e => h ((Subtype.ext e : p = q).symm ▸ hq)

/-- The masked local series has only constant and linear terms. -/
theorem term_factor (S : Finset Nat.Primes) (p : Nat.Primes) :
    ∑' e : ℕ, term (primeBase S) (p.val ^ e) =
      if p ∈ S then 1 else 1 - 1 / (p.val : ℝ)^2 := by
  rw [tsum_eq_sum (s := ({0,1} : Finset ℕ))]
  · simp [term,weight,moebius_apply_prime p.property,prime_coprime,sub_eq_add_neg]
    split <;> simp_all [neg_div]
  · intro e he
    simp only [mem_insert,mem_singleton,not_or] at he
    simp [term,weight,moebius_apply_prime_pow p.property he.1,he.2]

end OddZeta.Curve.Plane
end

/-! ## Euler product and the exact leading density (§8) -/

noncomputable section
namespace OddZeta.Curve.Plane

open Finset

/-- Reciprocal squares as a multiplicative function, extended by zero at zero. -/
def squareInv : ℕ →*₀ ℝ where
  toFun n := 1 / (n : ℝ)^2
  map_one' := by simp
  map_zero' := by simp
  map_mul' m n := by simp [mul_pow,mul_comm]

/-- Euler product for the reciprocal squares in the convention of the paper. -/
theorem zeta_product :
    HasProd (fun p : Nat.Primes => (1 - 1 / (p.val : ℝ)^2)⁻¹) (zetaReal 2) := by
  have hs : Summable (fun n : ℕ => 1 / (n : ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have h : Summable (fun n => ‖squareInv n‖) := hs.norm
  have hz : (∑' n, squareInv n) = zetaReal 2 := by
    change (∑' n : ℕ, 1 / (n : ℝ)^2) = _
    rw [hs.tsum_eq_zero_add]
    simp [zetaReal]
  rw [← hz]
  exact EulerProduct.eulerProduct_completely_multiplicative_hasProd h

/-- No reciprocal factor vanishes, since every prime is at least two. -/
theorem local_pos (p : Nat.Primes) : 0 < 1 - 1 / (p.val : ℝ)^2 := by
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by nlinarith))

/-- Multiplying the masked series by ζ(2) leaves exactly the deleted Euler factors. -/
theorem masked_product (S : Finset Nat.Primes) :
    (∑' g, term (primeBase S) g) * zetaReal 2 =
      ∏ p ∈ S, (1 - 1 / (p.val : ℝ)^2)⁻¹ := by
  have ht := EulerProduct.eulerProduct_hasProd (term_one (primeBase S))
    (fun {_ _} h => term_mul _ h) (term_summable _).norm (term_zero _)
  let f : Nat.Primes → ℝ := fun p => if p ∈ S then (1 - 1 / (p.val : ℝ)^2)⁻¹ else 1
  have hf : HasProd f (∏ p ∈ S, (1 - 1 / (p.val : ℝ)^2)⁻¹) := by
    have hf' : HasProd f (∏ p ∈ S, f p) :=
      hasProd_prod_of_ne_finset_one (fun p hp => ite_eq_right hp)
    exact (prod_congr rfl (fun p hp => show f p = _ from ite_eq_left hp)) ▸ hf'
  refine ((ht.mul zeta_product).congr_fun (g := f) ?_).unique hf
  intro p
  rw [term_factor]
  by_cases hp : p ∈ S
  · simp [f,hp]
  · simp only [f, ite_eq_right hp, mul_inv_cancel₀ (local_pos p).ne']

/-- Totient of the squarefree modulus, including the empty product. -/
theorem totient_base (S : Finset Nat.Primes) :
    (primeBase S).totient = ∏ p ∈ S, (p.val - 1) := by
  induction S using Finset.induction_on with
  | empty => simp [primeBase]
  | @insert p S hp ih =>
    have hc := (prime_coprime S p).mpr hp
    rw [show primeBase (insert p S) = p.val * primeBase S from prod_insert hp,
      Nat.totient_mul hc, Nat.totient_prime p.property, ih, prod_insert hp]

/-- Contribution at a single prime after both coordinate unit conditions. -/
theorem local_density (p : Nat.Primes) :
    (((p.val : ℝ) - 1)/p.val)^2 * (1 - 1 / (p.val : ℝ)^2)⁻¹ =
      ((p.val : ℝ) - 1)/(p.val + 1) := by
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  have h := local_pos p
  rw [← div_eq_mul_inv, div_eq_div_iff h.ne' (by positivity)]
  field_simp
  ring

/-- The explicit constant in the theorem on prescribed parts. -/
def leading (S : Finset Nat.Primes) : ℝ :=
  (1 / zetaReal 2) * ∏ p ∈ S, ((p.val : ℝ) - 1)/(p.val + 1)

/-- Positivity of the main term for every fixed set of primes. -/
theorem leading_pos (S : Finset Nat.Primes) : 0 < leading S := by
  refine mul_pos (one_div_pos.mpr (zetaReal_pos (by norm_num))) (prod_pos ?_)
  intro p _
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  exact div_pos (sub_pos.mpr hp) (by positivity)

/-- The local density times the masked Möbius series equals the displayed constant. -/
theorem leading_eq (S : Finset Nat.Primes) :
    density (primeBase S) * (∑' g, term (primeBase S) g) = leading S := by
  have hz := zetaReal_pos (by norm_num : 1 < 2)
  apply (mul_right_cancel₀ hz.ne')
  rw [mul_assoc, masked_product, leading, one_div, mul_assoc, mul_comm _ (zetaReal 2),
    inv_mul_cancel_left₀ hz.ne']
  have hd : density (primeBase S) =
      ∏ p ∈ S, (((p.val : ℝ) - 1) / p.val)^2 := by
    rw [density, totient_base, primeBase, Nat.cast_prod, Nat.cast_prod,
      ← prod_div_distrib, ← prod_pow]
    exact prod_congr rfl (fun p _ => by rw [Nat.cast_sub p.property.one_lt.le, Nat.cast_one])
  rw [hd, ← prod_mul_distrib]
  exact prod_congr rfl (fun p _ => local_density p)

end OddZeta.Curve.Plane
end

/-! ## Separating the common divisor before inversion (§8) -/

noncomputable section
namespace OddZeta.Curve.Plane

open Matrix Finset

/-- The common divisor, with the standard convention for zero. -/
def common (i : Z2) : ℕ := (i 0).natAbs.gcd (i 1).natAbs

/-- The normalized target before imposing the coprimality condition. -/
def candidates (A : Mat2) (B : ℕ) : Set Z2 :=
  {i | units B i ∧ inside (A *ᵥ point i)}

/-- Primitive admissible points in the target. -/
def primitiveSet (A : Mat2) (B : ℕ) : Set Z2 :=
  {i ∈ candidates A B | common i = 1}

/-- Bounded targets give finite sets with or without the primitive condition. -/
theorem candidates_finite {A : Mat2} (hA : A.det ≠ 0) (B : ℕ) :
    (candidates A B).Finite := by
  refine (hits_finite A 0 hA).subset ?_
  intro i hi
  change inside (0 + _)
  rw [zero_add]
  exact hi.2

/-- Finiteness of the set of primitive candidates. -/
theorem primitive_finite {A : Mat2} (hA : A.det ≠ 0) (B : ℕ) :
    (primitiveSet A B).Finite := (candidates_finite hA B).sep _

/-- A natural number divides the gcd exactly when it dilates an integral pair. -/
theorem common_dvd {g : ℕ} {i : Z2} : g ∣ common i ↔ ∃ z, scale g z = i := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := Int.natCast_dvd.mpr (h.trans (Nat.gcd_dvd_left _ _))
    obtain ⟨b,hb⟩ := Int.natCast_dvd.mpr (h.trans (Nat.gcd_dvd_right _ _))
    refine ⟨![a,b],?_⟩
    ext j
    fin_cases j
    · exact ha.symm
    · exact hb.symm
  · rintro ⟨z,rfl⟩
    exact Nat.dvd_gcd (Int.natCast_dvd.mp ⟨z 0,rfl⟩) (Int.natCast_dvd.mp ⟨z 1,rfl⟩)

/-- The two unit conditions distribute through a common factor. -/
theorem units_scale (B g : ℕ) (z : Z2) :
    units B (scale g z) ↔ g.Coprime B ∧ units B z := by
  simp only [units,scale,Int.natAbs_mul,Int.natAbs_natCast,Nat.coprime_mul_iff_left]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩⟩

/-- Local coprimality allows the common factor to be removed bijectively. -/
theorem divide_bijective (A : Mat2) {B g : ℕ} (hg : 0 < g) (hc : g.Coprime B) :
    Set.BijOn (scale g) (samples A B g) {i ∈ candidates A B | g ∣ common i} := by
  refine ⟨?_,(scale_injective hg).injOn,?_⟩
  · intro z hz
    exact ⟨⟨(units_scale _ _ _).mpr ⟨hc,hz.1⟩,hz.2⟩,common_dvd.mpr ⟨z,rfl⟩⟩
  · rintro i ⟨hi,hdiv⟩
    obtain ⟨z,rfl⟩ := common_dvd.mp hdiv
    exact ⟨z,⟨((units_scale _ _ _).mp hi.1).2,hi.2⟩,rfl⟩

/-- The first coordinate is nonzero, so the divisor sum is finite in the usual sense. -/
theorem common_pos {S : Finset Nat.Primes} {ξ : ℝ} {w : Window S} {i : Z2}
    (hi : inside (w.lattice ξ *ᵥ point i)) : 0 < common i := by
  apply Nat.gcd_pos_of_pos_left
  refine Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr ?_)
  intro he
  have h := hi.1
  norm_num [w.fst,he] at h

/-- The uniform lower bound for all vectors bounds each common divisor. -/
theorem Control.common_le {S : Finset Nat.Primes} {ξ η K : ℝ} (h : Control S ξ η K)
    (w : Window S) {i : Z2} (hi : inside (w.lattice ξ *ᵥ point i)) :
    common i ≤ cutoff w η K := by
  obtain ⟨z,hz⟩ := common_dvd.mp (dvd_refl (common i))
  exact h.scale_le w _ z (by rw [hz]; exact hi)

end OddZeta.Curve.Plane
end

/-! ## Möbius inversion with a geometric cutoff (§8) -/

noncomputable section
namespace OddZeta.Curve.Plane

open Matrix Finset ArithmeticFunction

/-- The divisor sum in real coefficients, with the convention at zero fixed by
the arithmetic-function identity. -/
theorem sum_mobius (n : ℕ) :
    ∑ g ∈ n.divisors, (moebius g : ℝ) = if n = 1 then 1 else 0 := by
  have ht : ∑ g ∈ n.divisors, moebius g = if n = 1 then 1 else 0 := by
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  exact_mod_cast ht

/-- Every surviving divisor is coprime to the prescribed modulus. -/
theorem weighted_divisor_sum {B G : ℕ} {i : Z2} (hu : units B i)
    (hp : 0 < common i) (hc : common i ≤ G) :
    ∑ g ∈ Icc 1 G, (if g ∣ common i then weight B g else 0) =
      if common i = 1 then 1 else 0 := by
  have he : (Icc 1 G).filter (· ∣ common i) = (common i).divisors := by
    ext g
    rw [mem_filter,mem_Icc]
    exact ⟨fun h => Nat.mem_divisors.mpr ⟨h.2,hp.ne'⟩,fun h =>
      ⟨⟨Nat.pos_of_mem_divisors h,(Nat.divisor_le h).trans hc⟩,Nat.dvd_of_mem_divisors h⟩⟩
  rw [← sum_filter,he,← sum_mobius]
  exact sum_congr rfl fun g hg => ite_eq_left
    (Nat.Coprime.of_dvd_left ((Nat.dvd_of_mem_divisors hg).trans (Nat.gcd_dvd_left _ _)) hu.1)

/-- Express a cardinality as a sum of indicator values. -/
theorem ncard_filter {s : Set Z2} (hs : s.Finite) (p : Z2 → Prop) [DecidablePred p] :
    (({i ∈ s | p i}.ncard : ℕ) : ℝ) = ∑ i ∈ hs.toFinset, if p i then 1 else 0 := by
  classical
  rw [sum_boole,Set.ncard_eq_toFinset_card _ (hs.sep p)]
  congr 2
  ext i
  simp

/-- The factor with a fixed divisor is the weighted cardinality of its dilated lattice. -/
theorem weighted_samples {A : Mat2} (hA : A.det ≠ 0) (B : ℕ) {g : ℕ} (hg : 0 < g) :
    ∑ i ∈ (candidates_finite hA B).toFinset,
      (if g ∣ common i then weight B g else 0) =
      weight B g * (samples A B g).ncard := by
  by_cases hc : g.Coprime B
  · rw [(divide_bijective A hg hc).ncard_eq,
      ncard_filter (candidates_finite hA B) (fun i => g ∣ common i), mul_sum]
    exact sum_congr rfl (fun i _ => by split <;> simp)
  · simp [weight,hc]

/-- Exact truncation at the uniform geometric cutoff, with no asymptotic error. -/
theorem Control.inversion {S : Finset Nat.Primes} {ξ η K : ℝ} (h : Control S ξ η K)
    (w : Window S) (B : ℕ) :
    ((primitiveSet (w.lattice ξ) B).ncard : ℝ) =
      ∑ g ∈ Icc 1 (cutoff w η K), weight B g * (samples (w.lattice ξ) B g).ncard := by
  let A := w.lattice ξ
  have ha : A.det ≠ 0 := w.nonsingular ξ
  let T := (candidates_finite ha B).toFinset
  rw [primitiveSet,ncard_filter (candidates_finite ha B) (fun i => common i = 1)]
  calc
    _ = ∑ i ∈ T, ∑ g ∈ Icc 1 (cutoff w η K),
          (if g ∣ common i then weight B g else 0) := by
      refine sum_congr rfl ?_
      intro i hi
      have hi' := (candidates_finite ha B).mem_toFinset.mp hi
      exact (weighted_divisor_sum hi'.1 (common_pos hi'.2) (h.common_le w hi'.2)).symm
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl (fun _ hg => weighted_samples ha B (mem_Icc.mp hg).1)

end OddZeta.Curve.Plane
end

/-! ## Uniform tails and the smoothed harmonic bound (§8) -/

noncomputable section
namespace OddZeta.Curve.Plane

open Finset Filter

/-- A telescoping majorant for one term of the tail. -/
theorem step_tail (B n : ℕ) (hn : 0 < n) :
    |term B (n+1)| ≤ -1 / ((n+1 : ℕ) : ℝ) - (-1 / (n : ℝ)) := by
  refine (term_bound B (n+1)).trans ?_
  push_cast
  field_simp
  linarith

/-- Discarding the part beyond the cutoff loses at most its reciprocal. -/
theorem term_tail (B : ℕ) {G : ℕ} (hG : 0 < G) :
    |(∑' g, term B g) - ∑ g ∈ Icc 1 G, term B g| ≤ 1 / (G : ℝ) := by
  have hi : Icc 1 G = Ico 1 (G+1) := by ext; simp
  have hs := term_summable B
  rw [hi, Finset.sum_Ico_eq_sub _ (by omega), Finset.sum_range_one, term_zero, sub_zero,
    ← hs.sum_add_tsum_nat_add (G+1), add_sub_cancel_left]
  have ht := (summable_nat_add_iff (G+1)).mpr hs
  apply le_of_tendsto ht.hasSum.tendsto_sum_nat.abs
  refine Eventually.of_forall (fun N => ?_)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  let f : ℕ → ℝ := fun n => -1 / ((n+G : ℕ) : ℝ)
  calc
    _ ≤ ∑ i ∈ range N, (f (i+1) - f i) := by
      refine Finset.sum_le_sum ?_
      intro i _
      simpa only [f, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        step_tail B (i+G) (by omega)
    _ = f N - f 0 := sum_range_sub f _
    _ ≤ _ := by
      simp only [f,zero_add,neg_div]
      linarith [show 0 ≤ 1 / ((N+G : ℕ) : ℝ) by positivity]

/-- An explicit constant replacing the logarithm in the summed error. -/
def harmonicConstant (η : ℝ) : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ (1+η)

/-- The harmonic majorant is nonnegative. -/
theorem harmonic_nonneg (η : ℝ) : 0 ≤ harmonicConstant η :=
  tsum_nonneg (fun _ => by positivity)

/-- A harmonic sum bounded by a fixed arbitrarily small power. -/
theorem harmonic_bound {η : ℝ} (hη : 0 < η) (G : ℕ) :
    ∑ g ∈ Icc 1 G, 1 / (g : ℝ) ≤ (G : ℝ)^η * harmonicConstant η := by
  have hs := Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 1+η)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum (Icc 1 G) (fun _ _ => by positivity)) (by positivity : 0 ≤ (G : ℝ)^η))
  rw [mul_sum]
  refine sum_le_sum ?_
  intro g hg
  have hp : 0 < (g : ℝ) := by exact_mod_cast (mem_Icc.mp hg).1
  have hle : (g : ℝ) ≤ G := by exact_mod_cast (mem_Icc.mp hg).2
  calc
    _ = (g : ℝ)^η * (1 / (g : ℝ)^(1+η)) := by
      rw [Real.rpow_add hp, Real.rpow_one]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hp.le hle hη.le) (by positivity)

end OddZeta.Curve.Plane
end

/-! ## Summing the geometric errors up to the uniform cutoff (§8) -/

noncomputable section
namespace OddZeta.Curve.Plane

open Finset

variable {S : Finset Nat.Primes} {ξ η K ε : ℝ}

/-- Constant for the total of the individual lattice counting errors. -/
def sumConstant (B : ℕ) (η K : ℝ) : ℝ :=
  (B.totient : ℝ)^2 * (12 * K^2 * harmonicConstant η + 16 * K^3)

/-- Positivity does not require a nonempty set of primes. -/
theorem sumConstant_nonneg (B : ℕ) (η : ℝ) (hK : 0 ≤ K) : 0 ≤ sumConstant B η K := by
  have ht := harmonic_nonneg η
  unfold sumConstant
  positivity

/-- Exact expression for the sum of the majorants. -/
theorem sum_error_eq (B G : ℕ) (H T : ℝ) :
    ∑ g ∈ Icc 1 G, sampleError B H T g =
      (B.totient : ℝ)^2 *
        (12 * T * Real.sqrt H * (∑ g ∈ Icc 1 G, 1 / (g : ℝ)) + 16 * T^2 * G) := by
  unfold sampleError
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  rw [Finset.mul_sum (Icc 1 G) (fun g => 1 / (g : ℝ))]
  simp only [mul_one_div]
  ring

/-- An elementary upper bound on the truncated length. -/
theorem Control.cutoff_upper (h : Control S ξ η K) (w : Window S) :
    (cutoff w η K : ℝ) ≤ K * w.X ^ η * Real.sqrt w.H := by
  rw [cutoff]
  exact Nat.floor_le (mul_nonneg (by linarith [h.bound_two w]) (Real.sqrt_nonneg _))

/-- The harmonic factor consumes at most a loss of two more copies of η. -/
theorem Control.cutoff_power (h : Control S ξ η K) (w : Window S) (hη : η ≤ 1) :
    (cutoff w η K : ℝ)^η ≤ K * (w.X ^ η)^2 := by
  have hx : w.X ^ η ≤ w.X := by
    exact Real.rpow_le_self_of_one_le w.X_one hη
  have hs : Real.sqrt w.H ≤ w.X := by
    exact (le_mul_of_one_le_left (Real.sqrt_nonneg _) w.D_one).trans w.root_le
  have hk : K ^ η ≤ K := by
    exact Real.rpow_le_self_of_one_le (by linarith [h.large] : 1 ≤ K) hη
  have ht : (cutoff w η K : ℝ) ≤ K * (w.X * w.X) := by
    rw [← mul_assoc]
    exact (h.cutoff_upper w).trans (mul_le_mul (mul_le_mul_of_nonneg_left hx h.pos.le)
      hs (Real.sqrt_nonneg _) (mul_nonneg h.pos.le w.X_pos.le))
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) ht h.loss.le).trans ?_
  rw [Real.mul_rpow h.pos.le (mul_nonneg w.X_pos.le w.X_pos.le),
    Real.mul_rpow w.X_pos.le w.X_pos.le, pow_two]
  exact mul_le_mul_of_nonneg_right hk (mul_self_nonneg _)

/-- Uniform summation of all error terms. -/
theorem Control.sum_error (h : Control S ξ η K) (w : Window S) (B : ℕ)
    (hη : η ≤ 1) (he : 3*η ≤ ε) :
    ∑ g ∈ Icc 1 (cutoff w η K), sampleError B w.H (K * w.X ^ η) g ≤
      sumConstant B η K * w.X ^ ε * Real.sqrt w.H := by
  have hk := h.pos
  have hx := w.X_pos
  have hn := harmonic_nonneg η
  have ht := (harmonic_bound h.loss (cutoff w η K)).trans
    (mul_le_mul_of_nonneg_right (h.cutoff_power w hη) hn)
  have hs : (w.X ^ η)^3 ≤ w.X ^ ε := by
    rw [← Real.rpow_mul_natCast hx.le η 3]
    exact Real.rpow_le_rpow_of_exponent_le w.X_one (by push_cast; linarith)
  rw [sum_error_eq]
  calc
    _ ≤ (B.totient : ℝ)^2 *
        (12 * (K * w.X ^ η) * Real.sqrt w.H * (K * (w.X ^ η)^2 * harmonicConstant η) +
          16 * (K * w.X ^ η)^2 * (K * w.X ^ η * Real.sqrt w.H)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left ht (by positivity))
        (mul_le_mul_of_nonneg_left (h.cutoff_upper w) (by positivity))) (sq_nonneg _)
    _ = sumConstant B η K * (w.X ^ η)^3 * Real.sqrt w.H := by
      unfold sumConstant
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs (sumConstant_nonneg _ _ hk.le)) (Real.sqrt_nonneg _)

end OddZeta.Curve.Plane
end

/-! ## The uniform primitive count in normalized coordinates (§8) -/

noncomputable section
namespace OddZeta.Curve.Plane

open Finset

variable {S : Finset Nat.Primes} {ξ η K ε : ℝ}

/-- The truncated main sum at the geometric cutoff. -/
def partialMain (B G : ℕ) (H : ℝ) : ℝ :=
  2 * H * density B * ∑ g ∈ Icc 1 G, term B g

/-- Weighted errors stay within the same bound because every weight has modulus at most one. -/
theorem Control.partial_estimate (h : Control S ξ η K) (w : Window S) {B : ℕ}
    (hB : 0 < B) (hη : η ≤ 1) (he : 3*η ≤ ε) :
    |((primitiveSet (w.lattice ξ) B).ncard : ℝ) - partialMain B (cutoff w η K) w.H|
      ≤ sumConstant B η K * w.X ^ ε * Real.sqrt w.H := by
  rw [h.inversion w B,partialMain,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (h.sum_error w B hη he))
  refine Finset.sum_le_sum ?_
  intro g hg
  have ht := h.samples_estimate w hB (mem_Icc.mp hg).1
  rw [term,show 2 * w.H * density B * (weight B g / (g : ℝ)^2) =
    weight B g * (2 * w.H * density B / (g : ℝ)^2) by ring,← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (weight_bound B g)).trans ht

/-- Passing from the truncated sum to the exact Euler product only costs the square-root scale. -/
theorem Control.tail_estimate (h : Control S ξ η K) (w : Window S) (he : 0 < ε) :
    |partialMain (primeBase S) (cutoff w η K) w.H - 2 * leading S * w.H| ≤
      2 * density (primeBase S) * w.X ^ ε * Real.sqrt w.H := by
  let B := primeBase S
  let G := cutoff w η K
  have hp : 0 < (G : ℝ) :=
    lt_of_lt_of_le (zero_lt_one.trans_le w.sqrt_one) (h.cutoff_lower w)
  have hg : 0 < G := Nat.cast_pos.mp hp
  have hd : 0 ≤ density B := sq_nonneg _
  have hh := w.H_pos
  have hs := Real.sqrt_pos.mpr hh
  have ht : w.H / (G : ℝ) ≤ Real.sqrt w.H := by
    rw [div_le_iff₀ hp]
    exact le_trans (Real.mul_self_sqrt hh.le).symm.le
      (mul_le_mul_of_nonneg_left (h.cutoff_lower w) hs.le)
  have hu : 2 * leading S * w.H = 2 * w.H * density B * (∑' g, term B g) := by
    rw [← leading_eq]
    unfold B
    ring
  rw [hu,partialMain,← mul_sub,abs_mul,abs_sub_comm]
  rw [abs_of_nonneg (by positivity : 0 ≤ 2*w.H*density B)]
  calc
    _ ≤ 2 * w.H * density B * (1 / G) :=
      mul_le_mul_of_nonneg_left (term_tail B hg) (by positivity)
    _ = 2 * density B * (w.H / G) := by ring
    _ ≤ 2 * density B * Real.sqrt w.H := mul_le_mul_of_nonneg_left ht (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow w.X_one he.le)) hs.le

/-- Uniform signed primitive count, before restricting to positive numerators. -/
theorem primitive_count (hξ : 0 < ξ) (hr : RidoutStrip S ξ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : Window S,
      |((primitiveSet (w.lattice ξ) (primeBase S)).ncard : ℝ) - 2 * leading S * w.H| ≤
        C * w.X ^ ε * Real.sqrt w.H := by
  let η := min 1 (ε/3)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨K,h⟩ := exists_control hξ hr hη
  let B := primeBase S
  have hn := sumConstant_nonneg B η h.pos.le
  have hd : 0 ≤ density B := sq_nonneg _
  refine ⟨1 + (sumConstant B η K + 2 * density B), by positivity, fun w => ?_⟩
  have h1 := h.partial_estimate w (primeBase_pos S) (min_le_left _ _)
    (by linarith [show η ≤ ε/3 from min_le_right _ _] : 3*η ≤ ε)
  have h2 := h.tail_estimate w he
  refine (abs_sub_le _ (partialMain B (cutoff w η K) w.H) _).trans
    ((add_le_add h1 h2).trans ?_)
  rw [← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) (Real.rpow_nonneg w.X_pos.le _)) (Real.sqrt_nonneg _)

end OddZeta.Curve.Plane
end

#lint+ docBlameThm
