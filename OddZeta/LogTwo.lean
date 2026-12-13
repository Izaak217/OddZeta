module

import Batteries.Tactic.Lint
public import OddZeta.TateActions
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.GCongr
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # OddZeta.LogTwo · v0.2.0 -/

@[expose] public section

/-! ## Clearing integral multiples and constructing a nonvanishing annihilator (§§6–7) -/

noncomputable section
namespace OddZeta.LogTwo

open Finset Polynomial

/-- Restriction of algebraicity through the rational fraction field. -/
theorem algebraic_int : Algebra.IsAlgebraic ℤ AlgNumbers := by
  have := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  exact Algebra.IsAlgebraic.trans ℤ ℚ AlgNumbers

/-- Integer-coefficient evaluation is preserved under arbitrary ring homomorphisms. -/
theorem map_eval {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : A)
    (g : ℤ[X]) : f (aeval x g) = aeval (f x) g := by
  simp [aeval_eq_sum_range, zsmul_eq_mul]

variable {ι : Type} [Fintype ι]

/-- One positive denominator works for the whole finite family. -/
theorem integral_scales (z : ι → AlgNumbers) :
    ∃ D : ℕ, 0 < D ∧ ∀ i, IsIntegral ℤ ((D : AlgNumbers) * z i) := by
  classical
  have := algebraic_int
  obtain ⟨d,hd,h⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (univ.image z)
  refine ⟨d.natAbs,Int.natAbs_pos.mpr hd,fun i => ?_⟩
  have ht := h _ (mem_image_of_mem z (mem_univ i))
  rw [zsmul_eq_mul] at ht
  rw [← Int.cast_natCast, Int.natCast_natAbs]
  rcases le_total 0 d with h0 | h0
  · rwa [abs_of_nonneg h0]
  · rw [abs_of_nonpos h0, Int.cast_neg, neg_mul]
    exact ht.neg

/-- Remove the zero-root power from an annihilator before taking products. -/
theorem root_factor (z : AlgNumbers) (h : z ≠ 0) :
    ∃ f : ℤ[X], f.eval 0 ≠ 0 ∧ aeval (z : ℂ) f = 0 := by
  have ha : IsAlgebraic ℤ z := algebraic_int.isAlgebraic z
  obtain ⟨f,hf,he⟩ := ha.exists_coeff_ne_zero_and_aeval_eq_zero
    (mem_nonZeroDivisors_of_ne_zero h)
  refine ⟨f,by rwa [← coeff_zero_eq_eval_zero],?_⟩
  change aeval (algebraMap AlgNumbers ℂ z) f = 0
  rw [← map_eval,he,map_zero]

/-- A single polynomial with nonzero constant coefficient killing every nonzero
argument. Repeated entries are allowed, and the empty product gives one. -/
theorem annihilator (z : ι → AlgNumbers) (h : ∀ i, z i ≠ 0) :
    ∃ f : ℤ[X], f.eval 0 ≠ 0 ∧ ∀ i, (z i : ℂ) ∈ f.aroots ℂ := by
  classical
  choose f hf he using fun i => root_factor (z i) (h i)
  have h0 : (∏ i, f i).eval 0 ≠ 0 := by
    rw [Polynomial.eval_prod]
    exact prod_ne_zero_iff.mpr (fun i _ => hf i)
  have hn : (∏ i, f i) ≠ 0 := fun e => h0 (by rw [e, eval_zero])
  refine ⟨∏ i, f i,h0,fun i => Polynomial.mem_aroots.mpr ⟨hn,?_⟩⟩
  rw [map_prod]
  exact prod_eq_zero (mem_univ i) (he i)

end OddZeta.LogTwo
end

/-! ## Uniform integer evaluation of Galois-invariant weighted sums (§§6–7) -/

noncomputable section
namespace OddZeta.LogTwo

open Polynomial Finset

/-- A degree bound clears the same denominator simultaneously in all coefficients. -/
theorem integral_term {z : AlgNumbers} {D : ℕ} (h : IsIntegral ℤ ((D : AlgNumbers)*z))
    (g : ℤ[X]) (m : ℕ) (hm : g.natDegree ≤ m) :
    IsIntegral ℤ ((D : AlgNumbers)^m * aeval z g) := by
  rw [aeval_eq_sum_range,mul_sum]
  refine IsIntegral.sum _ ?_
  intro j hj
  have hle : j ≤ m := (Nat.le_of_lt_succ (mem_range.mp hj)).trans hm
  have hd : IsIntegral ℤ (D : AlgNumbers) := isIntegral_natCast D
  have he : (D : AlgNumbers)^m * (g.coeff j • z^j) =
      g.coeff j • ((D : AlgNumbers)^(m-j) * ((D : AlgNumbers) * z)^j) := by
    rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    simp only [zsmul_eq_mul]
    ring
  rw [he]
  exact ((hd.pow _).mul (h.pow _)).zsmul _

/-- A Galois-fixed algebraic integer is a rational integer. -/
theorem fixed_integer {x : AlgNumbers} (hi : IsIntegral ℤ x) (hf : ∀ σ : Gamma, σ x = x) :
    ∃ b : ℤ, x = (b : AlgNumbers) := by
  obtain ⟨q,hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) x).mpr hf
  rw [← hq] at hi ⊢
  have hq' : IsIntegral ℤ q := isIntegral_algebraMap_iff.mp hi
  obtain ⟨b,hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq'
  exact ⟨b, by rw [← hb]; simp⟩

variable {ι : Type} [Fintype ι]

/-- A permutation preserving the weights fixes every integer-polynomial moment. -/
theorem eval_fixed (z : ι → AlgNumbers) (w : ι → ℤ)
    (h : ∀ σ : Gamma, ∃ e : Equiv.Perm ι,
      (∀ i, σ (z i) = z (e i)) ∧ ∀ i, w i = w (e i))
    (g : ℤ[X]) (σ : Gamma) :
    σ (∑ i, (w i : AlgNumbers) * aeval (z i) g) =
      ∑ i, (w i : AlgNumbers) * aeval (z i) g := by
  obtain ⟨e,hz,hw⟩ := h σ
  rw [map_sum]
  refine Eq.trans ?_ (Equiv.sum_comp e (fun i => (w i : AlgNumbers) * aeval (z i) g))
  refine sum_congr rfl ?_
  intro i _
  rw [map_mul,map_intCast]
  have he : σ (aeval (z i) g) = aeval (σ (z i)) g := map_eval σ.toRingEquiv.toRingHom (z i) g
  rw [he,hz,hw i]

/-- One denominator clears every Galois-invariant integer-weighted polynomial
evaluation, with an exponent no larger than the given degree bound. -/
theorem integral_eval (z : ι → AlgNumbers) (w : ι → ℤ)
    (h : ∀ σ : Gamma, ∃ e : Equiv.Perm ι,
      (∀ i, σ (z i) = z (e i)) ∧ ∀ i, w i = w (e i)) :
    ∃ D : ℕ, 0 < D ∧ ∀ (g : ℤ[X]) (m : ℕ), g.natDegree ≤ m →
      ∃ b : ℤ, (D : ℂ)^m * (∑ i, (w i : ℂ) * aeval (z i : ℂ) g) = (b : ℂ) := by
  obtain ⟨D,hD,hd⟩ := integral_scales z
  refine ⟨D,hD,fun g m hm => ?_⟩
  let x := (D : AlgNumbers)^m * (∑ i, (w i : AlgNumbers) * aeval (z i) g)
  have hi : IsIntegral ℤ x := by
    unfold x
    rw [mul_sum]
    refine IsIntegral.sum _ ?_
    intro i _
    rw [mul_left_comm]
    exact (isIntegral_intCast (w i)).mul (integral_term (hd i) g m hm)
  have hf (σ : Gamma) : σ x = x := by
    unfold x
    rw [map_mul,map_pow,map_natCast,eval_fixed z w h]
  obtain ⟨b,hb⟩ := fixed_integer hi hf
  refine ⟨b,?_⟩
  have he := congrArg (algebraMap AlgNumbers ℂ) hb
  unfold x at he
  simp only [map_mul,map_pow,map_natCast,map_sum,map_intCast,map_eval] at he
  exact he

end OddZeta.LogTwo
end

/-! ## Decay and the nonzero integer in the logarithm argument (§4) -/

noncomputable section
namespace OddZeta.LogTwo

open Filter Finset Polynomial

open scoped Topology

/-- A fixed exponential common denominator is dominated by the factorial. -/
theorem factorial_saving (D d : ℕ) (K c : ℝ) :
    ∀ᶠ p : ℕ in atTop, (D:ℝ)^(p*d) * (K * (c^p / (p-1).factorial)) < 1 := by
  let a := (D:ℝ)^d * c
  have ht : Tendsto (fun m : ℕ => (K*a)*(a^m / m.factorial)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (FloorSemiring.tendsto_pow_div_factorial_atTop a).const_mul (K*a)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds zero_lt_one))
  filter_upwards [eventually_ge_atTop (N+1)] with p hp
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
  have hh := hN m (by omega)
  change _ < (1:ℝ) at hh
  refine lt_of_eq_of_lt ?_ hh
  rw [Nat.succ_sub_one, Nat.mul_comm _ d, pow_mul]
  unfold a
  rw [mul_pow, pow_succ, pow_succ]
  ring

/-- The distinguished coefficient leaves a nonzero residue modulo a large prime. -/
theorem aux_ne {D p : ℕ} {A a : ℤ} (hp : p.Prime) (hpD : D < p) (hD : 0 < D)
    (hpA : A.natAbs < p) (hA : A ≠ 0) (ha : ¬ (p:ℤ) ∣ a) (m : ℕ) (b : ℤ) :
    (D:ℤ)^m * (a*A) + p*b ≠ 0 := by
  have hpr : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  have hd : ¬ (p:ℤ) ∣ (D:ℤ) := by
    intro h
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by simpa using hpD)
    exact hD.ne' (by exact_mod_cast hz)
  have hnd : ¬ (p:ℤ) ∣ A := fun he => hA
    (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs he (by simpa using hpA))
  intro e
  have hm : (p:ℤ) ∣ (D:ℤ)^m * (a*A) := by
    rw [eq_neg_of_add_eq_zero_left e]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  rcases hpr.dvd_or_dvd hm with h | h
  · exact hd (Int.Prime.dvd_pow' hp h)
  exact (hpr.dvd_or_dvd h).elim ha hnd

/-- A nonzero ordinary integer has complex norm at least one. -/
theorem int_lower {a : ℤ} (ha : a ≠ 0) : (1:ℝ) ≤ ‖(a:ℂ)‖ := by
  rw [Complex.norm_intCast, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs ha

end OddZeta.LogTwo
end

/-! ## Integer exponential sums of a Galois-stable family (§4) -/

noncomputable section
namespace OddZeta.LogTwo

open Filter Finset Polynomial

variable {ι : Type} [Fintype ι]

/-- The single uniform approximation estimate on a weighted sum. -/
theorem weighted_bound (z : ι → AlgNumbers) (w : ι → ℤ)
    (D m p : ℕ) (a : ℤ) (g : ℤ[X]) (t : ℝ)
    (h : ∀ i, ‖(a:ℂ) * Complex.exp (z i) - p * aeval (z i:ℂ) g‖ ≤ t) :
    ‖(D:ℂ)^m * ∑ i, (w i:ℂ) * ((a:ℂ) * Complex.exp (z i) - p * aeval (z i:ℂ) g)‖ ≤
      (D:ℝ)^m * ((∑ i, |(w i:ℝ)|) * t) := by
  rw [norm_mul, norm_pow, Complex.norm_natCast, Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro i _
  rw [norm_mul, Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

/-- A nonzero constant cannot be cancelled by the exponentials of nonzero
algebraic numbers with simultaneously Galois-invariant integer weights. -/
theorem weighted_ne (z : ι → AlgNumbers) (w : ι → ℤ) (hz : ∀ i, z i ≠ 0)
    (hs : ∀ σ : Gamma, ∃ e : Equiv.Perm ι, (∀ i, σ (z i) = z (e i)) ∧ ∀ i, w i = w (e i))
    {A : ℤ} (hA : A ≠ 0) : (A:ℂ) + ∑ i, (w i:ℂ) * Complex.exp (z i) ≠ 0 := by
  intro hzero
  obtain ⟨f,hf,hr⟩ := annihilator z hz
  obtain ⟨D,hD,hi⟩ := integral_eval z w hs
  obtain ⟨c,hc⟩ := LindemannWeierstrass.exp_polynomial_approx f hf
  obtain ⟨N,hN⟩ := eventually_atTop.mp (factorial_saving D f.natDegree
    (∑ i, |(w i:ℝ)|) c)
  obtain ⟨p,hp0,hp⟩ := Nat.exists_infinite_primes
    (N + (f.eval 0).natAbs + A.natAbs + D + 1)
  obtain ⟨a,ha,g,hg,hbound⟩ := hc p (by omega) hp
  let m := p * f.natDegree
  obtain ⟨b,hb⟩ := hi g m (hg.trans (Nat.sub_le _ _))
  have hlow := int_lower (aux_ne hp (by omega) hD (by omega) hA ha m b)
  have he : ∀ i, ‖(a:ℂ) * Complex.exp (z i) - p * aeval (z i:ℂ) g‖ ≤
      c^p / (p-1).factorial := by
    intro i
    simpa only [zsmul_eq_mul, nsmul_eq_mul] using hbound (hr i)
  have hhigh := (weighted_bound z w D m p a g _ he).trans_lt (hN p (by omega))
  have hid : (D:ℂ)^m * ∑ i, (w i:ℂ) * ((a:ℂ) * Complex.exp (z i) - p * aeval (z i:ℂ) g) =
      -(((D:ℤ)^m * (a*A) + p*b : ℤ) : ℂ) := by
    have hx : ∀ i, (w i:ℂ) * ((a:ℂ) * Complex.exp (z i) - p * aeval (z i:ℂ) g) =
        a * ((w i:ℂ) * Complex.exp (z i)) - p * ((w i:ℂ) * aeval (z i:ℂ) g) := by
      intro i
      ring
    simp_rw [hx]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      eq_neg_of_add_eq_zero_right hzero]
    push_cast
    rw [← hb]
    ring
  rw [hid, norm_neg] at hhigh
  exact hhigh.not_ge hlow

end OddZeta.LogTwo
end

/-! ## The unique odd term in the expansion over conjugate subsets (§4) -/

noncomputable section
namespace OddZeta.LogTwo

open Filter Finset Polynomial

variable {ι : Type} [Fintype ι]

/-- Zero exponents can be grouped even when subset sums collide. One odd term
of weight one and even weights elsewhere ensure a nonzero constant. -/
theorem with_zero (z : ι → AlgNumbers) (w : ι → ℤ)
    (hs : ∀ σ : Gamma, ∃ e : Equiv.Perm ι, (∀ i, σ (z i) = z (e i)) ∧ ∀ i, w i = w (e i))
    (j : ι) (hj : z j = 0) (hw : w j = 1) (he : ∀ i, i ≠ j → 2 ∣ w i) :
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
    rw [show w j'.val = 1 from hw, show (∑ i : U, w i.val) = 0 from ha] at hh
    rw [eq_neg_of_add_eq_zero_right hh] at h2
    norm_num at h2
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
  exact weighted_ne (fun i : V => z i.val) (fun i => w i.val) (fun i => i.property) hv ha

/-- The factor at a single conjugate is 1 − 2 exp(−x). The full product is
nonzero by the preceding result, since its empty-subset coefficient is one. -/
theorem conjugate_product (x : ι → AlgNumbers)
    (h : ∀ σ : Gamma, ∃ e : Equiv.Perm ι, ∀ i, σ (x i) = x (e i)) :
    (∏ i, (1 + (-2:ℂ) * Complex.exp (-(x i:ℂ)))) ≠ 0 := by
  classical
  let z := fun t : Finset ι => ∑ i ∈ t, -(x i)
  let w := fun t : Finset ι => (-2:ℤ)^t.card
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
    refine with_zero z w hs ∅ (by simp [z]) (by simp [w]) ?_
    intro t ht
    exact (show (2:ℤ) ∣ -2 by norm_num).trans
      (dvd_pow_self _ (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr ht)))
  rw [Finset.prod_one_add, powerset_univ]
  convert h0 using 2
  rename_i t ht
  unfold w z
  rw [prod_mul_distrib, prod_const]
  have hs' : (↑(∑ i ∈ t, -(x i)) : ℂ) = ∑ i ∈ t, -(x i:ℂ) := by simp
  rw [hs', Complex.exp_sum]
  push_cast
  rfl

end OddZeta.LogTwo
end

/-! ## Transcendence of log 2 for the unconditional grid theorems (§4) -/

noncomputable section
namespace OddZeta.LogTwo

open Filter Finset Polynomial

/-- A nonzero factor at every root of the minimal polynomial excludes the
value two for the exponential of any algebraic number. -/
theorem exp_ne_two (a : AlgNumbers) : Complex.exp a ≠ 2 := by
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
  have hh := conjugate_product (fun i : U => i.val) he
  intro hx
  apply hh
  apply Finset.prod_eq_zero (mem_univ (⟨a,ha⟩ : U))
  change (1:ℂ) + -2 * Complex.exp (-(a:ℂ)) = 0
  rw [Complex.exp_neg, hx]
  norm_num

/-- A special case of Hermite–Lindemann, derived here from the polynomial
approximation lemma and elementary Galois descent. -/
theorem transcendental : Transcendental ℚ (Real.log 2) := by
  intro h
  have hc : IsAlgebraic ℚ ((Real.log 2:ℝ):ℂ) := by
    obtain ⟨p,hp,he⟩ := h
    refine ⟨p,hp,?_⟩
    change aeval ((IsScalarTower.toAlgHom ℚ ℝ ℂ) (Real.log 2)) p = 0
    rw [aeval_algHom, AlgHom.comp_apply, he, map_zero]
  let a : AlgNumbers := ⟨((Real.log 2:ℝ):ℂ), mem_algebraicClosure_iff.mpr hc⟩
  apply exp_ne_two a
  change Complex.exp ((Real.log 2:ℝ):ℂ) = 2
  rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]
  norm_num

end OddZeta.LogTwo
end

#lint+ docBlameThm
