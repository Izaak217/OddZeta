module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
public import Mathlib.Basic.Real.Basic
public import OddZeta.Expansion
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.Data.Nat.Cast.Order.Field
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.FunProp
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-! # OddZeta.Equidistribution · v0.2.0 -/

@[expose] public section

/-! ## An explicit translated rational mesh on both parity classes (§4) -/

namespace OddZeta.Asym

open Filter

/-- The standard rational approximations can be selected with unbounded denominator. -/
theorem unbounded_den {a : ℝ} (ha : Irrational a) (N : ℕ) :
    ∃ q : ℚ, N ≤ q.den ∧ |a - q| < 1/(q.den:ℝ)^2 := by
  by_contra! h
  apply Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational ha
  let B := ⌈(|a|+1)*N⌉
  apply Set.Finite.of_injOn (f := fun q : ℚ => (q.num,q.den))
    _ _ ((Set.finite_Icc (-B) B).prod (Set.finite_Iic N))
  · intro q hq
    change |a - q| < 1/(q.den:ℝ)^2 at hq
    have hN : q.den ≤ N := le_of_not_gt fun ht => not_lt.mpr (h q ht.le) hq
    have hd : (1:ℝ) ≤ q.den := by exact_mod_cast q.den_pos
    have hq' : |a-q| < 1 := hq.trans_le ((div_le_one (by positivity)).mpr (one_le_pow₀ hd))
    have hp : |(q:ℝ)| ≤ |a| + 1 := by
      rw [show (q:ℝ) = a - (a - q) by ring]
      exact (abs_sub _ _).trans (by gcongr)
    have hb : |(q.num:ℝ)| ≤ (B:ℝ) := by
      calc
        _ = |(q:ℝ)| * q.den := by
          rw [Rat.cast_def, abs_div, abs_of_nonneg (show 0 ≤ (q.den:ℝ) by positivity)]
          exact (div_mul_cancel₀ _ (by exact_mod_cast q.den_pos.ne')).symm
        _ ≤ (|a|+1)*N := by gcongr
        _ ≤ _ := Int.le_ceil _
    have hb' : |q.num| ≤ B := by exact_mod_cast hb
    exact ⟨abs_le.mp hb', hN⟩
  · intro p _ q _ hpq
    exact Rat.ext (congrArg Prod.fst hpq) (congrArg Prod.snd hpq)

/-- Multiplication by a reduced numerator permutes all residues. -/
theorem permute_residue (q : ℚ) (v : ℤ) :
    ∃ j : ℕ, j < q.den ∧ ∃ z : ℤ, (j:ℤ) * q.num = v + q.den * z := by
  have hp : (0:ℤ) < q.den := by exact_mod_cast q.den_pos
  have hc : IsCoprime q.num (q.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact q.reduced
  obtain ⟨a,b,h⟩ := hc
  let j := (a*v) % (q.den : ℤ)
  have hj : 0 ≤ j := Int.emod_nonneg _ hp.ne'
  refine ⟨j.toNat, ?_, -(b*v + (a*v/(q.den : ℤ))*q.num), ?_⟩
  · exact Int.toNat_lt hj |>.mpr (Int.emod_lt_of_pos _ hp)
  · rw [Int.toNat_of_nonneg hj]
    have e := Int.emod_add_mul_ediv (a*v) (q.den : ℤ)
    unfold j
    linear_combination q.num * e + v * h

/-- Any translate of the mesh contains a representative between 3/2 and
5/2 units from an integer in the positive direction. -/
theorem mesh (q : ℚ) (b : ℝ) :
    ∃ j : ℕ, j < q.den ∧ ∃ z : ℤ, 3/2 ≤ (q.den:ℝ) * (b + j*q - z) ∧
      (q.den:ℝ) * (b + j*q - z) ≤ 5/2 := by
  obtain ⟨j,hj,z,hz⟩ := permute_residue q (2 - round ((q.den:ℝ)*b))
  have h := congrArg (Int.cast : ℤ → ℝ) hz
  push_cast at h
  have he : (q.den:ℝ) * (b + j*q - z) =
      2 + ((q.den:ℝ)*b - round ((q.den:ℝ)*b)) := by
    have hd : (q.den:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
    rw [Rat.cast_def]
    field_simp
    linarith
  refine ⟨j,hj,z,?_⟩
  rw [he]
  obtain ⟨h1,h2⟩ := abs_le.mp (abs_sub_round ((q.den:ℝ)*b))
  constructor <;> linarith

/-- The displacement after replacing an irrational step by a rational one. -/
theorem mesh_error {a : ℝ} (q : ℚ) (hq : |a-q| < 1/(q.den:ℝ)^2)
    {j : ℕ} (hj : j < q.den) : |(q.den:ℝ) * (j*(a-q))| < 1 := by
  have hd : 0 < (q.den:ℝ) := Nat.cast_pos.mpr q.den_pos
  rw [abs_mul, abs_mul, abs_of_pos hd, abs_of_nonneg (Nat.cast_nonneg _)]
  calc
    _ ≤ (q.den : ℝ) * (q.den * |a-q|) := by gcongr
    _ < q.den * (q.den * (1/(q.den:ℝ)^2)) := by gcongr
    _ = 1 := by field_simp

/-- Stability of the translated mesh under a final perturbation smaller
than half a mesh spacing. The interval meets the specified parity. -/
theorem mesh_row {a b : ℝ} (q : ℚ) (hq : |2*a-q| < 1/(q.den:ℝ)^2)
    (g : ℕ → ℝ) (hg : ∀ n : ℕ, q.den ≤ n →
      |(n:ℝ) * (g n - (a*n+b))| < 1/2)
    (hq4 : 4 ≤ q.den) (p : ℕ) (hp : p < 2) :
    ∃ n : ℕ, q.den ≤ n ∧ n < 3*q.den ∧ n%2 = p ∧ Int.fract (g n) < 4/(q.den:ℝ) := by
  let u := if q.den % 2 = p then q.den else q.den+1
  have hu : q.den ≤ u ∧ u ≤ q.den+1 ∧ u%2 = p := by unfold u; split <;> omega
  obtain ⟨j,hj,z,h1,h2⟩ := mesh q (a*u+b)
  let n := u+2*j
  have hn : q.den ≤ n := by unfold n; omega
  have hn' : n < 3*q.den := by unfold n; omega
  have hn'' : n % 2 = p := by unfold n; omega
  have e1 := mesh_error q hq hj
  have e2 : |(q.den:ℝ) * (g n - (a*n+b))| < 1/2 := by
    refine lt_of_le_of_lt ?_ (hg n hn)
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ (q.den:ℝ) by positivity),
      abs_of_nonneg (show 0 ≤ (n:ℝ) by positivity)]
    gcongr
  have hsum : (q.den:ℝ) * (g n - z) = (q.den:ℝ) * (a*u+b + j*q - z) +
      (q.den:ℝ) * (j*(2*a-q)) + (q.den:ℝ) * (g n - (a*n+b)) := by
    unfold n
    push_cast
    ring
  obtain ⟨ha,hb⟩ := abs_lt.mp e1
  obtain ⟨hc,hd⟩ := abs_lt.mp e2
  have h3 : 0 < (q.den:ℝ) * (g n - z) := by linarith only [h1,ha,hc,hsum]
  have h4 : (q.den:ℝ) * (g n - z) < 4 := by linarith only [h2,hb,hd,hsum]
  have hpos : 0 < (q.den:ℝ) := Nat.cast_pos.mpr q.den_pos
  have hx := pos_of_mul_pos_right h3 hpos.le
  have hlt : g n - z < 4/(q.den:ℝ) := (lt_div_iff₀ hpos).mpr (by rwa [mul_comm])
  have hlt' := hlt.trans_le ((div_le_one hpos).mpr (by exact_mod_cast hq4))
  refine ⟨n,hn,hn',hn'',?_⟩
  rwa [← Int.fract_sub_intCast (g n) z, Int.fract_eq_self.mpr ⟨hx.le,hlt'⟩]

end OddZeta.Asym

/-! ## The real distance to the integer lattice (§4) -/

namespace OddZeta

/-- Distance to the nearest integer, measured in the real line. -/
noncomputable def distZ (x : ℝ) : ℝ := |x - (round x : ℤ)|

/-- The distance is no larger than the error at any specified integer. -/
theorem distZ_le (x : ℝ) (p : ℤ) : distZ x ≤ |x - p| := round_le x p

/-- The elementary bounds on the distance. -/
theorem distZ_bounds (x : ℝ) : 0 ≤ distZ x ∧ distZ x ≤ 1/2 :=
  ⟨abs_nonneg _, abs_sub_round x⟩

end OddZeta

/-! ## Independence of the slopes at distinct orders (§4) -/

namespace OddZeta.Asym

open Real Finset Polynomial

/-- A scaled power of a transcendental real number is transcendental. -/
theorem scaled_power {x : ℝ} (h : Transcendental ℚ x) {a : ℚ} (ha : a ≠ 0)
    {k : ℕ} (hk : 0 < k) : Transcendental ℚ ((a:ℝ)*x^k) := by
  intro alg
  apply h.pow hk
  have he := alg.smul a⁻¹
  rwa [Rat.smul_def, Rat.cast_inv, inv_mul_cancel_left₀ (Rat.cast_ne_zero.mpr ha)] at he

/-- The coefficient of each power is rational and strictly positive. -/
def rationalSlope (k : ℕ) : ℚ :=
  8 * 4^k / (5 * (k+2).factorial : ℚ)

/-- Exact rational multiple of the kth power of log 2. -/
theorem slope_eq (k : ℕ) :
    kappa k = (rationalSlope k : ℝ) * (log 2)^k := by
  rw [kappa_eq, center, rationalSlope]
  push_cast
  ring

/-- Nonvanishing of the rational multiplier. -/
theorem rationalSlope_ne (k : ℕ) : rationalSlope k ≠ 0 := by
  unfold rationalSlope
  have hp : ((k+2).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact div_ne_zero (by positivity) (mul_ne_zero (by norm_num) hp)

/-- Application of the classical transcendence of log 2 at one order. -/
theorem slope_transcendental (h : Transcendental ℚ (log 2)) {k : ℕ} (hk : 0 < k) :
    Transcendental ℚ (kappa k) := by
  rw [slope_eq]
  exact scaled_power h (rationalSlope_ne k) hk

/-- The basic family of monomials, allowing zero as one exponent. -/
theorem independent_powers {ι : Type} [Fintype ι] {k : ι → ℕ} (hk : Function.Injective k)
    {q : ι → ℚ} (hq : ∀ i, q i ≠ 0) {x : ℝ} (hx : Transcendental ℚ x) :
    LinearIndependent ℚ (fun i => (q i : ℝ) * x^(k i)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  let p : ℚ[X] := ∑ j, C (a j * q j) * X^(k j)
  have he : aeval x p = 0 := by
    have hc (q : ℚ) : algebraMap ℚ ℝ q = (q : ℝ) := rfl
    unfold p
    simp only [map_sum, map_mul, map_pow, aeval_C, aeval_X, hc,
      Rat.smul_def, mul_assoc] at ha ⊢
    exact ha
  have hp : p = 0 := by
    by_contra ne
    exact hx ⟨p, ne, he⟩
  have hi : p.coeff (k i) = a i * q i := by
    unfold p
    rw [finsetSum_coeff, sum_eq_single_of_mem i (mem_univ i)]
    · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
    · intro j _ hji
      rw [coeff_C_mul_X_pow, ite_eq_right (hk.ne (Ne.symm hji))]
  rw [hp, coeff_zero] at hi
  exact (mul_eq_zero.mp hi.symm).resolve_right (hq i)

/-- All slopes at distinct orders, together with the constant coordinate. -/
theorem slopes_independent {ι : Type} [Fintype ι] {k : ι → ℕ} (hk : Function.Injective k)
    (hp : ∀ i, 0 < k i) (h : Transcendental ℚ (log 2)) :
    LinearIndependent ℚ (fun i : Option ι => i.elim 1 (fun j => kappa (k j))) := by
  let m := fun i : Option ι => i.elim 0 k
  let q := fun i : Option ι => i.elim 1 (fun j => rationalSlope (k j))
  have hm : Function.Injective m := by
    rintro (_ | i) (_ | j) e
    · rfl
    · exact ((hp j).ne e).elim
    · exact ((hp i).ne' e).elim
    · exact congrArg some (hk e)
  have hq : ∀ i, q i ≠ 0 := by
    rintro (_ | i)
    · exact one_ne_zero
    · exact rationalSlope_ne _
  convert independent_powers hm hq h using 1
  funext i
  rcases i with (_ | j)
  · simp [m, q]
  · exact slope_eq _

/-- The common difference on either parity at order seven is irrational. -/
theorem parity_irrational (h : Transcendental ℚ (log 2)) : Irrational (2 * kappa 4) := by
  simpa using (slope_transcendental h (by decide : 0 < 4)).irrational.natCast_mul
    (by decide : (2:ℕ) ≠ 0)

end OddZeta.Asym

/-! ## Infinitely many improvements on each parity (§4) -/

namespace OddZeta.Asym

open Filter
open scoped Topology

/-- The prediction is accurate within half a grid spacing on sufficiently large rows. -/
theorem half_spacing :
    ∀ᶠ n : ℕ in atTop, |(n:ℝ) * ((phase n : ℝ) - (kappa 4*n + lambda 4))| < 1/2 := by
  have h := (phase_error 2).mul_n.limit.abs
  rw [abs_zero] at h
  exact h.eventually (gt_mem_nhds (by norm_num))

variable {u : ℕ → ℝ}

/-- The minimum-over-a-block selection can be replaced by the direct mesh witness. -/
theorem Seventh.gain_rows (h : Seventh u) (hi : Irrational (2*kappa 4))
    (p : ℕ) (hp : p < 2) :
    ∃ᶠ n : ℕ in atTop, n%2 = p ∧ 1/(n:ℝ) < u n - predicted n ∧
      u n - predicted n < 14/(n:ℝ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (half_spacing.and h.sign)
  apply frequently_atTop.mpr
  intro A
  obtain ⟨q,hq,he⟩ := unbounded_den hi (N+A+4)
  obtain ⟨n,hn,hn',hp',hf⟩ := mesh_row (b := lambda 4) q he (fun n => phase n)
    (fun m hm => (hN m (by omega)).1) (by omega) p hp
  have hs := (hN n (by omega)).2
  have hn0 : 0 < n := by omega
  refine ⟨n,by omega,hp',?_⟩
  exact gain_constant (u n) (predicted n) (Int.fract (phase n : ℝ)) (n:ℝ) (q.den:ℝ)
    (Nat.cast_pos.mpr hn0) (Nat.cast_pos.mpr q.den_pos) (by exact_mod_cast hn')
    (Int.fract_nonneg _) hf hs.1 hs.2

/-- Two-sided improvement after the integer correction, with strict constants. -/
theorem Seventh.gain (h : Seventh u) (ht : Transcendental ℚ (Real.log 2))
    (x : ℝ) (R Q : ℕ → ℝ) (hQ : ∀ n : ℕ, 0 < n → 0 < Q n)
    (hu : ∀ n : ℕ, 0 < n → u n = (-1:ℝ)^n * Q n * (x - R n))
    (p : ℕ) (hp : p < 2) :
    ∃ᶠ n : ℕ in atTop, n%2 = p ∧
      1/((n:ℝ)*Q n) < (-1:ℝ)^n * (x - R n - (-1:ℝ)^n * predicted n / Q n) ∧
      (-1:ℝ)^n * (x - R n - (-1:ℝ)^n * predicted n / Q n) < 14/((n:ℝ)*Q n) := by
  apply frequently_atTop.mpr
  intro A
  obtain ⟨n,hn,hp',hl,hr⟩ := frequently_atTop.mp
    (h.gain_rows (parity_irrational ht) p hp) (A+1)
  have hn' : 0 < n := by omega
  have hq := hQ n hn'
  have he : (-1:ℝ)^n * (x - R n - (-1:ℝ)^n * predicted n / Q n) =
      (u n - predicted n) / Q n := by
    rw [hu n hn', mul_sub, ← mul_div_assoc, ← mul_assoc, ← pow_add,
      ← two_mul, pow_mul, show (-1:ℝ)^2 = 1 by norm_num, one_pow]
    field_simp
  refine ⟨n,by omega,hp',?_⟩
  rw [he, div_mul_eq_div_div, div_mul_eq_div_div]
  exact ⟨div_lt_div_of_pos_right hl hq, div_lt_div_of_pos_right hr hq⟩

end OddZeta.Asym

/-! ## Asymptotic density one from the spacing of rejected rows (§4) -/

namespace OddZeta.Asym

open Filter Finset
open scoped Topology

/-- Decidability uses only ordered rational arithmetic. -/
instance passDecidable : DecidablePred Pass := fun n => by unfold Pass; infer_instance

/-- Number of successes among the first N rows of a fixed parity. -/
def successes (p N : ℕ) : ℕ := ((range N).filter (fun j => Pass (2*j+p))).card

/-- A radius containing every rejected affine phase around an integer. -/
noncomputable def rejectRadius (n : ℕ) : ℝ :=
  |(phase n:ℝ) - (kappa 4*n + lambda 4)| + 2/(n:ℝ)

/-- Rejected affine phases converge to the integer lattice. -/
theorem reject_bound (n : ℕ) (h : ¬Pass n) :
    |kappa 4*n + lambda 4 - (predicted n + 1 : ℤ)| ≤ rejectRadius n := by
  rw [pass_iff, not_le] at h
  have hf := Int.fract_lt_one (phase n : ℝ)
  rw [← predicted_eq] at h hf
  unfold rejectRadius
  push_cast
  apply abs_le.mpr
  obtain ⟨h1,h2⟩ := abs_le.mp (le_refl |(phase n:ℝ) - (kappa 4*n + lambda 4)|)
  constructor <;> linarith [show (0:ℝ) ≤ 2 / n by positivity]

/-- The rejection radius tends to zero. -/
theorem reject_limit : Tendsto rejectRadius atTop (𝓝 0) := by
  have h := (phase_error 1).limit.abs.add
    ((tendsto_one_div_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0)).const_mul 2)
  unfold rejectRadius
  simpa only [abs_zero, mul_zero, add_zero, mul_one_div] using h

/-- Two failures eventually cannot have a prescribed positive gap. -/
theorem separated (h : Irrational (kappa 4)) (d : ℕ) (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ¬Pass n → Pass (n+d) := by
  have he := reject_limit.add (reject_limit.comp (tendsto_add_atTop_nat d))
  rw [zero_add] at he
  have hp : 0 < distZ (d*kappa 4) := abs_pos.mpr
    (sub_ne_zero.mpr ((h.natCast_mul hd.ne').ne_int _))
  filter_upwards [he.eventually (gt_mem_nhds hp)] with n hn
  intro h1
  by_contra h2
  have hh : rejectRadius n + rejectRadius (n+d) < distZ (d*kappa 4) := hn
  apply not_le.mpr hh
  refine (distZ_le _ ((predicted (n+d)+1)-(predicted n+1))).trans ?_
  rw [Int.cast_sub, show (d:ℝ)*kappa 4 -
      (((predicted (n+d)+1 : ℤ):ℝ) - ((predicted n+1 : ℤ):ℝ)) =
      (kappa 4*↑(n+d) + lambda 4 - (predicted (n+d)+1 : ℤ)) -
        (kappa 4*n + lambda 4 - (predicted n+1 : ℤ)) by push_cast; ring]
  exact (abs_sub _ _).trans ((add_le_add (reject_bound _ h2)
    (reject_bound _ h1)).trans (le_of_eq (add_comm _ _)))

/-- Every fixed-length late block contains at most one rejection. -/
theorem late_block (h : Irrational (kappa 4)) (q : ℕ) :
    ∃ M : ℕ, ∀ i j : ℕ, M ≤ i → i < j → j < i+q → ¬Pass i → Pass j := by
  have he : ∀ᶠ n : ℕ in atTop, ∀ d ∈ range q, 0 < d → ¬Pass n → Pass (n+d) := by
    apply (eventually_all_finset _).mpr
    intro d _
    by_cases hd : 0 < d
    · exact (separated h d hd).mono fun _ hn _ => hn
    · exact Eventually.of_forall fun _ h' => (hd h').elim
  obtain ⟨M,hM⟩ := eventually_atTop.mp he
  refine ⟨M,fun i j hi hij hj hp => ?_⟩
  simpa only [Nat.add_sub_of_le hij.le] using hM i hi (j-i) (mem_range.mpr
    (by omega)) (by omega) hp

/-- Quotient bins give the upper bound on the number of failures. -/
theorem failure_count (h : Irrational (kappa 4)) (p : ℕ) {q : ℕ} (hq : 0 < q) :
    ∃ M : ℕ, ∀ N : ℕ, N ≤ successes p N + (M+N/q+1) := by
  obtain ⟨M,hM⟩ := late_block h (2*q)
  refine ⟨M,fun N => ?_⟩
  let B := (range N).filter fun j => ¬Pass (2*j+p)
  let f := fun j : ℕ => if j < M then j else M+j/q
  have hi : ∀ i ∈ B, ∀ j ∈ B, i < j → f i ≠ f j := by
    intro i hi j hj hij he
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    by_cases hmi : i < M
    · have hn : 0 ≤ j/q := Nat.zero_le _
      unfold f at he
      split_ifs at he <;> omega
    have hmj : ¬j < M := by omega
    simp only [f, ite_eq_right hmi, ite_eq_right hmj, Nat.add_right_inj] at he
    have hd := Nat.div_add_mod i q
    rw [he] at hd
    have hd' := Nat.div_add_mod j q
    have h' := Nat.mod_lt j hq
    exact hj' (hM (2*i+p) (2*j+p) (by omega) (by omega) (by omega) hi')
  have hb : B.card ≤ (range (M+N/q+1)).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro i hi
      have hn := Nat.div_le_div_right (mem_range.mp (mem_filter.mp hi).1).le (c := q)
      have hn' : 0 ≤ N/q := Nat.zero_le _
      apply mem_range.mpr
      unfold f
      split <;> omega
    · intro i hi' j hj he
      exact le_antisymm (le_of_not_gt (fun h' => hi j hj i hi' h' he.symm))
        (le_of_not_gt (fun h' => hi i hi' j hj h' he))
  rw [card_range] at hb
  have he : successes p N + B.card = N := by
    unfold successes B
    rw [card_filter_add_card_filter_not, card_range]
  omega

/-- Relative density of passing rows on either parity. No uniform
distribution theorem is required for this assertion. -/
theorem passing_density (h : Transcendental ℚ (Real.log 2)) (p : ℕ) :
    Tendsto (fun N : ℕ => (successes p N:ℝ) / N) atTop (𝓝 1) := by
  have hi := (slope_transcendental h (by decide : 0 < 4)).irrational
  have ht : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  apply Metric.tendsto_atTop.mpr
  intro δ hδ
  obtain ⟨q,hq,hq'⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (ht.eventually (gt_mem_nhds (by positivity : (0:ℝ) < δ/2)))).exists
  obtain ⟨M,hM⟩ := failure_count hi p hq
  have he := ht.const_mul ((M:ℝ)+1)
  rw [mul_zero] at he
  refine eventually_atTop.mp ?_
  filter_upwards [he.eventually (gt_mem_nhds (by positivity : (0:ℝ) < δ/2)),
    eventually_gt_atTop (0:ℕ)] with N hn hn'
  have hs : (successes p N:ℝ) ≤ N := by
    have hle : successes p N ≤ N := (card_filter_le _ _).trans_eq (card_range _)
    exact_mod_cast hle
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr hn'
  have hl : (N:ℝ) ≤ successes p N + ((M:ℝ)+↑(N/q)+1) := by exact_mod_cast hM N
  have hd := Nat.cast_div_le (α := ℝ) (m := N) (n := q)
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg
    (sub_nonneg.mpr ((div_le_one hp).mpr hs))]
  calc
    _ ≤ ((M:ℝ)+1)*(1/N) + 1/(q:ℝ) := by
      have hb : (N:ℝ) - successes p N ≤ (M:ℝ)+1+(N:ℝ)/q := by linarith
      have hz := div_le_div_of_nonneg_right hb hp.le
      rw [sub_div, div_self hp.ne', add_div, div_right_comm, div_self hp.ne'] at hz
      rwa [mul_one_div]
    _ < _ := by linarith

end OddZeta.Asym

/-! ## Weyl criterion for the finite-dimensional torus (§4) -/

namespace OddZeta.Asym

open Finset Filter MeasureTheory UnitAddTorus
open scoped Topology

variable {ι : Type} [Fintype ι]

/-- The product of normalized Haar probabilities, one for each coordinate. -/
noncomputable abbrev haar (ι : Type) [Fintype ι] : Measure (UnitAddTorus ι) :=
  Measure.pi (fun _ : ι => (AddCircle.haarAddCircle : Measure UnitAddCircle))

/-- Uniform distribution in the continuous-test formulation. -/
def Uniform (z : ℕ → UnitAddTorus ι) : Prop :=
  ∀ f : C(UnitAddTorus ι, ℂ),
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ • ∑ j ∈ range N, f (z j)) atTop
      (𝓝 (∫ x, f x ∂haar ι))

/-- Every continuous test on this torus is integrable. -/
theorem continuous_integrable (f : C(UnitAddTorus ι, ℂ)) :
    Integrable f (haar ι) :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [Fintype ι] in
/-- A uniform bound on the error between any two empirical averages. -/
theorem sample_bound (z : ℕ → UnitAddTorus ι) (f g : C(UnitAddTorus ι, ℂ))
    {N : ℕ} (hn : 0 < N) :
    dist ((N:ℝ)⁻¹ • ∑ j ∈ range N, f (z j))
      ((N:ℝ)⁻¹ • ∑ j ∈ range N, g (z j)) ≤ dist f g := by
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, ← sum_sub_distrib,
    norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc
    _ ≤ (N:ℝ)⁻¹ * ∑ _j ∈ range N, ‖f-g‖ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact norm_sum_le_of_le _ (fun j _ => (f-g).norm_coe_le_norm (z j))
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity)]

/-- Continuity of integration for the uniform norm. -/
theorem haar_bound (f g : C(UnitAddTorus ι, ℂ)) :
    dist (∫ x, f x ∂haar ι) (∫ x, g x ∂haar ι) ≤ dist f g := by
  rw [dist_eq_norm, dist_eq_norm, ← integral_sub (continuous_integrable f)
    (continuous_integrable g)]
  have h : ∀ᵐ x ∂haar ι, ‖f x - g x‖ ≤ ‖f-g‖ :=
    Eventually.of_forall (fun x => (f-g).norm_coe_le_norm x)
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const h

/-- From characters to finite trigonometric polynomials. -/
theorem span_limit (z : ℕ → UnitAddTorus ι)
    (h : ∀ a : ι → ℤ, Tendsto
      (fun N : ℕ => (N:ℝ)⁻¹ • ∑ j ∈ range N, mFourier a (z j))
      atTop (𝓝 (∫ x, mFourier a x ∂haar ι)))
    (f : C(UnitAddTorus ι, ℂ)) (hf : f ∈ Submodule.span ℂ (Set.range mFourier)) :
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ • ∑ j ∈ range N, f (z j)) atTop
      (𝓝 (∫ x, f x ∂haar ι)) := by
  induction hf using Submodule.span_induction with
  | mem _ ha => obtain ⟨a,rfl⟩ := ha; exact h a
  | zero => simp
  | add f g _ _ hf hg =>
    simp only [ContinuousMap.add_apply, sum_add_distrib, smul_add,
      integral_add (continuous_integrable f) (continuous_integrable g)]
    exact hf.add hg
  | smul a f _ hf =>
    simp only [ContinuousMap.smul_apply, ← Finset.smul_sum, smul_comm _ a,
      integral_smul]
    exact hf.const_smul a

/-- A sequence on the torus is uniformly distributed as soon as the
empirical averages of all characters tend to their Haar means. -/
theorem weyl (z : ℕ → UnitAddTorus ι)
    (h : ∀ a : ι → ℤ, Tendsto
      (fun N : ℕ => (N:ℝ)⁻¹ • ∑ j ∈ range N, mFourier a (z j))
      atTop (𝓝 (∫ x, mFourier a x ∂haar ι))) : Uniform z := by
  intro f
  have hf : f ∈ (Submodule.span ℂ (Set.range mFourier)).topologicalClosure := by
    rw [span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  let V : Submodule ℂ C(UnitAddTorus ι, ℂ) := Submodule.span ℂ (Set.range mFourier)
  have hh : f ∈ closure (V : Set C(UnitAddTorus ι, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe]
    exact hf
  apply Metric.tendsto_atTop.mpr
  intro δ hδ
  have hd : 0 < δ/3 := by positivity
  obtain ⟨g,hg,hfg⟩ := Metric.mem_closure_iff.mp hh _ hd
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (span_limit z h g hg) _ hd
  refine ⟨N+1,fun n hn => ?_⟩
  refine (dist_triangle4 _ ((n:ℝ)⁻¹ • ∑ j ∈ range n, g (z j))
    (∫ x, g x ∂haar ι) _).trans_lt ?_
  have hi := sample_bound z f g (by omega : 0 < n)
  have hj := hN n (by omega)
  have hk := haar_bound g f
  rw [dist_comm g f] at hk
  linarith

end OddZeta.Asym

/-! ## Fourier characters of affine phases on progressions (§4) -/

namespace OddZeta.Asym

open Finset UnitAddTorus MeasureTheory

/-- Character of the additive real line normalized to have period one. -/
noncomputable def wave (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

/-- Its norm is one. -/
theorem wave_norm (x : ℝ) : ‖wave x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- Value at zero. -/
theorem wave_zero : wave 0 = 1 := by simp [wave]

/-- Additivity of the phase. -/
theorem wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  simp only [wave, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

/-- Natural multiples give powers of the character. -/
theorem wave_mul (n : ℕ) (x : ℝ) : wave (n*x) = wave x ^ n := by
  rw [wave,wave, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Only integral arguments give one. -/
theorem wave_integer {x : ℝ} (hx : wave x = 1) : ∃ z : ℤ, x = z := by
  obtain ⟨z,hz⟩ := Complex.exp_eq_one_iff.mp hx
  refine ⟨z,?_⟩
  have hc : 2*(Real.pi:ℂ)*Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  apply Complex.ofReal_injective
  apply mul_right_cancel₀ hc
  push_cast at hz ⊢
  rw [← hz]
  ring

variable {ι : Type} [Fintype ι]

/-- Integer frequency applied to a real phase vector. -/
noncomputable def freq (h : ι → ℤ) (x : ι → ℝ) : ℝ := ∑ i, h i * x i

omit [Fintype ι] in
/-- Reduction of each coordinate modulo the unit lattice. -/
noncomputable def modOne (x : ι → ℝ) : UnitAddTorus ι := fun i => x i

/-- The scalar formula for a multivariate Fourier character. -/
theorem wave_freq (h : ι → ℤ) (x : ι → ℝ) :
    mFourier h (modOne x) = wave (freq h x) := by
  simp only [mFourier, ContinuousMap.coe_mk, modOne, fourier_coe_apply, wave, freq,
    mul_sum, Complex.ofReal_sum, sum_mul, Complex.exp_sum]
  apply prod_congr rfl
  intro i _
  congr 1
  push_cast
  ring

/-- Translation in the argument of a character. -/
theorem character_add (h : ι → ℤ) (x y : UnitAddTorus ι) :
    mFourier h (x+y) = mFourier h x * mFourier h y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, smul_add,
    AddCircle.toCircle_add, Circle.coe_mul, prod_mul_distrib]

/-- A nonconstant character has mean zero, as witnessed by one translation. -/
theorem wave_integral (h : ι → ℤ) (v : ι → ℝ) (hv : wave (freq h v) ≠ 1) :
    (∫ x, mFourier h x ∂haar ι) = 0 := by
  have he := integral_add_right_eq_self (μ := haar ι) (mFourier h) (modOne v)
  simp only [character_add, wave_freq, integral_mul_const] at he
  exact (mul_eq_zero.mp (show (∫ x, mFourier h x ∂haar ι) * (wave (freq h v)-1) = 0 by
    rw [mul_sub, mul_one, he, sub_self])).resolve_right (sub_ne_zero.mpr hv)

/-- Rational independence with the constant forces nonresonance for any
positive modulus, without any independence assumption on the offsets. -/
theorem no_resonance {a : ι → ℝ}
    (ha : LinearIndependent ℚ (fun i : Option ι => i.elim 1 a))
    {h : ι → ℤ} (hh : h ≠ 0) {d : ℕ} (hd : 0 < d) :
    wave (freq h (fun i => d*a i)) ≠ 1 := by
  intro he
  obtain ⟨z,hz⟩ := wave_integer he
  let c := fun i : Option ι => i.elim (-(z:ℚ)) (fun i => (h i:ℚ)*d)
  have hsum : (∑ i : Option ι, c i • i.elim (1:ℝ) a) = 0 := by
    rw [Fintype.sum_option]
    simp only [c, Option.elim_none, Option.elim_some, Rat.smul_def, Rat.cast_neg, Rat.cast_intCast,
      Rat.cast_mul, Rat.cast_natCast, mul_one, mul_assoc]
    exact neg_add_eq_zero.mpr hz.symm
  have hc := Fintype.linearIndependent_iff.mp ha c hsum
  apply hh
  funext i
  have e : (h i:ℚ)*d = 0 := hc (some i)
  exact_mod_cast (mul_eq_zero.mp e).resolve_right (Nat.cast_ne_zero.mpr hd.ne')

end OddZeta.Asym

/-! ## Cesàro estimates for perturbed geometric phases (§4) -/

namespace OddZeta.Asym

open Finset Filter
open scoped Topology

/-- Vanishing of a geometric average for a nontrivial slope. -/
theorem geometric_average {a : ℝ} (ha : wave a ≠ 1) (b : ℝ) :
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ • ∑ n ∈ range N, wave (n*a+b)) atTop (𝓝 0) := by
  have ht : Tendsto (fun N : ℕ => (N:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have he := ht.mul_const (2 / ‖wave a - 1‖)
  rw [zero_mul] at he
  refine squeeze_zero_norm (fun n => ?_) he
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹),
    wave_add, wave_mul, ← sum_mul, geom_sum_eq ha, norm_mul, wave_norm, mul_one, norm_div]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  simpa only [norm_pow, wave_norm, one_pow, norm_one, one_add_one_eq_two] using
    norm_sub_le (wave a ^ n) 1

/-- A pointwise o(1) displacement does not change the limiting mean. -/
theorem perturbed_average {a : ℝ} (ha : wave a ≠ 1) (b : ℝ) (u : ℕ → ℝ)
    (hu : Tendsto (fun n => u n - (n*a+b)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ • ∑ n ∈ range N, wave (u n)) atTop (𝓝 0) := by
  have hw : Continuous wave := by unfold wave; fun_prop
  have h := ((hw.tendsto 0).comp hu).sub_const 1
  rw [wave_zero, sub_self] at h
  have he : Tendsto (fun n => wave (u n) - wave (n*a+b)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    convert tendsto_zero_iff_norm_tendsto_zero.mp h using 1
    funext n
    change _ = ‖wave (u n - (n*a+b)) - 1‖
    have eq : wave (u n) - wave (n*a+b) =
        (wave (u n - (n*a+b)) - 1) * wave (n*a+b) := by
      rw [sub_mul, one_mul, ← wave_add, sub_add_cancel]
    rw [eq, norm_mul, wave_norm, mul_one]
  simpa only [sum_sub_distrib, smul_sub, sub_add_cancel, zero_add] using
    he.cesaro_smul.add (geometric_average ha b)

end OddZeta.Asym

/-! ## Uniform distribution on every fixed infinite progression (§4) -/

namespace OddZeta.Asym

open Finset Filter UnitAddTorus MeasureTheory
open scoped Topology

variable {ι : Type} [Fintype ι]

/-- Fixed progressions preserve nonresonance of the linear part and
convergence to zero of each perturbation. -/
theorem progression_limit {a b : ι → ℝ} {u : ℕ → ι → ℝ}
    (hu : ∀ i, Tendsto (fun n => u n i - (a i*n+b i)) atTop (𝓝 0))
    (h : ι → ℤ) {d : ℕ} (hd : 0 < d) (r : ℕ) :
    Tendsto (fun n : ℕ => freq h (u (d*n+r)) -
      (n * freq h (fun i => d*a i) + freq h (fun i => a i*r+b i))) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => d*n+r) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro n
    exact (Nat.le_mul_of_pos_left _ hd).trans (Nat.le_add_right _ _)
  have he (i : ι) : Tendsto
      (fun n : ℕ => (h i:ℝ) * (u (d*n+r) i - (a i*↑(d*n+r)+b i))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using ((hu i).comp ht).const_mul (h i:ℝ)
  have hs := tendsto_finsetSum univ (fun i _ => he i)
  rw [sum_const_zero] at hs
  convert hs using 1
  funext n
  rw [freq, freq, freq, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  push_cast
  ring

/-- Vector equidistribution modulo one for a perturbed affine progression. -/
theorem affine_uniform {a b : ι → ℝ} {u : ℕ → ι → ℝ}
    (ha : LinearIndependent ℚ (fun i : Option ι => i.elim 1 a))
    (hu : ∀ i, Tendsto (fun n => u n i - (a i*n+b i)) atTop (𝓝 0))
    {d : ℕ} (hd : 0 < d) (r : ℕ) :
    Uniform (fun n => modOne (u (d*n+r))) := by
  apply weyl
  intro h
  by_cases hh : h = 0
  · subst h
    simp only [mFourier_zero, ContinuousMap.one_apply, integral_const, probReal_univ, one_smul]
    exact (tendsto_const_nhds (x := (1:ℂ))).cesaro_smul
  have he := no_resonance ha hh hd
  rw [wave_integral h _ he]
  simp only [wave_freq]
  exact perturbed_average he _ _ (progression_limit hu h hd r)

end OddZeta.Asym

/-! ## Application to all normalized errors (§4) -/

namespace OddZeta.Asym

open Filter Asymptotics
open scoped Topology

/-- The two-correction estimate implies an inverse-linear displacement
from the affine part. -/
theorem affine_error {k : ℕ} {u : ℕ → ℝ}
    (h : Err 2 (fun n => u n - (kappa k*n + lambda k + rho k / n))) :
    Err 1 (fun n => u n - (kappa k*n + lambda k)) := by
  refine ((h.weaken (by decide : 1 ≤ 2)).plus ((Err.basic 1).scale (rho k))).eq ?_
  intro n _
  rw [eps]
  ring

/-- The leading slope is strictly positive at every order. -/
theorem kappa_pos (k : ℕ) : 0 < kappa k := by
  rw [kappa_eq]
  exact div_pos (mul_pos (by norm_num) (pow_pos center_pos k))
    (mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.factorial_pos _)))

/-- Equivalence with the leading linear term in the usual ratio sense. -/
theorem equivalent {k : ℕ} {u : ℕ → ℝ}
    (h : Err 2 (fun n => u n - (kappa k*n + lambda k + rho k / n))) :
    u ~[atTop] (fun n : ℕ => kappa k*n) := by
  have he : Err 0 (fun n => u n - kappa k * n) := by
    refine (((affine_error h).weaken (by decide : 0 ≤ 1)).plus (Err.const (lambda k))).eq ?_
    intro n _
    ring
  have hz : (fun n => eps n^0) =o[atTop] (fun n : ℕ => kappa k*n) := by
    simp only [pow_zero]
    rw [isLittleO_const_mul_right_iff (kappa_pos k).ne']
    exact (isLittleO_const_id_atTop (1:ℝ)).comp_tendsto tendsto_natCast_atTop_atTop
  exact IsBigO.trans_isLittleO he hz

/-- Vector equidistribution from the expansion at distinct orders.
The classical Hermite–Lindemann instance is explicit. -/
theorem joint_uniform {ι : Type} [Fintype ι] {k : ι → ℕ} (hk : Function.Injective k)
    (hp : ∀ i, 0 < k i) (ht : Transcendental ℚ (Real.log 2))
    (u : ℕ → ι → ℝ)
    (hu : ∀ i, Err 2 (fun n => u n i - (kappa (k i) * n + lambda (k i) + rho (k i) / n)))
    {d : ℕ} (hd : 0 < d) (r : ℕ) :
    Uniform (fun n => modOne (u (d*n+r))) :=
  affine_uniform (b := fun i => lambda (k i)) (slopes_independent hk hp ht)
    (fun i => (affine_error (u := fun n => u n i) (hu i)).limit) hd r

/-- Direct form of the application using the kernel and the mean identity. -/
theorem Moments.uniform {w : ℕ → ℝ → ℝ} (M : Moments w)
    {ι : Type} [Fintype ι] {k : ι → ℕ} (hk : Function.Injective k)
    (hp : ∀ i, 0 < k i) (ht : Transcendental ℚ (Real.log 2))
    (u : ℕ → ι → ℝ)
    (hu : ∀ i, ∀ n : ℕ, 0 < n → ((k i+2).factorial:ℝ)*u n i =
      3/2*n*expect w n (g (k i)) - expect w n (deriv (g (k i))))
    {d : ℕ} (hd : 0 < d) (r : ℕ) :
    Uniform (fun n => modOne (u (d*n+r))) :=
  joint_uniform hk hp ht u (fun i => M.asymptotic (hp i) (fun n => u n i) (hu i)) hd r

end OddZeta.Asym

#lint+ docBlameThm
