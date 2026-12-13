module

import Batteries.Tactic.Lint
public import OddZeta.Equidistribution
public import OddZeta.GridPhase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
public import OddZeta.Expansion
public import OddZeta.Counting
public import OddZeta.Quadratic
public import OddZeta.Realizations
public import OddZeta.Minima
public import OddZeta.LogTwo
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic

/-! # OddZeta.JointEstimates · v0.2.0 -/

@[expose] public section

/-! ## Applications to the actual rational corrections (§4) -/

namespace OddZeta.Asym

open Filter Kernel Asymptotics
open scoped Topology

/-- The actual diagonal expansion at order seven. -/
theorem actual_seventh : Seventh (gridPhase 4 0) := phase_expansion (by decide)

/-- The concrete sign inequalities use only the rational predictor. -/
theorem grid_sign :
    ∀ᶠ n : ℕ in atTop, Int.fract (phase n : ℝ) + 1/(n:ℝ) < gridPhase 4 0 n - predicted n ∧
      gridPhase 4 0 n - predicted n < Int.fract (phase n : ℝ) + 2/(n:ℝ) :=
  actual_seventh.sign

/-- The diagonal row with integer correction z. -/
noncomputable def corrected (k n : ℕ) (z : ℤ) : ℝ :=
  R k n n + (-1:ℝ)^n*z/gridSize n

/-- Signed error at every point in the rational grid. -/
theorem corrected_error (k : ℕ) {n : ℕ} (hn : 0 < n) (z : ℤ) :
    (-1:ℝ)^n * (zetaReal (k+3) - corrected k n z) = (gridPhase k 0 n - z) / gridSize n := by
  have hp : (0:ℝ) < gridSize n := Nat.cast_pos.mpr (gridSize_pos hn)
  rw [corrected,gridPhase,Nat.add_zero n,← sub_sub,mul_sub,← mul_div_assoc,← mul_assoc,
    ← pow_add,← two_mul,pow_mul,show (-1:ℝ)^2 = 1 by norm_num,one_pow]
  field_simp

/-- Precisely the nearest-integer distance divided by the grid denominator. -/
theorem grid_best (k : ℕ) {n : ℕ} (hn : 0 < n) :
    IsLeast (Set.range (fun z : ℤ => |zetaReal (k+3) - corrected k n z|))
      (distZ (gridPhase k 0 n) / gridSize n) := by
  have hp : (0:ℝ) < gridSize n := Nat.cast_pos.mpr (gridSize_pos hn)
  have he (z : ℤ) :
      |zetaReal (k+3) - corrected k n z| = |gridPhase k 0 n - z| / gridSize n := by
    have h := congrArg abs (corrected_error k hn z)
    simpa [abs_mul,abs_pow,abs_div,abs_of_pos hp] using h
  refine ⟨⟨round (gridPhase k 0 n),he _⟩,?_⟩
  rintro _ ⟨z,rfl⟩
  dsimp only
  rw [he]
  exact div_le_div_of_nonneg_right (distZ_le _ _) hp.le

/-- The explicit two consecutive corrections strictly bracket the seventh value. -/
theorem grid_bracket :
    ∀ᶠ n : ℕ in atTop, Pass n →
      0 < (-1:ℝ)^n * (zetaReal 7 - corrected 4 n (predicted n)) ∧
      (-1:ℝ)^n * (zetaReal 7 - corrected 4 n (predicted n+1)) < 0 := by
  have h := actual_seventh.bracket (zetaReal 7) (fun n => R 4 n n) (fun n => gridSize n)
    (fun _ hn => Nat.cast_pos.mpr (gridSize_pos hn)) (fun _ _ => rfl)
  simpa only [corrected,Int.cast_add,Int.cast_one] using h

/-- A signed improvement by a factor of order n squared, on either parity. -/
theorem grid_gain (ht : Transcendental ℚ (Real.log 2)) (p : ℕ) (hp : p < 2) :
    ∃ᶠ n : ℕ in atTop, n%2 = p ∧
      1/((n:ℝ)*gridSize n) < (-1:ℝ)^n * (zetaReal 7 - corrected 4 n (predicted n)) ∧
      (-1:ℝ)^n * (zetaReal 7 - corrected 4 n (predicted n)) < 14/((n:ℝ)*gridSize n) := by
  have h := actual_seventh.gain ht (zetaReal 7) (fun n => R 4 n n) (fun n => gridSize n)
    (fun _ hn => Nat.cast_pos.mpr (gridSize_pos hn)) (fun _ _ => rfl) p hp
  simpa only [corrected,sub_add_eq_sub_sub] using h

/-- The leading linear term of the actual phase. -/
theorem grid_equivalent {k : ℕ} (hk : 0 < k) :
    gridPhase k 0 ~[atTop] (fun n : ℕ => kappa k*n) :=
  equivalent (phase_expansion hk)

/-- Joint equidistribution of all distinct orders, also after restricting
to any fixed infinite arithmetic progression. -/
theorem grid_uniform {ι : Type} [Fintype ι] {k : ι → ℕ}
    (hk : Function.Injective k) (hp : ∀ i, 0 < k i)
    (ht : Transcendental ℚ (Real.log 2)) {d : ℕ} (hd : 0 < d) (r : ℕ) :
    Uniform (fun n => modOne (fun i => gridPhase (k i) 0 (d*n+r))) :=
  joint_uniform hk hp ht (fun n i => gridPhase (k i) 0 n)
    (fun i => phase_expansion (hp i)) hd r

end OddZeta.Asym

/-! ## Strict enclosure by the truncated odd logarithm series (§4) -/

namespace OddZeta.Asym

open Filter Finset
open scoped Topology

/-- The exact positive increment of the rational logarithm center. -/
theorem rationalCenter_step (n : ℕ) :
    (rationalCenter (n+1):ℝ) = (rationalCenter n:ℝ) +
      8 / ((3:ℝ)^(2*n+1)*(2*n+1)) := by
  rw [rationalCenter,rationalCenter,sum_range_succ]
  push_cast
  rw [mul_add,add_right_inj,one_div,inv_pow]
  field_simp

/-- Upper envelope from the geometric progression obtained by freezing
the first omitted odd denominator. -/
noncomputable def centerMargin (n : ℕ) : ℝ := 9 / ((3:ℝ)^(2*n+1)*(2*n+1))

/-- The margin shrinks to zero exponentially. -/
theorem centerMargin_limit : Tendsto centerMargin atTop (𝓝 0) := by
  have ht := (geometric_error 1).limit.const_mul 3
  rw [mul_zero] at ht
  refine squeeze_zero (fun n => by unfold centerMargin; positivity) ?_ ht
  intro n
  rw [centerMargin,pow_succ,pow_mul,show (3:ℝ)^2 = 9 by norm_num,one_div,inv_pow]
  field_simp
  linarith

/-- At every finite step the rational value is strictly below the
center, and adding the stated remainder puts it strictly above. -/
theorem rationalCenter_sharp (n : ℕ) :
    0 < center - (rationalCenter n:ℝ) ∧
      center - (rationalCenter n:ℝ) < 9 / ((3:ℝ)^(2*n+1)*(2*n+1)) := by
  let f := fun j => (rationalCenter j:ℝ)
  let g := fun j => f j + centerMargin j
  have hf : Tendsto f atTop (𝓝 center) := tendsto_sub_nhds_zero_iff.mp (rationalCenter_err 1).limit
  have hg : Tendsto g atTop (𝓝 center) := by simpa [g] using hf.add centerMargin_limit
  have hr : StrictMono f := by
    apply strictMono_nat_of_lt_succ
    intro j
    unfold f
    rw [rationalCenter_step]
    exact lt_add_of_pos_right _ (by positivity)
  have hs : StrictAnti g := by
    apply strictAnti_nat_of_succ_lt
    intro j
    unfold g f centerMargin
    rw [rationalCenter_step,show 2*(j+1)+1 = (2*j+1)+2 by omega,pow_add (3:ℝ) (2*j+1) 2]
    push_cast
    rw [add_assoc,add_lt_add_iff_left]
    field_simp
    linarith
  have hl := (hr (Nat.lt_succ_self n)).trans_le (hr.monotone.ge_of_tendsto hf (n+1))
  have hu := (hs.antitone.le_of_tendsto hg (n+1)).trans_lt (hs (Nat.lt_succ_self n))
  refine ⟨sub_pos.mpr hl,?_⟩
  exact sub_lt_iff_lt_add'.mpr hu

end OddZeta.Asym

/-! ## Actual joint discrepancy and the rational phase test (§7) -/

namespace OddZeta.Asym

open Asymptotics Filter Finset Kernel Curve

variable {ι : Type} [Fintype ι]

/-- Joint discrepancy of the actual diagonal phases, uniformly on all supported progressions. -/
theorem grid_discrepancy (C : CoordinateSubspace) (ht : Transcendental ℚ (Real.log 2))
    {k : ι → ℕ} (hi : Function.Injective k) (hk : ∀ i, 0 < k i)
    (S : Finset Nat.Primes) : Discrepancy S (fun n i => gridPhase (k i) 0 n) := by
  classical
  exact discrepancy (b := fun i => Asym.lambda (k i)) C S
    (fun i => (Approx.grid_mem (k i)).1) (slopes_independent hi hk ht)
    (fun n i => gridPhase (k i) 0 n)
    (fun i => affine_error (u := gridPhase (k i) 0) (phase_expansion (hk i)))

/-- The pointwise lower estimate for these same phases, with arbitrary period shifts. -/
theorem grid_lower (C : CoordinateSubspace) (ht : Transcendental ℚ (Real.log 2))
    {k : ι → ℕ} (hi : Function.Injective k) (hk : ∀ i, 0 < k i)
    {θ : ι → ℝ} (hθ : ∀ i, (θ i:ℂ) ∈ curvePeriodField) (S : Finset Nat.Primes) :
    ProductLower S (fun n i => gridPhase (k i) 0 n) θ :=
  Approx.grid_product C ht hi hk hθ S

/-- The order-seven lower bound for every sufficiently large row. -/
theorem seventh_lower (C : CoordinateSubspace) (ht : Transcendental ℚ (Real.log 2))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-1-ε) < distZ (gridPhase 4 0 n) :=
  (Approx.grid_data ht (by decide : 0 < 4)).lower C hε

/-- The two moduli needed for the unrestricted and parity statements. -/
theorem supported_two : sPart {PrimeLogs.two} 2 = 2 := by
  rw [sPart,prod_singleton]
  simp [PrimeLogs.two,Nat.prime_two.factorization]

/-- Discrepancy applied to the rational phases themselves. -/
theorem rational_discrepancy (C : CoordinateSubspace) (ht : Transcendental ℚ (Real.log 2))
    (S : Finset Nat.Primes) : Discrepancy S (fun n (_ : Unit) => (phase n:ℝ)) :=
  discrepancy (α := fun _ : Unit => kappa 4) (b := fun _ => Asym.lambda 4) C S
    (fun _ => (Approx.grid_mem 4).1)
    (slopes_independent (k := fun _ : Unit => 4) (fun _ _ _ => Subsingleton.elim _ _)
      (fun _ => by decide) ht) _ (fun _ => phase_error 1)

/-- The explicit pair of strict inequalities used to select rows. -/
def Hit (X b : ℝ) (n : ℕ) : Prop :=
  X^(-b) < Int.fract (phase n:ℝ) ∧ Int.fract (phase n:ℝ) < 2*X^(-b)-2/X

/-- Number of selected rows on one parity in a dyadic block. -/
noncomputable def hitCount (X b : ℝ) (a : ℤ) : ℕ := by
  classical
  exact ((block X 2 a).filter (Hit X b)).card

/-- One full block simultaneously transfers every selected row to the desired error range. -/
theorem hit_error (b : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ a : ℤ, ∀ n ∈ block X 2 a, Hit X b n →
      X^(-b) < gridPhase 4 0 n - predicted n ∧ gridPhase 4 0 n - predicted n < 2*X^(-b) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp grid_sign
  filter_upwards [eventually_ge_atTop (M:ℝ), eventually_gt_atTop (0:ℝ)] with X hX hx
  intro a n hn hh
  have hl := (mem_block.mp hn).1
  obtain ⟨h₁,h₂⟩ := hM n (Nat.cast_le.mp (hX.trans hl))
  obtain ⟨h₃,h₄⟩ := hh
  have he := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) hx hl
  constructor
  · linarith [show 0 ≤ 1/(n:ℝ) by positivity]
  · linarith

/-- Conditions under which the shrinking test is an ordinary interval. -/
theorem hit_endpoints {b : ℝ} (hb : 0 < b) (hb' : b < 1) :
    ∀ᶠ X : ℝ in atTop, X^(-b) ≤ 2*X^(-b)-2/X ∧ 2*X^(-b)-2/X ≤ 1 := by
  filter_upwards [(tendsto_rpow_atTop hb).eventually (eventually_ge_atTop 2),
    (tendsto_rpow_atTop (sub_pos.mpr hb')).eventually (eventually_ge_atTop 2),
    eventually_gt_atTop (0:ℝ)] with X h₁ h₂ hx
  change 2 ≤ X^b at h₁
  change 2 ≤ X^(1-b) at h₂
  rw [sub_eq_add_neg,Real.rpow_add hx, Real.rpow_one] at h₂
  have he : 2/X ≤ X^(-b) := (div_le_iff₀ hx).mpr (by rwa [mul_comm])
  have hf : X^(-b) ≤ 1/2 := by
    rw [Real.rpow_neg hx.le, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h₁
  constructor <;> linarith [show 0 ≤ 2/X by positivity]

/-- Counting error for the rational test, uniform in the chosen parity. -/
theorem hits_bound (C : CoordinateSubspace) (ht : Transcendental ℚ (Real.log 2))
    {b ε : ℝ} (hb : 0 < b) (hb' : b < 1) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop, ∀ a : ℤ,
      |(hitCount X b a:ℝ) - X^(1-b)/2| ≤ (c+1) * X^ε := by
  classical
  obtain ⟨c,hc,he⟩ := rational_discrepancy C ht {PrimeLogs.two} ε hε
  refine ⟨c,hc,?_⟩
  filter_upwards [he,hit_endpoints hb hb',eventually_ge_atTop (2:ℝ)] with X h h' hx
  have hp : 0 < X := by linarith
  let I := fractArc (X^(-b)) (2*X^(-b)-2/X) (by positivity) h'.1 h'.2
  intro a
  have hz := h 2 supported_two (by simpa) a (fun _ => I)
  have hf : boxCount (block X 2 a) (fun n (_ : Unit) => (phase n:ℝ)) (fun _ => I) =
      hitCount X b a := by
    unfold boxCount hitCount
    apply congrArg Finset.card
    ext n
    simp [inBox,I,fractArc,Hit]
  have hv : X/((2:ℕ):ℝ)*boxVol (fun _ : Unit => I) = X^(1-b)/2-1 := by
    rw [boxVol,Fintype.prod_unique,sub_eq_add_neg (1:ℝ) b,Real.rpow_add hp,Real.rpow_one]
    simp only [I,fractArc,Nat.cast_ofNat]
    field_simp
    ring
  rw [hf,hv] at hz
  have hm := Real.one_le_rpow (by linarith : 1 ≤ X) hε.le
  obtain ⟨hu,hl⟩ := abs_le.mp hz
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Exact asymptotic equivalent of the selected count, on each parity. -/
theorem hits (C : CoordinateSubspace) (ht : Transcendental ℚ (Real.log 2))
    {b : ℝ} (hb : 0 < b) (hb' : b < 1) (a : ℤ) :
    (fun X : ℝ => (hitCount X b a:ℝ)) ~[atTop] (fun X => X^(1-b)/2) := by
  let e := (1-b)/2
  have he : 0 < e := by unfold e; linarith
  obtain ⟨c,_,hc⟩ := hits_bound C ht hb hb' he
  apply IsLittleO.of_bound
  intro δ hδ
  filter_upwards [hc,(tendsto_rpow_atTop he).eventually (eventually_ge_atTop (2*(c+1)/δ)),
    eventually_gt_atTop (0:ℝ)] with X hx hl hp
  rw [Pi.sub_apply,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < X^(1-b)/2)]
  refine (hx a).trans ?_
  have hu := (div_le_iff₀ hδ).mp hl
  change 2*(c+1) ≤ X^e * δ at hu
  have hv := mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ X^e)
  rw [show 1-b = e+e by unfold e; ring,Real.rpow_add hp]
  linarith

end OddZeta.Asym

/-! ## The unrestricted order-seven minimum and both parities (§7) -/

namespace OddZeta.Asym

open Curve Kernel Filter

/-- A fixed loss absorbs the factor two in the dyadic endpoints. -/
theorem lower_dyadic_weaken {X x ε : ℝ} (hX : 0 < X) (hx : 0 < x) (h : x < 2*X)
    (hε : 0 < ε) (he : (2:ℝ)^(1+ε/2) ≤ X^(ε/2)) : X^(-1-ε) ≤ x^(-1-ε/2) := by
  rw [show -1-ε = -(1+ε) by ring, show -1-ε/2 = -(1+ε/2) by ring,
    Real.rpow_neg hX.le,Real.rpow_neg hx.le,inv_le_inv₀ (by positivity) (by positivity)]
  calc
    _ ≤ (2*X)^(1+ε/2) := Real.rpow_le_rpow hx.le h.le (by positivity)
    _ = (2:ℝ)^(1+ε/2) * X^(1+ε/2) := Real.mul_rpow (by norm_num) hX.le
    _ ≤ X^(ε/2) * X^(1+ε/2) := mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := by rw [← Real.rpow_add hX]; congr 1; ring

/-- The unrestricted row set and either parity have exactly the same exponent.
The case D = 1 gives the unrestricted minimum, and D = 2 gives each parity. -/
theorem seventh_minima (C : CoordinateSubspace) (ht : Transcendental ℚ (Real.log 2))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ D : ℕ, (D = 1 ∨ D = 2) → ∀ a : ℤ,
      (∀ n ∈ block X D a, X^(-1-ε) < distZ (gridPhase 4 0 n)) ∧
      (∃ n ∈ block X D a, distZ (gridPhase 4 0 n) ≤ X^(-1+ε)) := by
  have he : 0 < ε/2 := by positivity
  have hd := grid_discrepancy (k := fun _ : Unit => 4) C ht
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ => by decide) {PrimeLogs.two}
  have hu := minimum_upper hd (fun _ => 0) he
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp (seventh_lower C ht he)
  filter_upwards [hu,eventually_ge_atTop (2:ℝ),eventually_ge_atTop (n₀:ℝ),
    (tendsto_rpow_atTop he).eventually (eventually_ge_atTop ((2:ℝ)^(1+ε/2))),
    (tendsto_rpow_atTop he).eventually (eventually_ge_atTop 2)] with X hx hX hN h₁ h₂
  have hp : 0 < X := by linarith
  intro D hD a
  constructor
  · intro n hn
    obtain ⟨hl,hr,_⟩ := mem_block.mp hn
    exact lt_of_le_of_lt (lower_dyadic_weaken hp (hp.trans_le hl) hr hε h₁)
      (hn₀ n (Nat.cast_le.mp (hN.trans hl)))
  · have hd' : (D:ℝ) ≤ 2 := by rcases hD with rfl | rfl <;> norm_num
    have hs : sPart {PrimeLogs.two} D = D := by
      rcases hD with rfl | rfl
      · simp [sPart]
      · exact supported_two
    obtain ⟨n,hn,hc⟩ := hx D hs (hd'.trans hX) a
    refine ⟨n,hn,?_⟩
    have hb := hc ()
    simp only [sub_zero,Fintype.card_unit,Nat.cast_one,div_one,Real.rpow_one] at hb
    refine hb.trans ?_
    have h₃ : (D:ℝ) ≤ X^(ε/2) := hd'.trans h₂
    calc
      _ ≤ X^(ε/2)/X * X^(ε/2) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h₃ hp.le) (by positivity)
      _ = X^(ε/2+ε/2)/X := by rw [Real.rpow_add hp]; ring
      _ = _ := by rw [add_halves,← Real.rpow_sub_one hp.ne',show ε-1 = -1+ε by ring]

end OddZeta.Asym

/-! ## Uniform selection and joint minima for the actual grid family (§7) -/

namespace OddZeta.Asym

open Kernel Curve

/-- The explicit rational phases are themselves equidistributed on every fixed
infinite arithmetic progression. -/
theorem rational_uniform (ht : Transcendental ℚ (Real.log 2)) {d : ℕ} (hd : 0 < d)
    (r : ℕ) : Uniform (fun n => modOne (fun _ : Unit => (phase (d*n+r):ℝ))) :=
  affine_uniform (a := fun _ : Unit => kappa 4) (b := fun _ => Asym.lambda 4)
    (u := fun n (_ : Unit) => (phase n:ℝ))
    (slopes_independent (k := fun _ : Unit => 4) (fun _ _ _ => Subsingleton.elim _ _)
      (fun _ => by decide) ht) (fun _ => (phase_error 1).limit) hd r

/-- The full theorem on supported moduli, for all distinct orders at least four.
The index k denotes the order minus three. The target can be any vector of
real elements of the curve-period field. -/
theorem joint_grid {ι : Type} [Fintype ι] [Nonempty ι] (C : CoordinateSubspace)
    (ht : Transcendental ℚ (Real.log 2)) {k : ι → ℕ} (hi : Function.Injective k)
    (hk : ∀ i, 0 < k i) {θ : ι → ℝ} (hθ : ∀ i, (θ i:ℂ) ∈ curvePeriodField)
    (S : Finset Nat.Primes) :
    Discrepancy S (fun n i => gridPhase (k i) 0 n) ∧
    ProductLower S (fun n i => gridPhase (k i) 0 n) θ ∧
    ProductMin S (fun n i => gridPhase (k i) 0 n) θ ∧
    MaxMin S (fun n i => gridPhase (k i) 0 n) θ := by
  have hd := grid_discrepancy C ht hi hk S
  have hp := grid_lower C ht hi hk hθ S
  exact ⟨hd,hp,minima hd hp⟩

end OddZeta.Asym

/-! ## The seventh value, the joint theorem and the rational test (§§1, 4, 7) -/

namespace OddZeta.Asym

open Asymptotics Filter Kernel Curve Polynomial
open scoped Topology

/-- The coefficient field assertion in §4, directly as polynomials in log 2. -/
theorem coefficients_log (k : ℕ) :
    kappa k ∈ Algebra.adjoin ℚ ({Real.log 2} : Set ℝ) ∧
    Asym.lambda k ∈ Algebra.adjoin ℚ ({Real.log 2} : Set ℝ) ∧
    rho k ∈ Algebra.adjoin ℚ ({Real.log 2} : Set ℝ) := by
  let q : ℚ[X] := 4 * X
  have hq : aeval (Real.log 2) q = center := by
    simp only [q,map_mul,map_ofNat,aeval_X,center]
  have he (p : ℚ[X]) : aeval (Real.log 2) (p.comp q) = aeval center p := by
    rw [aeval_comp,hq]
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  obtain ⟨h₁,h₂,h₃⟩ := eval_polys k
  exact ⟨⟨(kPoly k).comp q,(he _).trans h₁⟩,
    ⟨(lPoly k).comp q,(he _).trans h₂⟩,
    ⟨(rPoly k).comp q,(he _).trans h₃⟩⟩

/-- The three-term expansion for every actual order s at least four,
including the polynomial coefficient assertion. -/
theorem diagonal_expansion {s : ℕ} (hs : 4 ≤ s) :
    Err 2 (fun n => gridPhase (s-3) 0 n -
      (kappa (s-3)*n + Asym.lambda (s-3) + rho (s-3)/n)) ∧
    kappa (s-3) ∈ Algebra.adjoin ℚ ({Real.log 2} : Set ℝ) ∧
    Asym.lambda (s-3) ∈ Algebra.adjoin ℚ ({Real.log 2} : Set ℝ) ∧
    rho (s-3) ∈ Algebra.adjoin ℚ ({Real.log 2} : Set ℝ) :=
  ⟨phase_expansion (by omega),coefficients_log _⟩

/-- The unconditional assertions of Theorem 1.1. The sequence phase takes
values in the rationals and predicted is its exact floor. -/
theorem seventh_unconditional :
    (gridPhase 4 0 ~[atTop] (fun n : ℕ => (128/225:ℝ) * (Real.log 2)^4 * n)) ∧
    (∀ᶠ n : ℕ in atTop, Int.fract (phase n : ℝ) + 1/(n:ℝ) < gridPhase 4 0 n - predicted n ∧
      gridPhase 4 0 n - predicted n < Int.fract (phase n : ℝ) + 2/(n:ℝ)) ∧
    (∀ p : ℕ, Tendsto (fun N : ℕ => (successes p N:ℝ)/N) atTop (𝓝 1)) ∧
    (∀ᶠ n : ℕ in atTop, Pass n →
      0 < (-1:ℝ)^n * (zetaReal 7 - corrected 4 n (predicted n)) ∧
      (-1:ℝ)^n * (zetaReal 7 - corrected 4 n (predicted n+1)) < 0) ∧
    (∀ p : ℕ, p < 2 → ∃ᶠ n : ℕ in atTop, n%2 = p ∧
      1/((n:ℝ)*gridSize n) < (-1:ℝ)^n * (zetaReal 7 - corrected 4 n (predicted n)) ∧
      (-1:ℝ)^n * (zetaReal 7 - corrected 4 n (predicted n)) < 14/((n:ℝ)*gridSize n)) := by
  refine ⟨?_,grid_sign,passing_density LogTwo.transcendental,grid_bracket,
    grid_gain LogTwo.transcendental⟩
  rw [← kappa_seven]
  exact grid_equivalent (by decide)

/-- The remaining assertions of Theorem 1.1 under (C), for every error loss.
The minimum is witnessed by a row in the stated block. -/
theorem seventh_conditional (C : CoordinateSubspace) {ε : ℝ} (hε : 0 < ε) :
    (∀ᶠ n : ℕ in atTop, (n:ℝ)^(-1-ε) < distZ (gridPhase 4 0 n)) ∧
    (∀ᶠ X : ℝ in atTop, ∀ D : ℕ, (D = 1 ∨ D = 2) → ∀ a : ℤ,
      (∀ n ∈ block X D a, X^(-1-ε) < distZ (gridPhase 4 0 n)) ∧
      (∃ n ∈ block X D a, distZ (gridPhase 4 0 n) ≤ X^(-1+ε))) :=
  ⟨seventh_lower C LogTwo.transcendental hε,seventh_minima C LogTwo.transcendental hε⟩

/-- Unconditional equidistribution of the rational predictor on any
fixed infinite arithmetic progression. -/
theorem predictor_uniform {d : ℕ} (hd : 0 < d) (r : ℕ) :
    Uniform (fun n => modOne (fun _ : Unit => (phase (d*n+r):ℝ))) :=
  rational_uniform LogTwo.transcendental hd r

/-- The shrinking rational-phase test in §7, including both the
asymptotic equivalent and the error at every selected row. -/
theorem selection_hits (C : CoordinateSubspace) {b : ℝ} (hb : 0 < b) (hb' : b < 1) :
    (∀ a : ℤ, (fun X : ℝ => (hitCount X b a:ℝ)) ~[atTop] (fun X => X^(1-b)/2)) ∧
    (∀ᶠ X : ℝ in atTop, ∀ a : ℤ, ∀ n ∈ block X 2 a, Hit X b n →
      X^(-b) < gridPhase 4 0 n - predicted n ∧ gridPhase 4 0 n - predicted n < 2*X^(-b)) :=
  ⟨hits C LogTwo.transcendental hb hb',hit_error b⟩

variable {ι : Type}

/-- The normalized grid family indexed by the actual orders. -/
noncomputable def gridFamily (s : ι → ℕ) (n : ℕ) (i : ι) : ℝ := gridPhase (s i-3) 0 n

/-- The distinct exponents are the orders shifted down by three. -/
theorem shifted_orders {s : ι → ℕ} (hi : Function.Injective s) (hs : ∀ i, 4 ≤ s i) :
    Function.Injective (fun i => s i-3) := by
  intro i j he
  apply hi
  change s i - 3 = s j - 3 at he
  have hi' := hs i
  have hj' := hs j
  omega

variable [Fintype ι]

/-- Unconditional joint equidistribution on any fixed infinite arithmetic
progression, with positive step and nonnegative starting offset. -/
theorem unconditional_distribution {s : ι → ℕ} (hi : Function.Injective s)
    (hs : ∀ i, 4 ≤ s i) {d : ℕ} (hd : 0 < d) (r : ℕ) :
    Uniform (fun n => modOne (gridFamily s (d*n+r))) :=
  grid_uniform (shifted_orders hi hs) (fun i => Nat.sub_pos_of_lt (hs i))
    LogTwo.transcendental hd r

/-- Theorem 1.2 under (C), for real block endpoints. The four conclusions
are discrepancy, pointwise product bound, product minimum and maximum-distance
minimum. The estimates are uniform over the supported moduli. -/
theorem joint_distribution [Nonempty ι] (C : CoordinateSubspace)
    {s : ι → ℕ} (hi : Function.Injective s) (hs : ∀ i, 4 ≤ s i)
    {θ : ι → ℝ} (hθ : ∀ i, (θ i:ℂ) ∈ curvePeriodField) (S : Finset Nat.Primes) :
    Discrepancy S (gridFamily s) ∧
      ProductLower S (gridFamily s) θ ∧ ProductMin S (gridFamily s) θ ∧ MaxMin S (gridFamily s) θ :=
  joint_grid C LogTwo.transcendental (shifted_orders hi hs)
    (fun i => Nat.sub_pos_of_lt (hs i)) hθ S

end OddZeta.Asym

#lint+ docBlameThm
