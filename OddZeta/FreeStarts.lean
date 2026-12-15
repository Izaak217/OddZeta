module

import Batteries.Tactic.Lint
public import OddZeta.LocalProduct
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.FreeStarts · v0.3.1

The coordinate subspace theorem with supported denominators on filtered rows.
-/

@[expose] public section

noncomputable section
namespace OddZeta.FreeStarts

open Filter Finset Curve Topology

/-- Prime indices supply the local primality instances. -/
local instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩


/-- The finite part of the product for a single rational coordinate. -/
def localWeight (S : Finset Nat.Primes) (q : ℚ) : ℝ :=
  ∏ p : S, ‖(q : ℚ_[p.val.val])‖

/-- The finite factor is nonnegative, including for a zero coordinate. -/
theorem weight_nonneg (S : Finset Nat.Primes) (q : ℚ) : 0 ≤ localWeight S q :=
  prod_nonneg (fun _ _ => norm_nonneg _)

/-- Multiplication splits across all finite places, also for zero factors. -/
theorem weight_mul (S : Finset Nat.Primes) (x y : ℚ) :
    localWeight S (x*y) = localWeight S x * localWeight S y := by
  simp only [localWeight, Rat.cast_mul, norm_mul, prod_mul_distrib]

/-- Powers split across the same finite places. -/
theorem weight_pow (S : Finset Nat.Primes) (x : ℚ) (k : ℕ) :
    localWeight S (x^k) = localWeight S x ^ k := by
  simp only [localWeight, Rat.cast_pow, norm_pow, prod_pow]

/-- Every integer coordinate has finite factor at most one. -/
theorem weight_int_le (S : Finset Nat.Primes) (z : ℤ) :
    localWeight S z ≤ 1 := by
  simp only [localWeight, Rat.cast_intCast]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => Padic.norm_int_le_one _)

/-- Exact finite product for a nonzero signed integer. -/
theorem weight_int (S : Finset Nat.Primes) {z : ℤ} (hz : z ≠ 0) :
    localWeight S z = (sPart S z.natAbs : ℝ)⁻¹ := by
  simpa only [localWeight, Rat.cast_intCast] using local_product S hz

/-- Exact finite product for a nonzero natural number. -/
theorem weight_nat (S : Finset Nat.Primes) {z : ℕ} (hz : z ≠ 0) :
    localWeight S z = (sPart S z : ℝ)⁻¹ := by
  simpa only [Int.cast_natCast, Int.natAbs_natCast] using
    weight_int S (z := (z:ℤ)) (by exact_mod_cast hz)

/-- A supported positive integer cancels its finite factors exactly. -/
theorem weight_supported {S : Finset Nat.Primes} {d : ℕ} (hd : sPart S d = d) :
    (d : ℝ) * localWeight S d = 1 := by
  have hpos := sPart_pos S d
  rw [hd] at hpos
  rw [weight_nat S hpos.ne', hd, mul_inv_cancel₀ (by positivity)]

variable {u : Filter ℕ} {S : Finset Nat.Primes} {x y : ℕ → ℚ}

/-- A rational coordinate with polynomial growth and a polynomially bounded
clearing denominator supported on the specified finite set. -/
def Admissible (u : Filter ℕ) (S : Finset Nat.Primes) (x : ℕ → ℚ) : Prop :=
  ∃ k : ℕ, ∀ᶠ n : ℕ in u, |(x n : ℝ)| ≤ (n : ℝ)^k ∧
    ∃ d : ℕ, sPart S d = d ∧ (d : ℝ) ≤ (n : ℝ)^k ∧ ∃ z : ℤ, (d:ℚ) * x n = z

/-- Integers of polynomial growth need no denominator. -/
theorem Admissible.integer (hu : u ≤ atTop) {z : ℕ → ℤ} {k : ℕ}
    (hz : ∀ᶠ n : ℕ in u, |(z n:ℝ)| ≤ (n:ℝ)^k) :
    Admissible u S (fun n => z n) := by
  refine ⟨k, ?_⟩
  filter_upwards [hz, (eventually_ge_atTop (1:ℕ)).filter_mono hu] with n h hn
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨by simpa using h, 1, Nat.eq_one_of_dvd_one (sPart_dvd S 1), ?_, z n, by simp⟩
  simpa using one_le_pow₀ (n := k) h1

/-- The constant unit is an admissible coordinate. -/
theorem Admissible.one (hu : u ≤ atTop) : Admissible u S (fun _ => 1) := by
  simpa using Admissible.integer (S := S) (z := fun _ => 1) (k := 0) hu (by simp)

/-- The row index is an admissible coordinate. -/
theorem Admissible.index (hu : u ≤ atTop) : Admissible u S (fun n => n) := by
  simpa using Admissible.integer (S := S) (z := fun n => n) (k := 1) hu (by simp)

/-- Supported clearing and polynomial growth are stable under products. -/
theorem Admissible.mul (hx : Admissible u S x) (hy : Admissible u S y) :
    Admissible u S (fun n => x n * y n) := by
  obtain ⟨j,hj⟩ := hx
  obtain ⟨k,hk⟩ := hy
  refine ⟨j+k, ?_⟩
  filter_upwards [hj,hk] with n hx hy
  obtain ⟨hx,d,hd,bd,a,ha⟩ := hx
  obtain ⟨hy,e,he,be,b,hb⟩ := hy
  have dd := sPart_pos S d
  have ee := sPart_pos S e
  rw [hd] at dd
  rw [he] at ee
  rw [Rat.cast_mul, abs_mul, pow_add]
  refine ⟨mul_le_mul hx hy (abs_nonneg _) (by positivity), d*e, ?_, ?_, a*b, ?_⟩
  · rw [sPart_mul S dd.ne' ee.ne', hd, he]
  · rw [Nat.cast_mul]
    exact mul_le_mul bd be (by positivity) (by positivity)
  · rw [Int.cast_mul, ← ha, ← hb, Nat.cast_mul]
    ring

/-- Every fixed natural power is admissible. -/
theorem Admissible.pow (hx : Admissible u S x) (hu : u ≤ atTop) (k : ℕ) :
    Admissible u S (fun n => x n ^ k) := by
  induction k with
  | zero => simpa using (Admissible.one (S := S) hu)
  | succ k ih => simpa only [pow_succ] using ih.mul hx

variable {ι : Type}

/-- Clear finitely many rational coordinates using one supported multiplier.
The polynomial exponent is independent of the row. -/
theorem common_den (hu : u ≤ atTop) {q : ℕ → ι → ℚ}
    (hq : ∀ i, Admissible u S (fun n => q n i)) (s : Finset ι) :
    ∃ k : ℕ, ∀ᶠ n : ℕ in u, ∃ d : ℕ, sPart S d = d ∧ (d:ℝ) ≤ (n:ℝ)^k ∧
      ∀ i ∈ s, |(q n i:ℝ)| ≤ (n:ℝ)^k ∧ ∃ z : ℤ, (d:ℚ) * q n i = z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, .of_forall fun n => ⟨1, Nat.eq_one_of_dvd_one (sPart_dvd S 1), by simp, ?_⟩⟩
    simp
  | @insert i s _ ih =>
    obtain ⟨j,hj⟩ := hq i
    obtain ⟨k,hk⟩ := ih
    refine ⟨j+k, ?_⟩
    filter_upwards [hj,hk,(eventually_ge_atTop (1:ℕ)).filter_mono hu] with n hx hy hn
    obtain ⟨hi,d,hd,bd,a,ha⟩ := hx
    obtain ⟨e,he,be,h⟩ := hy
    have dd := sPart_pos S d
    have ee := sPart_pos S e
    rw [hd] at dd
    rw [he] at ee
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    refine ⟨d*e, by rw [sPart_mul S dd.ne' ee.ne', hd, he], ?_, ?_⟩
    · rw [Nat.cast_mul, pow_add]
      exact mul_le_mul bd be (by positivity) (by positivity)
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | hs
    · refine ⟨hi.trans (pow_le_pow_right₀ h1 (by omega)), e*a, ?_⟩
      rw [Int.cast_mul, Int.cast_natCast, ← ha, Nat.cast_mul]
      ring
    · obtain ⟨hb,b,hb'⟩ := h t hs
      refine ⟨hb.trans (pow_le_pow_right₀ h1 (by omega)), d*b, ?_⟩
      rw [Int.cast_mul, Int.cast_natCast, ← hb', Nat.cast_mul]
      ring

variable [Fintype ι]

/-- No rational hyperplane contains a recurring set of rows. -/
def Free (u : Filter ℕ) (q : ℕ → ι → ℚ) : Prop :=
  ∀ a : ι → ℚ, a ≠ 0 → ∀ᶠ n : ℕ in u, (∑ i, (a i:ℝ) * (q n i:ℝ)) ≠ 0

/-- A free family of rational vectors avoids every finite union of proper subspaces. -/
theorem Free.avoid {q : ℕ → ι → ℚ} (hf : Free u q)
    (U : Finset (Submodule ℚ (ι → ℚ))) (hu : ∀ W ∈ U, W ≠ ⊤) :
    ∀ᶠ n : ℕ in u, ∀ W ∈ U, q n ∉ W := by
  classical
  apply (eventually_all_finset U).mpr
  intro W hW
  obtain ⟨φ, hφ, hk⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr (hu W hW))
  let a := fun i => φ (Pi.single i 1)
  have hsum (y : ι → ℚ) : φ y = ∑ i, a i * y i := by
    have hid : (∑ i, y i • (Pi.single i 1 : ι → ℚ)) = y := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      φ y = φ (∑ i, y i • (Pi.single i 1 : ι → ℚ)) := congrArg φ hid.symm
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, a, mul_comm]
  have ha : a ≠ 0 := by
    intro e
    apply hφ
    ext y
    simp [hsum, e]
  filter_upwards [hf a ha] with n hn
  intro hp
  have he := LinearMap.mem_ker.mp (hk hp)
  rw [hsum] at he
  apply hn
  exact_mod_cast he

/-- A free family of positive dimension is eventually nonzero. -/
theorem Free.nonzero {q : ℕ → ι → ℚ} (hf : Free u q) (hd : 2 ≤ Fintype.card ι) :
    ∀ᶠ n : ℕ in u, q n ≠ 0 := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  have h : (fun _ : ι => (1:ℚ)) ≠ 0 := fun e => one_ne_zero (congrFun e i)
  filter_upwards [hf _ h] with n hn
  intro hz
  exact hn (by simp [hz])

/-- Clearing all coordinates multiplies each real factor and divides its
corresponding finite factor by the same positive integer. -/
theorem clear_product (A : Matrix ι ι ℂ) {d : ℕ} (hd : sPart S d = d)
    {q : ι → ℚ} {z : ι → ℤ} (he : ∀ i, (d:ℚ) * q i = z i) :
    (∏ i, ‖A.mulVec (fun j => z j) i‖) * (∏ p : S, ∏ i, ‖(z i : ℚ_[p.val.val])‖) =
      (∏ i, ‖A.mulVec (fun j => q j) i‖) * ∏ i, localWeight S (q i) := by
  have hf : (fun j => (z j : ℂ)) = (d:ℂ) • (fun j => (q j : ℂ)) := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul]
    exact_mod_cast (he j).symm
  have hg (i : ι) : (∏ p : S, ‖(z i : ℚ_[p.val.val])‖) =
      localWeight S d * localWeight S (q i) := by
    rw [← weight_mul, he]
    simp only [localWeight, Rat.cast_intCast]
  rw [hf, Matrix.mulVec_smul, Finset.prod_comm (s := (univ : Finset S)), ← prod_mul_distrib,
    ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [hg, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_natCast, mul_mul_mul_comm,
    weight_supported hd, one_mul]

/-- The rational version of (C) on any filter of unbounded rows.
Both the common denominator and the power loss are constructed in the proof. -/
theorem Free.lower {q : ℕ → ι → ℚ} (hf : Free u q) (hu : u ≤ atTop)
    (C : CoordinateSubspace) (hd : 2 ≤ Fintype.card ι)
    (hq : ∀ i, Admissible u S (fun n => q n i))
    (A : Matrix ι ι ℂ) (ha : LinearIndependent ℂ A.row)
    (hA : ∀ i j, A i j ∈ curvePeriodField) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in u, (n:ℝ)^(-ε) <
      (∏ i, ‖A.mulVec (fun j => q n j) i‖) * ∏ i, localWeight S (q n i) := by
  obtain ⟨k,hk⟩ := common_den hu hq univ
  let r := k + k + 1
  have hr : 0 < r := by unfold r; omega
  obtain ⟨U,hU,hcover⟩ := C.coordinate S ι hd A ha hA (ε / r) (by positivity)
  filter_upwards [hk, hf.avoid U hU, hf.nonzero hd, (eventually_ge_atTop (1:ℕ)).filter_mono hu]
    with n hden hav hnz hn
  obtain ⟨d,hd,bd,hi⟩ := hden
  have dp := sPart_pos S d
  rw [hd] at dp
  choose z hz using (fun i => (hi i (mem_univ i)).2)
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hz0 : z ≠ 0 := by
    intro he
    apply hnz
    funext i
    have h := hz i
    rw [he, Pi.zero_apply, Int.cast_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (by positivity)
  have hnorm : ‖z‖ ≤ (n:ℝ)^r := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have e : (z i:ℝ) = (d:ℝ) * (q n i:ℝ) := by exact_mod_cast (hz i).symm
    rw [Int.norm_eq_abs, e, abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
    calc
      _ ≤ (n:ℝ)^k * (n:ℝ)^k := mul_le_mul bd (hi i (mem_univ i)).1 (abs_nonneg _) (by positivity)
      _ ≤ (n:ℝ)^r := by rw [← pow_add]; exact pow_le_pow_right₀ h1 (by unfold r; omega)
  have hl : ((n:ℝ)^r)^(-(ε/r)) ≤ ‖z‖ ^ (-(ε/r)) :=
    Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hz0) hnorm (neg_nonpos.mpr (by positivity))
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    show (r:ℝ) * -(ε/r) = -ε by field_simp] at hl
  apply lt_of_le_of_lt hl
  rw [← clear_product A hd hz]
  by_contra! hle
  obtain ⟨W,hw,hwz⟩ := hcover z hz0 hle
  apply hav W hw
  have hmem := W.smul_mem (d:ℚ)⁻¹ hwz
  convert hmem using 1
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, ← hz, inv_mul_cancel_left₀ (by positivity : (d:ℚ) ≠ 0)]

end OddZeta.FreeStarts
end

#lint+ docBlameThm
