module

import Batteries.Tactic.Lint
public import OddZeta.FreeStarts
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.FreeStartsGrowth · v0.3.1

Subpolynomial growth and power savings on a filter of rows.
-/

@[expose] public section

noncomputable section
namespace OddZeta.FreeStarts

open Filter Finset Curve Topology


variable {u : Filter ℕ} {f g : ℕ → ℝ}

/-- Subpolynomial growth, allowing arbitrary positive exponent losses. -/
def Slow (u : Filter ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in u, |f n| ≤ (n:ℝ)^δ

/-- A fixed power saving on the selected rows. -/
def Saving (u : Filter ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in u, |f n| ≤ (n:ℝ)^(-δ)

/-- Integer indices are eventually at least one in real arithmetic. -/
theorem index_ge (hu : u ≤ atTop) : ∀ᶠ n : ℕ in u, (1:ℝ) ≤ n := by
  filter_upwards [(eventually_ge_atTop (1:ℕ)).filter_mono hu] with n hn
  exact_mod_cast hn

/-- Positive powers of the row index tend to infinity. -/
theorem power_top (hu : u ≤ atTop) {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun n : ℕ => (n:ℝ)^δ) u atTop :=
  ((tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop).mono_left hu

/-- Constants are of subpolynomial size. -/
theorem Slow.const (hu : u ≤ atTop) (c : ℝ) : Slow u (fun _ => c) :=
  fun _ hd => (power_top hu hd).eventually (eventually_ge_atTop |c|)

/-- A pointwise majorant transfers subpolynomial growth. -/
theorem Slow.mono (hg : Slow u g) (h : ∀ᶠ n in u, |f n| ≤ |g n|) : Slow u f := by
  intro δ hd
  filter_upwards [h,hg δ hd] with _ hf hb
  exact hf.trans hb

/-- Subpolynomial factors may be multiplied. -/
theorem Slow.mul (hf : Slow u f) (hg : Slow u g) (hu : u ≤ atTop) :
    Slow u (fun n => f n * g n) := by
  intro δ hd
  have h : 0 < δ/2 := by positivity
  filter_upwards [hf _ h,hg _ h,index_ge hu] with n ha hb hn
  rw [abs_mul]
  apply (mul_le_mul ha hb (abs_nonneg _) (by positivity)).trans_eq
  rw [← Real.rpow_add (by linarith : 0 < (n:ℝ)), add_halves]

/-- Subpolynomial functions may be added. -/
theorem Slow.add (hf : Slow u f) (hg : Slow u g) (hu : u ≤ atTop) :
    Slow u (fun n => f n + g n) := by
  intro δ hd
  have h : 0 < δ/2 := by positivity
  filter_upwards [hf _ h,hg _ h,index_ge hu,(power_top hu h).eventually (eventually_ge_atTop 2)]
    with n ha hb hn ht
  calc
    _ ≤ |f n| + |g n| := abs_add_le _ _
    _ ≤ (n:ℝ)^(δ/2) + (n:ℝ)^(δ/2) := add_le_add ha hb
    _ = 2 * (n:ℝ)^(δ/2) := (two_mul _).symm
    _ ≤ (n:ℝ)^(δ/2) * (n:ℝ)^(δ/2) := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by rw [← Real.rpow_add (by linarith : 0 < (n:ℝ)), add_halves]

/-- Taking absolute values preserves the growth condition. -/
theorem Slow.abs (hf : Slow u f) : Slow u (fun n => |f n|) :=
  hf.mono (.of_forall fun _ => by simp)

/-- Fixed powers retain subpolynomial growth. -/
theorem Slow.pow (hf : Slow u f) (hu : u ≤ atTop) (k : ℕ) :
    Slow u (fun n => f n ^ k) := by
  induction k with
  | zero => simpa using Slow.const hu 1
  | succ k ih => simpa only [pow_succ] using ih.mul hf hu

/-- Any finite product retains subpolynomial growth. -/
theorem Slow.prod {ι : Type} {x : ι → ℕ → ℝ} (hu : u ≤ atTop)
    (hx : ∀ i, Slow u (x i)) (s : Finset ι) :
    Slow u (fun n => ∏ i ∈ s, x i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Slow.const hu 1
  | @insert i s hi ih => simpa only [prod_insert hi] using (hx i).mul ih hu

/-- Any finite sum retains subpolynomial growth. -/
theorem Slow.sum {ι : Type} {x : ι → ℕ → ℝ} (hu : u ≤ atTop)
    (hx : ∀ i, Slow u (x i)) (s : Finset ι) :
    Slow u (fun n => ∑ i ∈ s, x i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Slow.const hu 0
  | @insert i s hi ih => simpa only [sum_insert hi] using (hx i).add ih hu

/-- Polynomial decay dominates a smaller function. -/
theorem Saving.mono (hg : Saving u g) (h : ∀ᶠ n in u, |f n| ≤ |g n|) : Saving u f := by
  obtain ⟨δ,hd,hg⟩ := hg
  refine ⟨δ,hd,?_⟩
  filter_upwards [h,hg] with _ hf hb
  exact hf.trans hb

/-- The cost of a subpolynomial factor can be absorbed in a power saving. -/
theorem Saving.mul (hf : Saving u f) (hg : Slow u g) (hu : u ≤ atTop) :
    Saving u (fun n => f n * g n) := by
  obtain ⟨δ,hd,hf⟩ := hf
  have h : 0 < δ/2 := by positivity
  refine ⟨_,h,?_⟩
  filter_upwards [hf,hg _ h,index_ge hu] with n ha hb hn
  rw [abs_mul]
  apply (mul_le_mul ha hb (abs_nonneg _) (by positivity)).trans_eq
  rw [← Real.rpow_add (by linarith : 0 < (n:ℝ)), show -δ + δ/2 = -(δ/2) by ring]

/-- A sum of two power savings saves a fixed power. -/
theorem Saving.add (hf : Saving u f) (hg : Saving u g) (hu : u ≤ atTop) :
    Saving u (fun n => f n + g n) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  have h : Saving u (fun n => (n:ℝ)^(-min a b)) :=
    ⟨_,lt_min ha hb,.of_forall fun _ => (abs_of_nonneg (by positivity)).le⟩
  apply (h.mul (Slow.const hu 2) hu).mono
  filter_upwards [hf,hg,index_ge hu] with n h1 h2 hn
  rw [abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^(-min a b)*2), mul_two]
  exact (abs_add_le _ _).trans (add_le_add
    (h1.trans (Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg (min_le_left _ _))))
    (h2.trans (Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg (min_le_right _ _)))))

/-- A power saving gives subpolynomial growth. -/
theorem Saving.slow (hf : Saving u f) (hu : u ≤ atTop) : Slow u f := by
  obtain ⟨a,ha,hf⟩ := hf
  intro δ hd
  filter_upwards [hf,index_ge hu] with n h hn
  exact h.trans (Real.rpow_le_rpow_of_exponent_le hn (by linarith))

/-- A power saving tends to zero. -/
theorem Saving.limit (hf : Saving u f) (hu : u ≤ atTop) : Tendsto f u (𝓝 0) := by
  obtain ⟨a,ha,hf⟩ := hf
  apply squeeze_zero_norm' _ (((tendsto_rpow_neg_atTop ha).comp
    tendsto_natCast_atTop_atTop).mono_left hu)
  simpa only [Function.comp_apply, Real.norm_eq_abs] using hf

/-- Dividing a subpolynomial term by the row index saves a fixed power. -/
theorem Slow.over_index (hf : Slow u f) (hu : u ≤ atTop) :
    Saving u (fun n => f n / n) := by
  have h : Saving u (fun n => (n:ℝ)⁻¹) := by
    refine ⟨1,one_pos,.of_forall fun n => ?_⟩
    rw [Real.rpow_neg (by positivity), Real.rpow_one, abs_of_nonneg (by positivity)]
  simpa only [div_eq_mul_inv, mul_comm] using h.mul hf hu

/-- The denominator-free integer embedding of a slow term is admissible. -/
theorem Slow.integer {z : ℕ → ℤ} (hf : Slow u (fun n => (z n:ℝ))) (hu : u ≤ atTop)
    (S : Finset Nat.Primes) : Admissible u S (fun n => z n) :=
  Admissible.integer (k := 1) hu (by simpa only [Real.rpow_one, pow_one] using hf 1 one_pos)

/-- A product with a fixed power saving contradicts the lower bound from (C). -/
theorem Free.noSaving [u.NeBot] {ι : Type} [Fintype ι] {q : ℕ → ι → ℚ}
    (hf : Free u q) (hu : u ≤ atTop) (C : CoordinateSubspace) (hd : 2 ≤ Fintype.card ι)
    {S : Finset Nat.Primes} (hq : ∀ i, Admissible u S (fun n => q n i))
    (A : Matrix ι ι ℂ) (ha : LinearIndependent ℂ A.row)
    (hA : ∀ i j, A i j ∈ curvePeriodField)
    (hs : Saving u (fun n => (∏ i, ‖A.mulVec (fun j => q n j) i‖) *
      ∏ i, localWeight S (q n i))) : False := by
  obtain ⟨δ,hδ,hs⟩ := hs
  obtain ⟨n,hn,h⟩ := ((hf.lower hu C hd hq A ha hA hδ).and hs).exists
  exact hn.not_ge ((le_abs_self _).trans h)

/-- Ultrafiltration characterizes eventual statements without side conditions. -/
theorem eventually_by_ultra {P : ℕ → Prop}
    (h : ∀ u : Ultrafilter ℕ, (u:Filter ℕ) ≤ atTop → ∀ᶠ n in (u:Filter ℕ), P n) :
    ∀ᶠ n in atTop, P n := by
  change {n | P n} ∈ (atTop : Filter ℕ)
  rw [← le_principal_iff, le_iff_ultrafilter]
  exact fun u hu => le_principal_iff.mpr (h u hu)

/-- Failure of a power saving along an ultrafilter gives all lower exponents. -/
theorem lower_of_no_saving {v : Ultrafilter ℕ} (h : ¬ Saving v f)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in (v:Filter ℕ), (n:ℝ)^(-δ) < |f n| := by
  simp only [← not_le]
  exact Ultrafilter.eventually_not.mpr (fun he => h ⟨δ,hd,he⟩)

end OddZeta.FreeStarts
end

#lint+ docBlameThm
