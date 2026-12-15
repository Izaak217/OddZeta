module

import Batteries.Tactic.Lint
public import OddZeta.RaysJet
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysMoments · v0.3.1

Cumulants and centered moments on every positive integral ray.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Asym.Ray

open Filter Finset Curve Topology


open Real MeasureTheory

/-- Product of the two endpoints in units of the row index. -/
def endpoints (A : ℕ) : ℝ := (A:ℝ) * (A+1)

/-- Midpoint of the same interval in units of the row index. -/
def middle (A : ℕ) : ℝ := (A:ℝ) + 1/2

/-- Inclusive reciprocal sum from A n to (A+1)n. -/
def harmonic (A n d : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), 1 / ((A*n+i : ℕ) : ℝ)^d

/-- Translated cumulant of order j+1. -/
def cumulant (A n j : ℕ) : ℝ :=
  4 * (j.factorial : ℝ) * harmonic A n (j+1) - (if j = 0 then point A else 0)

/-- Moment about the center of the chosen ray. -/
def centered (A : ℕ) (w : ℕ → ℝ → ℝ) (n k : ℕ) : ℝ :=
  expect w n (fun t => (t-point A)^k)

/-- Moment identities for the tilted kernel at a fixed integral ray. -/
structure Law (A : ℕ) (w : ℕ → ℝ → ℝ) : Prop where
  /-- Positive left endpoint. -/
  pos : 0 < A
  /-- Positive density at each positive argument. -/
  nonneg : ∀ n : ℕ, 0 < n → ∀ t : ℝ, 0 < t → 0 ≤ w n t
  /-- Integrability of every centered power. -/
  integrable : ∀ n : ℕ, 0 < n → ∀ k : ℕ,
    IntegrableOn (fun t => w n t * (t-point A)^k) (Set.Ioi 0)
  /-- Normalization. -/
  mass : ∀ n : ℕ, 0 < n → centered A w n 0 = 1
  /-- Derivative of the exponential generating series. -/
  recurrence : ∀ n : ℕ, 0 < n → ∀ k : ℕ, centered A w n (k+1) =
    ∑ j ∈ range (k+1), (k.choose j : ℝ) * cumulant A n j * centered A w n (k-j)

variable {A : ℕ}

/-- Telescoping the unit-increment bounds of the diagonal computation
gives the correct two endpoint terms at general A. -/
theorem harmonic_bound (hA : 0 < A) (d : ℕ) (h : ∀ x : ℝ, 1 ≤ x →
    |primitive d (x+1) - primitive d x - 1/x^d| ≤ 3*(1/x)^4)
    {n : ℕ} (hn : 0 < n) :
    |harmonic A n d - (primitive d (((A:ℝ)+1)*n) - primitive d ((A:ℝ)*n) +
      1/(((A:ℝ)+1)*n)^d)| ≤ 3*(1/(n:ℝ))^3 := by
  let f := fun i : ℕ => primitive d ((A*n+i:ℕ):ℝ)
  let a := fun i : ℕ => 1 / ((A*n+i:ℕ):ℝ)^d
  have hi (i : ℕ) : (n:ℝ) ≤ ((A*n+i:ℕ):ℝ) := by
    exact Nat.cast_le.mpr ((Nat.le_mul_of_pos_left n hA).trans (Nat.le_add_right _ _))
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have he (i : ℕ) : |f (i+1) - f i - a i| ≤ 3*(1/(n:ℝ))^4 := by
    unfold f a
    rw [← Nat.add_assoc, Nat.cast_succ]
    exact (h _ (hn'.trans (hi i))).trans (by gcongr; exact_mod_cast hi i)
  have hs : |∑ i ∈ range n, (f (i+1) - f i - a i)| ≤ 3*(1/(n:ℝ))^3 := by
    calc
      _ ≤ ∑ i ∈ range n, |f (i+1) - f i - a i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ range n, 3*(1/(n : ℝ))^4 := sum_le_sum (fun i _ => he i)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; field_simp
  rw [sum_sub_distrib, sum_range_sub] at hs
  rw [harmonic, sum_range_succ]
  have e2 : ((A*n+n:ℕ):ℝ) = ((A:ℝ)+1)*n := by push_cast; ring
  rw [e2, add_sub_add_right_eq_sub, abs_sub_comm]
  simpa only [f,a,Nat.add_zero,e2,Nat.cast_mul] using hs

/-- Reciprocal sums with the full second-order correction. -/
theorem harmonic_error (hA : 0 < A) (d : ℕ) (h : ∀ x : ℝ, 1 ≤ x →
    |primitive d (x+1) - primitive d x - 1/x^d| ≤ 3*(1/x)^4) :
    Err 3 (fun n => harmonic A n d - (primitive d (((A:ℝ)+1)*n) -
      primitive d ((A:ℝ)*n) + 1/(((A:ℝ)+1)*n)^d)) :=
  Err.bound 3 (fun _ hn => harmonic_bound hA d h hn)

/-- Both corrections to the mean. -/
theorem mean (hA : 0 < A) :
    Expansion (fun n => cumulant A n 0) (4*middle A/endpoints A)
      (2*middle A/(3*endpoints A^2)) := by
  refine ((harmonic_error hA 1 (fun _ => step_one)).scale 4).eq ?_
  intro n hn
  have hp : (n:ℝ) ≠ 0 := by positivity
  have ha : (A:ℝ) ≠ 0 := by positivity
  have hb : (A:ℝ)+1 ≠ 0 := by positivity
  simp only [cumulant, Nat.factorial_zero, Nat.cast_one, ite_true, point, eps, middle,
    endpoints,primitive,log_mul hb hp,log_mul ha hp,log_div hb ha]
  field_simp
  ring

/-- Both endpoints of the variance. -/
theorem variance (hA : 0 < A) :
    Expansion (fun n => cumulant A n 1) (4/endpoints A)
      (2*(2*endpoints A+1)/endpoints A^2) := by
  refine ((harmonic_error hA 2 (fun _ => step_two)).scale 4).eq ?_
  intro n hn
  norm_num [cumulant, eps, endpoints, primitive]
  field_simp
  ring

/-- The third cumulant starts at the second inverse power. -/
theorem skew (hA : 0 < A) :
    Expansion (fun n => cumulant A n 2) 0 (8*middle A/endpoints A^2) := by
  refine (((harmonic_error hA 3 (fun _ => step_three)).scale 8).plus
    ((Err.basic 3).scale (8/((A:ℝ)+1)^3))).eq ?_
  intro n hn
  norm_num [cumulant, eps, endpoints, middle, primitive, Nat.factorial]
  field_simp
  ring

/-- For a positive integral ray the least rate is at least n. -/
theorem harmonic_cost (hA : 0 < A) (j : ℕ) :
    Err j (fun n => harmonic A n (j+1)) := by
  apply (invSum_bound j).dom
  intro n hn
  have h : n ≤ A*n := Nat.le_mul_of_pos_left n hA
  rw [abs_of_nonneg (by unfold harmonic; positivity)]
  apply sum_le_sum
  intro i _
  gcongr

/-- Each non-first cumulant is bounded by the corresponding reciprocal sum. -/
theorem cumulant_bound (hA : 0 < A) (j : ℕ) (hj : j ≠ 0) :
    Err j (fun n => cumulant A n j) := by
  simpa only [cumulant, ite_eq_right hj, sub_zero] using
    (harmonic_cost hA j).scale (4*j.factorial)

/-- A common estimate for every cumulant. -/
theorem cumulant_cost (hA : 0 < A) (j : ℕ) :
    Err ((j+2)/2) (fun n => cumulant A n j) := by
  by_cases h : j = 0
  · subst j
    exact (mean hA).first
  exact (cumulant_bound hA j h).weaken (by omega)

namespace Law

variable {w : ℕ → ℝ → ℝ}

/-- Every fixed centered moment gains at least half its order, rounded up. -/
theorem cost (M : Law A w) (a : ℕ) :
    Err ((a+1)/2) (fun n => centered A w n a) := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    cases a with
    | zero =>
      exact (Err.const 1).eq fun n hn => (M.mass n hn).symm
    | succ k =>
      let b := fun j n => (k.choose j : ℝ) * cumulant A n j * centered A w n (k-j)
      have hb (j : ℕ) (hj : j ∈ range (k+1)) : Err ((k+1+1)/2) (b j) := by
        have hj' := mem_range.mp hj
        have hk := ih (k-j) (by omega)
        exact ((((cumulant_cost M.pos j).scale (k.choose j)).times hk).weaken (by omega))
      exact (Err.sum (range (k+1)) b hb).eq (fun n hn => (M.recurrence n hn k).symm)

/-- The centered mean. -/
theorem first (M : Law A w) : Expansion (fun n => centered A w n 1)
    (4*middle A/endpoints A) (2*middle A/(3*endpoints A^2)) := by
  refine (mean M.pos).eq ?_ rfl rfl
  intro n hn
  simpa [M.mass n hn] using (M.recurrence n hn 0).symm

/-- Second moment including the square of the mean shift. -/
theorem second (M : Law A w) : Expansion (fun n => centered A w n 2)
    (4/endpoints A) ((20*endpoints A+6)/endpoints A^2) := by
  refine (((mean M.pos).times M.first).plus (variance M.pos)).eq ?_ (by ring) ?_
  · intro n hn
    simpa [M.mass n hn, sum_range_succ] using (M.recurrence n hn 1).symm
  · have hp := M.pos
    unfold middle endpoints
    field_simp
    ring

/-- Third moment including the cross terms with the moving mean. -/
theorem third (M : Law A w) : Expansion (fun n => centered A w n 3)
    0 (56*middle A/endpoints A^2) := by
  refine ((((mean M.pos).times M.second).plus
    (((variance M.pos).scale 2).times M.first)).plus (skew M.pos)).eq ?_ (by ring) (by ring)
  intro n hn
  simpa [M.mass n hn, sum_range_succ] using (M.recurrence n hn 2).symm

/-- Fourth moment through order two. -/
theorem fourth (M : Law A w) : Expansion (fun n => centered A w n 4)
    0 (48/endpoints A^2) := by
  have hc : Expansion (fun n => cumulant A n 3) 0 0 := by
    simpa [Expansion] using cumulant_bound M.pos 3 (by decide)
  refine (((((mean M.pos).times M.third).plus (((variance M.pos).scale 3).times
    M.second)).plus (((skew M.pos).scale 3).times M.first)).plus hc).eq ?_ (by ring) (by ring)
  intro n hn
  simpa [M.mass n hn, sum_range_succ, show (3:ℕ).choose 2 = 3 by decide] using
    (M.recurrence n hn 3).symm

end Law

end OddZeta.Asym.Ray
end

#lint+ docBlameThm
