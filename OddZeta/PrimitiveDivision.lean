module

import Batteries.Tactic.Lint
public import OddZeta.LocalApplications
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-! # Primitive vectors at the optimal scale · v0.3.1

Division preserves every prescribed prime part and the strict box inequalities
in Theorem 8.2. The elementary density saving also applies to the Euler product.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Asym

open Curve Filter Finset Approx

variable {ι : Type}


/-- The phases used for fractions with a common denominator. -/
def linRows (α : ι → ℝ) (n : ℕ) (i : ι) : ℝ := α i * n

/-- No divisor greater than one divides every entry of a nonnegative vector. -/
def JointlyPrimitive (D : ℕ) (P : ι → ℕ) : Prop :=
  ∀ g : ℕ, g ∣ D → (∀ i, g ∣ P i) → g ≤ 1

/-- The linear model has no affine or reciprocal correction. -/
theorem linear_data {a : ℝ} (h : Transcendental ℚ a) (ha : (a:ℂ) ∈ curvePeriodField) :
    PhaseData (fun n : ℕ => a * n) a 0 0 := by
  refine ⟨h, ha, by simp, by simp, 1, one_pos, ?_⟩
  filter_upwards with n
  simp only [add_zero, sub_self, mul_zero, abs_zero]
  positivity

/-- A strict nearest-integer inequality survives division of both entries. -/
theorem divide_round {a t : ℝ} {g q : ℕ} (hg : 0 < g) (ht : t ≤ 1/2)
    (he : distZ (a * (↑(g*q) : ℝ)) < t) (hd : (g:ℤ) ∣ round (a * (↑(g*q) : ℝ))) :
    distZ (a * q) < t/g ∧ round (a * (↑(g*q) : ℝ)) = g * round (a * q) := by
  have hp : (0:ℝ) < g := by exact_mod_cast hg
  obtain ⟨z,hz⟩ := hd
  unfold distZ at he
  rw [hz, Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
    show a * (g*q:ℝ) - g*z = (a*q-z)*g by ring, abs_mul, abs_of_pos hp] at he
  have hu := (lt_div_iff₀ hp).mpr he
  have hh : t / (g:ℝ) ≤ 1/2 := by
    rw [div_le_iff₀ hp]
    have : (1:ℝ) ≤ g := by exact_mod_cast hg
    linarith
  have hr : round (a*q) = z := by
    rw [round_eq_iff, Set.mem_Ico]
    obtain ⟨h₁,h₂⟩ := abs_lt.mp (hu.trans_le hh)
    constructor <;> linarith
  exact ⟨by rw [distZ,hr]; exact hu, by rw [hr,hz]⟩

/-- Dividing by a common divisor preserves all parts if those parts
themselves have no common divisor. -/
theorem primitive_division {S : Finset Nat.Primes} {α : ι → ℝ} {X : ℝ}
    {D g q : ℕ} {P : ι → ℕ} {t : ι → ℝ} (hx : 0 < X) (hg : 0 < g)
    (ht : ∀ i, t i ≤ 1/2) (hc : JointlyPrimitive D P)
    (hn : g*q ∈ exactRows S (linRows α) X D P t)
    (hne : ∀ i, round (linRows α (g*q) i) ≠ 0)
    (hd : ∀ i, g ∣ (round (linRows α (g*q) i)).natAbs) :
    g.Coprime (primeBase S) ∧ q ∈ exactRows S (linRows α) (X/g) D P (fun i => t i/g) := by
  obtain ⟨hl, hu, he, hh⟩ := mem_exactRows.mp hn
  have hp : (0:ℝ) < g := by exact_mod_cast hg
  have hn' : g*q ≠ 0 := (Nat.cast_pos.mp (hx.trans_le hl)).ne'
  have hq : q ≠ 0 := right_ne_zero_of_mul hn'
  have hc' : sPart S g ≤ 1 := by
    apply hc
    · rw [← he]
      exact sPart_dvd_sPart S (Nat.dvd_mul_right g q) hn'
    · intro i
      rw [← (hh i).2]
      exact sPart_dvd_sPart S (hd i) (Int.natAbs_ne_zero.mpr (hne i))
  have h1 := le_antisymm hc' (sPart_pos S g)
  refine ⟨(sPart_eq_one_iff S hg.ne').mp h1, ?_⟩
  rw [sPart_mul S hg.ne' hq,h1,one_mul] at he
  rw [Nat.cast_mul,mul_comm] at hl hu
  apply mem_exactRows.mpr
  refine ⟨(div_le_iff₀ hp).mpr hl,?_,he,?_⟩
  · rw [← mul_div_assoc]
    exact (lt_div_iff₀ hp).mpr hu
  intro i
  obtain ⟨hi,hr⟩ := divide_round (a := α i) (q := q) hg (ht i) (hh i).1 (Int.natCast_dvd.mpr (hd i))
  refine ⟨hi,?_⟩
  have hnz := hne i
  have hp' := (hh i).2
  unfold linRows at hnz hp' ⊢
  rw [hr] at hnz
  rw [hr,Int.natAbs_mul,Int.natAbs_natCast,sPart_mul S hg.ne'
    (Int.natAbs_ne_zero.mpr (right_ne_zero_of_mul hnz)),h1,one_mul] at hp'
  exact hp'

/-- An irrational coordinate forces every quotient row to tend to infinity,
uniformly over the possible common divisors. -/
theorem quotient_large {a : ℝ} (ha : Irrational a) (Y : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ g q : ℕ, 0 < g → X ≤ (↑(g*q):ℝ) →
      distZ (a*q) < (1/2)/(g:ℝ) → Y ≤ X/g ∨ 2*X ≤ (↑(g*q):ℝ) := by
  have h : ∀ᶠ X : ℝ in atTop, ∀ q ∈ range (⌈2*Y⌉₊+1),
      (q:ℝ) / (2 * distZ (a*q)) < X :=
    (range _).eventually_all.mpr fun _ _ => eventually_gt_atTop _
  filter_upwards [h, eventually_gt_atTop 0] with X hx hX
  intro g q hg hl hd
  have hp : (0:ℝ) < g := by exact_mod_cast hg
  have he : (0:ℝ) < q := by
    by_contra! hz
    rw [Nat.cast_mul] at hl
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hp.le hz)) (hX.trans_le hl)
  by_contra! hh
  have hq : (q:ℝ) < 2*Y := by
    have ht := hh.2
    rw [Nat.cast_mul,mul_comm] at ht
    exact ((lt_div_iff₀ hp).mpr ht).trans (by rw [mul_div_assoc]; linarith [hh.1])
  have hm : q ∈ range (⌈2*Y⌉₊+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.cast_le.mp (hq.le.trans (Nat.le_ceil _))))
  have hn : 0 < distZ (a*q) := by
    apply abs_pos.mpr
    intro hz
    apply ha.ne_rational (round (a*q)) (q:ℤ)
    rw [Int.cast_natCast,eq_div_iff he.ne']
    exact sub_eq_zero.mp hz
  have hb := (div_lt_iff₀ (by positivity : 0 < 2 * distZ (a*q))).mp (hx q hm)
  rw [Nat.cast_mul] at hl
  have hh' := hb.trans_le (mul_le_mul_of_nonneg_right hl (by positivity))
  have := mul_lt_mul_of_pos_right ((lt_div_iff₀ hp).mp hd) he
  nlinarith

/-- For at least two fractions, the sum of the divisor densities for
all g ≥ 2 costs at most half of the unsieved main term. -/
theorem divisor_density_sum {d : ℕ} (hd : 2 ≤ d) (N : ℕ) :
    ∑ j ∈ range N, 1 / ((j:ℝ)+2)^(d+1) ≤ 1/2 := by
  let f := fun j : ℕ => 1 / (2*((j:ℝ)+1))
  calc
    _ ≤ ∑ j ∈ range N, (f j - f (j+1)) := by
      apply sum_le_sum
      intro j _
      have hj : (0:ℝ) ≤ j := Nat.cast_nonneg _
      calc
        _ ≤ 1 / ((j:ℝ)+2)^3 := one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by linarith) (by omega))
        _ ≤ _ := by
          unfold f
          push_cast
          rw [show (j:ℝ)+1+1 = j+2 by ring]
          field_simp
          nlinarith
    _ = f 0 - f N := sum_range_sub' f N
    _ ≤ _ := by
      have h : 0 ≤ f N := by unfold f; positivity
      exact (sub_le_self _ h).trans_eq (by norm_num [f])

/-- A finite family of scaled boxes cannot cover the original box
if their total discrepancy is smaller than the density saving. -/
theorem exists_outside_multiples {d N : ℕ} (hd : 2 ≤ d)
    (s : Finset ℕ) (small : ℕ → Finset ℕ) {V E : ℝ} (hv : 0 ≤ V)
    (hl : V - E ≤ (s.card:ℝ))
    (hu : ∀ j ∈ range N, ((small j).card:ℝ) ≤ V * (1 / ((j:ℝ)+2)^(d+1)) + E)
    (hc : ((N:ℝ)+1) * E < V/2) :
    ∃ n ∈ s, ∀ j ∈ range N, ∀ q ∈ small j, n ≠ (j+2)*q := by
  classical
  let t := fun j : ℕ => (small j).image (fun q => (j+2)*q)
  have hb : ((range N |>.biUnion t).card:ℝ) ≤ ∑ j ∈ range N, ((small j).card:ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr (card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le)))
  have h := hb.trans (sum_le_sum hu)
  rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at h
  have hm := mul_le_mul_of_nonneg_left (divisor_density_sum hd N) hv
  have hs : ¬s ⊆ (range N).biUnion t := by
    intro hsub
    have hu' := (Nat.cast_le (α := ℝ)).mpr (card_le_card hsub)
    linarith
  obtain ⟨n,hn,ht⟩ := not_subset.mp hs
  refine ⟨n,hn,?_⟩
  intro j hj q hq he
  exact ht (mem_biUnion.mpr ⟨j,hj,mem_image.mpr ⟨q,hq,he.symm⟩⟩)

end OddZeta.Asym
end

#lint+ docBlameThm
