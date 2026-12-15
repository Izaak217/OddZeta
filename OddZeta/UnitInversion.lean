module

import Batteries.Tactic.Lint
public import OddZeta.UnitCongruences
public import OddZeta.PrimitiveCount
public import OddZeta.ExactParts
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.UnitInversion · v0.3.1

Coordinatewise inclusion-exclusion for arbitrary prescribed prime sets.
The auxiliary divisors may overlap or coincide.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve.Units

open Finset Filter
open scoped Topology

open ArithmeticFunction Curve Asym
variable {B : ℕ}

/-- Count exact units by inclusion-exclusion, including zero entries. -/
theorem one_component (hB : 0 < B) (x : ℕ) :
    (if B.Coprime x then (1:ℝ) else 0) =
      ∑ n ∈ B.divisors, if n ∣ x then (moebius n : ℝ) else 0 := by
  have he : B.divisors.filter (· ∣ x) = (B.gcd x).divisors := by
    ext n
    rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors,Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,(Nat.gcd_pos_of_pos_left x hB).ne'⟩,
      fun h => ⟨⟨h.1.1,hB.ne'⟩,h.1.2⟩⟩
  rw [← sum_filter,he,Plane.sum_mobius]

/-- The expected proportion of units is φ(B)/B. -/
theorem one_density (hB : 0 < B) :
    (∑ n ∈ B.divisors, (moebius n:ℝ) / n) = (B.totient:ℝ) / B := by
  have hi := sum_eq_iff_sum_mul_moebius_eq (f := fun n => (n.totient:ℝ))
    (g := fun n => (n:ℝ)) |>.mp (by
      intro n _
      rw [← Nat.cast_sum,Nat.sum_totient]) B hB
  rw [Nat.sum_divisorsAntidiagonal (fun m n => (moebius m:ℝ) * n)] at hi
  rw [← hi,Finset.sum_div]
  apply sum_congr rfl
  intro n hn
  have hm : (0:ℝ) < B := Nat.cast_pos.mpr hB
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hn)
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hn) hp.ne']
  field_simp

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- All squarefree divisor choices, one for each coordinate. -/
def choices (ι : Type) [Fintype ι] [DecidableEq ι] (B : ℕ) : Finset (ι → ℕ) :=
  Fintype.piFinset (fun _ => B.divisors)

/-- The cost in the error is only the number of divisor choices. -/
theorem choices_card (ι : Type) [Fintype ι] [DecidableEq ι] (B : ℕ) :
    (choices ι B).card = B.divisors.card ^ Fintype.card ι := by
  simp [choices,Fintype.card_piFinset]

/-- Product of the individual Möbius coefficients. -/
def coeff (b : ι → ℕ) : ℝ := ∏ i, (moebius (b i) : ℝ)

omit [DecidableEq ι] in
/-- Every coefficient has absolute value at most one. -/
theorem coeff_le (b : ι → ℕ) : |coeff b| ≤ 1 := by
  rw [coeff, Finset.abs_prod]
  have he : (∏ i, |(moebius (b i) : ℝ)|) ≤ ∏ _i : ι, (1:ℝ) := by
    refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
    exact_mod_cast abs_moebius_le_one (n := b i)
  simpa using he

/-- Exact unit selection after dividing the scales. -/
def mask (B : ℕ) (d : ι → ℕ) (z : ι → ℤ) : Prop :=
  ∀ i, B.Coprime (z i / (d i:ℤ)).natAbs

open scoped Classical in
/-- The unit mask is a signed sum of coordinatewise divisibilities. -/
theorem mask_sum (hB : 0 < B) (d : ι → ℕ) (z : ι → ℤ) :
    (if mask B d z then (1:ℝ) else 0) =
    ∑ b ∈ choices ι B, coeff b * (if multiple d b z then 1 else 0) := by
  let x := fun i => (z i / (d i:ℤ)).natAbs
  have hr : (if mask B d z then (1:ℝ) else 0) =
      ∏ i, if B.Coprime (x i) then (1:ℝ) else 0 := by
    rw [prod_boole]
    by_cases e : mask B d z
    · rw [ite_eq_left e, ite_eq_left (fun i (_ : i ∈ (univ : Finset ι)) => e i)]
    · rw [ite_eq_right e, ite_eq_right (fun he => e (fun i => he i (mem_univ i)))]
  rw [hr]
  simp_rw [one_component hB]
  rw [prod_univ_sum (fun _ : ι => B.divisors)
    (fun i n => if n ∣ x i then (moebius n:ℝ) else 0)]
  refine sum_congr rfl fun b _ => ?_
  rw [prod_ite_zero, mul_ite, mul_one, mul_zero]
  simp only [mem_univ,forall_const,coeff,multiple,x]
  split <;> rename_i h₁ <;> simp [h₁]

/-- Averaged main term of the unit mask. -/
theorem density (ι : Type) [Fintype ι] [DecidableEq ι] (S : Finset Nat.Primes) :
    ∑ b ∈ choices ι (primeBase S), coeff b / (∏ i, (b i:ℝ)) =
      partDensity S ^ Fintype.card ι := by
  rw [partDensity_eq,← one_density (primeBase_pos S),
    ← card_univ (α := ι),← prod_const,
    prod_univ_sum (fun _ : ι => (primeBase S).divisors) (fun _ n => (moebius n:ℝ) / n)]
  refine sum_congr rfl fun b _ => ?_
  rw [prod_div_distrib,coeff]

end OddZeta.GraphSieve.Units
end

#lint+ docBlameThm
