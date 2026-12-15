module

import Batteries.Tactic.Lint
public import OddZeta.SearchGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseBisectResidues · v0.3.1

The integer parametrization of a line by its least residue and nonnegative steps.
-/

@[expose] public section

section
namespace OddZeta.Search.Phase.Bisect

open Finset

/-- The least nonnegative residue solving a n + j = 0 modulo q. -/
def residue (q : ℕ) (a j : ℤ) : ℕ := (Search.solve (-j) a q).toNat

/-- Natural order of a point on this line. -/
def index (q : ℕ) (a j : ℤ) (t : ℕ) : ℕ := residue q a j + q*t

/-- Integer coordinate recovered using the exact quotient on the progression. -/
def point (q : ℕ) (a j : ℤ) (t : ℕ) : ℤ := (a*index q a j t + j) / q

variable {q n : ℕ} {a j m : ℤ}

/-- The modular solver already returns a nonnegative integer. -/
theorem residue_eq (hq : 0 < q) (a j : ℤ) :
    (residue q a j : ℤ) = Search.solve (-j) a q :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity : (q:ℤ) ≠ 0))

/-- The chosen residue is below the modulus. -/
theorem residue_lt (hq : 0 < q) (a j : ℤ) : residue q a j < q := by
  have h : (residue q a j : ℤ) < q := by
    rw [residue_eq hq,Search.solve]
    exact Int.emod_lt_of_pos _ (by positivity)
  exact_mod_cast h

/-- The divisibility is valid even for negative labels or slopes. -/
theorem residue_divides (hq : 0 < q) (hc : Nat.Coprime a.natAbs q) (j : ℤ) :
    (q:ℤ) ∣ a*residue q a j + j := by
  rw [residue_eq hq]
  have h : IsCoprime a (q:ℤ) := by
    rwa [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
  rw [← dvd_neg,show -(a*Search.solve (-j) a q + j) = -j - Search.solve (-j) a q * a by ring]
  exact Search.solve_spec (-j) h

/-- Every point has precisely its assigned integer label. -/
theorem label_index (hq : 0 < q) (hc : Nat.Coprime a.natAbs q) (j : ℤ) (t : ℕ) :
    (q:ℤ)*point q a j t - a*index q a j t = j := by
  have h : (q:ℤ) ∣ a*index q a j t + j := by
    rw [index,Nat.cast_add,Nat.cast_mul,show a*((residue q a j:ℤ)+q*t) + j =
      (a*residue q a j+j) + q*(a*t) by ring]
    exact dvd_add (residue_divides hq hc j) (dvd_mul_right _ _)
  rw [point,Int.mul_ediv_cancel' h]
  ring

/-- Conversely, every nonnegative order with this label is reached exactly. -/
theorem on_line (hq : 0 < q) (hc : Nat.Coprime a.natAbs q)
    (hj : (q:ℤ)*m-a*n = j) :
    ∃ t, index q a j t = n ∧ point q a j t = m := by
  have hg : IsCoprime a (q:ℤ) := by
    rwa [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
  have hd : (q:ℤ) ∣ (n:ℤ) - residue q a j := by
    apply hg.symm.dvd_of_dvd_mul_left
    rw [show a*((n:ℤ)-residue q a j) = q*m - (a*residue q a j+j) by linarith only [hj]]
    exact dvd_sub (dvd_mul_right _ _) (residue_divides hq hc j)
  obtain ⟨u,hu⟩ := hd
  have hp : 0 ≤ u := by
    by_contra! h
    have h₁ := mul_le_mul_of_nonneg_left (show u ≤ -1 by omega)
      (Nat.cast_nonneg q : (0:ℤ) ≤ q)
    have h₂ := residue_lt hq a j
    omega
  have he : index q a j u.toNat = n := by
    have he' : (index q a j u.toNat:ℤ) = n := by
      rw [index,Nat.cast_add,Nat.cast_mul,Int.toNat_of_nonneg hp]
      omega
    exact_mod_cast he'
  refine ⟨u.toNat,he,?_⟩
  have h := label_index hq hc j u.toNat
  rw [he] at h
  exact mul_left_cancel₀ (by positivity : (q:ℤ) ≠ 0) (by linarith only [h,hj])

/-- The parameter is unique as soon as the denominator is positive. -/
theorem index_injective (hq : 0 < q) (a j : ℤ) : Function.Injective (index q a j) :=
  fun _ _ he => Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel he)

end OddZeta.Search.Phase.Bisect
end

#lint+ docBlameThm
