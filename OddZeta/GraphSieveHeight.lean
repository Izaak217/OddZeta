module

import Batteries.Tactic.Lint
public import OddZeta.GraphSieveScale
public import OddZeta.GraphSieveCrossBase
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.GraphSieveHeight · v0.3.1

Uniform polynomial heights for the determinant argument at all nodes.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Finset


variable {ι ξ : Type} [Fintype ξ] [DecidableEq ξ] {T : Finset (ι → ℤ)}
    {A : ξ → ι → ℤ} {L X : ℕ}

/-- Height of any parameterized shift with polynomially bounded steps. -/
theorem shift_height (ha : ∀ j i, (A j i).natAbs ≤ X^2) (hL : L ≤ X)
    {t : ξ → ℕ} (ht : t ∈ box ξ L) (i : ι) :
    (shift A t i).natAbs ≤ Fintype.card ξ * X^3 := by
  unfold shift
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : ξ, X^2 * X := sum_le_sum fun j _ => by
      rw [Int.natAbs_mul,Int.natAbs_natCast]
      exact Nat.mul_le_mul (ha j i) ((mem_box.mp ht j).le.trans hL)
    _ = _ := by rw [sum_const,smul_eq_mul,card_univ,← pow_succ]

/-- A single logarithmic budget controls every determinant occurring
in the first crossing, including translated bases and scaled directions. -/
theorem height_budget (hx : 2*Fintype.card ξ + 1 ≤ X) (hL : L ≤ X)
    (ha : ∀ j i, (A j i).natAbs ≤ X^2) (hz : ∀ z ∈ T, ∀ i, (z i).natAbs ≤ X^2)
    (q : ℕ) (hq : q ≤ L) (x : ι → ℤ) (hh : x ∈ back T A L)
    (t : ξ → ℕ) (ht : t ∈ box ξ L) (e : ι × ι) (j : ξ) :
    (det (fun i => A j i * (q:ℤ)) (row x A t) e).natAbs.primeFactors.card ≤
      budget (X^2:ℝ) := by
  have hx' : 0 < X := by omega
  have h : 2*((X^2)^2)^2 < 2^budget (X^2:ℝ) := by
    simpa using budget_bound (show 0 < X^2 by positivity)
  refine determinant_budget (H := (X^2)^2) ?_ ?_ h e
  · intro i
    rw [Int.natAbs_mul,Int.natAbs_natCast,pow_two (X^2)]
    exact Nat.mul_le_mul (ha j i) ((hq.trans hL).trans (Nat.le_self_pow (by decide) X))
  · intro i
    obtain ⟨z,hz',u,hu,rfl⟩ := mem_back.mp hh
    have h₀ : (row (z - shift A u) A t i).natAbs ≤
        (z i).natAbs + (shift A u i).natAbs + (shift A t i).natAbs :=
      (Int.natAbs_add_le _ _).trans (Nat.add_le_add_right (Int.natAbs_sub_le _ _) _)
    have he : X^2 ≤ X^3 := Nat.pow_le_pow_right hx' (by decide)
    refine h₀.trans ((Nat.add_le_add (Nat.add_le_add ((hz z hz' i).trans he)
      (shift_height ha hL hu i)) (shift_height ha hL ht i)).trans ?_)
    calc
      _ = (2 * Fintype.card ξ + 1) * X^3 := by ring
      _ ≤ X * X^3 := Nat.mul_le_mul_right _ hx
      _ = _ := by ring

end OddZeta.GraphSieve
end

#lint+ docBlameThm
