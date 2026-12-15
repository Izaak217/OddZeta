module

import Batteries.Tactic.Lint
public import OddZeta.GraphSieveBorder
public import OddZeta.GraphSieveTree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.GraphSieveLeaf · v0.3.1

Combination of local densities and the strided large-prime estimate
at the first crossing of the cutoff.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Finset


variable {ι ξ : Type} [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
    {G : Finset (ι × ι)} {P Q : Finset Nat.Primes} {T : Finset (ι → ℤ)}
    {A : ξ → ι → ℤ} {d : ι → ℕ} {L K : ℕ} {a V : ℝ}

/-- Three contributions at a leaf: the boundary for the prescribed
pattern, the counted first crossings, and the unused Euler factors. -/
theorem gap_triangle (G : Finset (ι × ι)) (P Q : Finset Nat.Primes)
    (T : Finset (ι → ℤ)) (L : ℕ) :
    |gap G P Q T| * L ≤
      |((events G Q T).card:ℝ) - prob G Q * T.card| * L +
      (cross G P Q T).card * (L:ℝ) + prob G Q * T.card * ((1-good G P) * L) := by
  have he : ((node G P Q T).card:ℝ) + (cross G P Q T).card = (events G Q T).card :=
    by exact_mod_cast node_cross G T P Q
  have h : gap G P Q T = (((events G Q T).card:ℝ) - prob G Q * T.card) -
      (cross G P Q T).card + prob G Q * T.card * (1-good G P) := by
    rw [gap,← he]
    ring
  have hp : 0 ≤ prob G Q * T.card * (1-good G P) := mul_nonneg
    (mul_nonneg (prob_nonneg G Q) (by positivity)) (sub_nonneg.mpr (good_le G P))
  rw [h]
  refine (mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
    (add_le_add_left (abs_sub _ _) _)) (Nat.cast_nonneg L)).trans_eq ?_
  rw [abs_of_nonneg hp,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (cross G P Q T).card)]
  ring

/-- Complete geometric hypotheses for the two-sided estimate. -/
structure LatticeBounds (G : Finset (ι × ι)) (T : Finset (ι → ℤ))
    (A : ξ → ι → ℤ) (d : ι → ℕ) (L K : ℕ) (V : ℝ) : Prop where
  /-- The shifts generate every scaled coordinate axis. -/
  span : ∀ i, ∃ c : ξ → ℤ, ∀ l, ∑ j, c j * A j l = if l = i then (d i:ℤ) else 0
  /-- The original count and all necessary boundary counts. -/
  border : Border T A L V
  /-- Uniform determinant factor budget throughout the enlarged set. -/
  height : ∀ q : ℕ, q ≤ L → ∀ x ∈ back T A L, ∀ t ∈ box ξ L, ∀ e ∈ G, ∀ j,
    (det (fun i => A j i * (q:ℤ)) (row x A t) e).natAbs.primeFactors.card ≤ K

/-- A first crossing incurs precisely the weighted cost needed in the
truncated sieve tree. -/
theorem leaf_bound (hG : ∀ e ∈ G, e.1 ≠ e.2)
    (ha : 0 < a) (ha' : a ≤ 1) (hL : 0 < L)
    (h : LatticeBounds G T A d L K V)
    (hd : ∀ p ∈ P ∪ Q, ∀ i, ¬ p.val ∣ d i)
    (hdis : Disjoint P Q) (hq : modulus Q ≤ L)
    (hstop : ∀ p ∈ P, L < p.val*modulus Q) :
    |gap G P Q T| * L ≤ charge G a Q *
      (V * (L:ℝ)^a * (1 + 2*(tailCost G.card (Fintype.card ξ) K:ℝ) + mass G a)) := by
  let R := (tailCost G.card (Fintype.card ξ) K:ℝ)
  have hp := prob_nonneg G Q
  have hv : 0 ≤ V := (Nat.cast_nonneg _).trans h.border.size
  have hr : 0 ≤ R := by unfold R; positivity
  have hc := crossing h.span hG hd hdis hq hstop (h.height _ hq)
  have h₁ := pattern_gap (G := G) h.span (fun p hp' => hd p (mem_union_right _ hp')) hq h.border
  have h₂ := split_power (modulus_pos Q) hq ha
  have h₃ := tail_loss hG ha ha' hL hstop
  refine (gap_triangle G P Q T L).trans ?_
  have hx := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hp hv)
  have hy : (cross G P Q T).card * (L:ℝ) ≤
      prob G Q * V * (modulus Q:ℝ) * (2*R) := by
    refine hc.trans ?_
    calc
      _ ≤ prob G Q * V * R * (2 * modulus Q) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h.border.outer hp) hr) (by positivity)
      _ = _ := by ring
  have hz := mul_le_mul (mul_le_mul_of_nonneg_left h.border.size hp) h₃
    (mul_nonneg (sub_nonneg.mpr (good_le G P)) (by positivity)) (mul_nonneg hp hv)
  refine (add_le_add (add_le_add (h₁.trans hx)
    (hy.trans (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ 2*R)))) hz).trans_eq ?_
  unfold charge R
  ring

/-- The complete finite-prime discrepancy for an arbitrary collection
of integral rows satisfying the geometric estimates. -/
theorem finite_sieve (hG : ∀ e ∈ G, e.1 ≠ e.2)
    (ha : 0 < a) (ha' : a ≤ 1) (hL : 0 < L)
    (h : LatticeBounds G T A d L K V) (hd : ∀ p ∈ P, ∀ i, ¬ p.val ∣ d i) :
    |((node G P ∅ T).card:ℝ) - good G P * T.card| * L ≤
      V * (L:ℝ)^a * (1 + 2*(tailCost G.card (Fintype.card ξ) K:ℝ) + mass G a) *
        Real.exp (mass G a) := by
  have hv : 0 ≤ V := (Nat.cast_nonneg _).trans h.border.size
  have hm : 0 ≤ mass G a := tsum_nonneg (weight_nonneg G a)
  exact sieve_root (fun p => ∀ i, ¬ p.val ∣ d i) hG ha hL (by positivity)
    (fun _ _ => leaf_bound hG ha ha' hL h) hd

end OddZeta.GraphSieve
end

#lint+ docBlameThm
