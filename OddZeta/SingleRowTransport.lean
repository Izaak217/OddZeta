module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.ComputeDegree
/-! # OddZeta.SingleRowTransport · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Polynomial

variable {F : Type*} [CommRing F]

/-- Cleared transport for the affine recurrence
Nᵢ Yᵢ₊₁ = Dᵢ Yᵢ + Lᵢ. No division occurs in this polynomial. -/
noncomputable def transport (N D L : ℕ → F[X]) : ℕ → F[X]
  | 0 => 0
  | h+1 => D h * transport N D L h + L h * ∏ i ∈ range h, N i

/-- An explicit size bound for every positive number of steps. -/
theorem transport_degree {N D L : ℕ → F[X]} {d l : ℕ}
    (hN : ∀ i, (N i).natDegree ≤ d) (hD : ∀ i, (D i).natDegree ≤ d)
    (hL : ∀ i, (L i).natDegree ≤ l) (h : ℕ) :
    (transport N D L (h+1)).natDegree ≤ d*h+l := by
  induction h with
  | zero => simpa [transport] using hL 0
  | succ h ih =>
    have he : (∏ i ∈ range (h+1), N i).natDegree ≤ (h+1)*d := by
      refine (natDegree_prod_le _ _).trans (le_trans
        (sum_le_sum (s:=range (h+1)) (fun i _ => hN i)) ?_)
      simp only [sum_const,card_range,smul_eq_mul,le_refl]
    rw [transport]
    refine (natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans ((Nat.add_le_add (hD _) ih).trans ?_))
      (natDegree_mul_le.trans ((Nat.add_le_add (hL _) he).trans ?_)))
    · rw [Nat.mul_succ]; omega
    · rw [mul_comm (h+1) d]; omega

/-- Evaluation of a cleared recurrence starting from zero. -/
theorem transport_eval {N D L : ℕ → F[X]} {x : F} {Y : ℕ → F} {h : ℕ}
    (h0 : Y 0 = 0)
    (hr : ∀ i < h, eval x (N i) * Y (i+1) = eval x (D i) * Y i + eval x (L i)) :
    eval x (transport N D L h) = (∏ i ∈ range h, eval x (N i)) * Y h := by
  induction h with
  | zero => simp [transport,h0]
  | succ h ih =>
    rw [transport,eval_add,eval_mul,eval_mul,eval_prod,
      ih (fun i hi => hr i (by omega)),prod_range_succ,mul_assoc,hr h (by omega)]
    ring

/-- A return to zero forces a root of the transport polynomial. -/
theorem transport_root {N D L : ℕ → F[X]} {x : F} {Y : ℕ → F} {h : ℕ}
    (h0 : Y 0 = 0) (hh : Y h = 0)
    (hr : ∀ i < h, eval x (N i) * Y (i+1) = eval x (D i) * Y i + eval x (L i)) :
    (transport N D L h).IsRoot x := by
  rw [IsRoot,transport_eval h0 hr,hh,mul_zero]

/-- A set of distinct natural representatives mapped injectively into
roots has cardinality at most the degree. -/
theorem root_count [IsDomain F] {P : F[X]} {S : Finset ℕ} {x : ℕ → F}
    (hn : P ≠ 0) (hi : Set.InjOn x S) (hr : ∀ a ∈ S, P.IsRoot (x a)) :
    S.card ≤ P.natDegree := by
  classical
  rw [← card_image_iff.mpr hi]
  apply card_le_degree_of_subset_roots
  intro z hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  exact (mem_roots hn).mpr (hr a ha)

/-- Natural representatives below p are distinct after reduction. -/
theorem cast_inj {p : ℕ} {S : Finset ℕ} (hs : ∀ b ∈ S, b < p) :
    Set.InjOn (fun b : ℕ => (b:ZMod p)) S := by
  intro b hb a ha he
  have h := congrArg ZMod.val he
  simpa only [ZMod.val_natCast_of_lt (hs b hb),ZMod.val_natCast_of_lt (hs a ha)] using h

end OddZeta.SingleRow

#lint+ docBlameThm

