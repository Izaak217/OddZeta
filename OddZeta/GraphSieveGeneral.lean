module

import Batteries.Tactic.Lint
public import OddZeta.GraphSieveEuler
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.GraphSieveGeneral · v0.3.1

Additional unit conditions need only be proved for the short patterns.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Finset


variable {ι ξ : Type} [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
    {G : Finset (ι × ι)} {P Q : Finset Nat.Primes} {T : Finset (ι → ℤ)}
    {A : ξ → ι → ℤ} {d : ι → ℕ} {L K : ℕ} {a V M : ℝ} {U : Finset (ι → ℤ)} {S : Finset Nat.Primes}


open Filter

omit [Fintype ι] [DecidableEq ι] in
/-- Extra conditions on a row can only remove first crossings. -/
theorem cross_mono (hu : U ⊆ T) : cross G P Q U ⊆ cross G P Q T := by
  intro z hz
  obtain ⟨he,hp⟩ := mem_cross.mp hz
  obtain ⟨hz',hm⟩ := mem_events.mp he
  exact mem_cross.mpr ⟨mem_events.mpr ⟨hu hz',hm⟩,hp⟩

/-- The leaf estimate permits a subset of the counted rows if its
pattern error is known separately. -/
theorem filtered_leaf (hG : ∀ e ∈ G, e.1 ≠ e.2)
    (ha : 0 < a) (ha' : a ≤ 1) (hL : 0 < L)
    (h : LatticeBounds G T A d L K V)
    (hu : U ⊆ T) (hVM : V ≤ M)
    (hd : ∀ p : Nat.Primes, p ∉ S → ∀ i, ¬ p.val ∣ d i)
    (hpattern : ∀ Q : Finset Nat.Primes, (∀ p ∈ Q, p ∉ S) → modulus Q ≤ L →
      |((events G Q U).card:ℝ) - prob G Q * U.card| * L ≤ prob G Q * M * modulus Q)
    (hok : ∀ p ∈ P ∪ Q, p ∉ S)
    (hdis : Disjoint P Q) (hq : modulus Q ≤ L)
    (hstop : ∀ p ∈ P, L < p.val*modulus Q) :
    |gap G P Q U| * L ≤ charge G a Q *
      (M * (L:ℝ)^a * (1 + 2*(tailCost G.card (Fintype.card ξ) K:ℝ) + mass G a)) := by
  let R := (tailCost G.card (Fintype.card ξ) K:ℝ)
  have hp := prob_nonneg G Q
  have hv : 0 ≤ M := (Nat.cast_nonneg _).trans (h.border.size.trans hVM)
  have hr : 0 ≤ R := by unfold R; positivity
  have hc := crossing h.span hG (fun p hp => hd p (hok p hp)) hdis hq hstop (h.height _ hq)
  have hsub : ((cross G P Q U).card:ℝ) * L ≤ ((cross G P Q T).card:ℝ) * L :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (cross_mono hu))) (by positivity)
  have h₁ := hpattern Q (fun p hp' => hok p (mem_union_right _ hp')) hq
  have h₂ := split_power (modulus_pos Q) hq ha
  have h₃ := tail_loss hG ha ha' hL hstop
  refine (gap_triangle G P Q U L).trans ?_
  have hx := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hp hv)
  have hy : (cross G P Q U).card * (L:ℝ) ≤
      prob G Q * M * (modulus Q:ℝ) * (2*R) := by
    refine (hsub.trans hc).trans ?_
    calc
      _ ≤ prob G Q * M * R * (2 * modulus Q) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (h.border.outer.trans hVM) hp) hr) (by positivity)
      _ = _ := by ring
  have hU : (U.card:ℝ) ≤ M := (Nat.cast_le.mpr (card_le_card hu)).trans (h.border.size.trans hVM)
  have hz := mul_le_mul (mul_le_mul_of_nonneg_left hU hp) h₃
    (mul_nonneg (sub_nonneg.mpr (good_le G P)) (by positivity)) (mul_nonneg hp hv)
  refine (add_le_add (add_le_add (h₁.trans hx)
    (hy.trans (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ 2*R)))) hz).trans_eq ?_
  unfold charge R
  ring


/-- Sieve all primes outside S while retaining an independent row
filter. The full lattice bound is used only for the crossing set. -/
theorem all_primes_filtered (hG : ∀ e ∈ G, e.1 ≠ e.2)
    (ha : 0 < a) (ha' : a ≤ 1) (hL : 0 < L)
    (h : LatticeBounds G T A d L K V)
    (hu : U ⊆ T) (hVM : V ≤ M)
    (hd : ∀ p : Nat.Primes, p ∉ S → ∀ i, ¬ p.val ∣ d i)
    (hpattern : ∀ Q : Finset Nat.Primes, (∀ p ∈ Q, p ∉ S) → modulus Q ≤ L →
      |((events G Q U).card:ℝ) - prob G Q * U.card| * L ≤ prob G Q * M * modulus Q)
    (hl : ∀ z ∈ U, ∀ p ∈ S, ¬ marked G p z) :
    |((survivors G U).card:ℝ) - graphFactor G S * U.card| * L ≤
      M * (L:ℝ)^a * (1 + 2*(tailCost G.card (Fintype.card ξ) K:ℝ) + mass G a) *
        Real.exp (mass G a) := by
  have ht := ((tendsto_const_nhds (x := ((survivors G U).card:ℝ))).sub
    ((good_tendsto hG S).mul_const (U.card:ℝ))).abs.mul_const (L:ℝ)
  apply le_of_tendsto ht
  filter_upwards [eventually_survivors hl] with P hP
  rw [← hP]
  have hv : 0 ≤ M := (Nat.cast_nonneg _).trans (h.border.size.trans hVM)
  have hm : 0 ≤ mass G a := tsum_nonneg (weight_nonneg G a)
  refine sieve_root (fun p => p ∉ S) hG ha hL (by positivity)
    (fun _ _ => filtered_leaf hG ha ha' hL h hu hVM hd hpattern) ?_
  intro p hp
  obtain ⟨r,_,rfl⟩ := mem_image.mp hp
  exact r.2

end OddZeta.GraphSieve
end

#lint+ docBlameThm
