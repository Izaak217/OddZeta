module

import Batteries.Tactic.Lint
public import OddZeta.GraphSieveWindow
public import OddZeta.GraphSieveFamily
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.GraphSieveSteps · v0.3.1

Short homogeneous generators for anisotropic boxes of sufficiently
large volume, with prescribed support fixed in advance.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Finset


open Asym Curve Witness Filter
open scoped Topology

variable {ι ξ : Type} [Fintype ι] {X D L : ℕ} {P : ι → ℕ} {S : Finset Nat.Primes}
    {h α : ι → ℝ} {m : Option ι → ℕ} {A : ξ → Option ι → ℤ}

/-- The volume of a contracted homogeneous window with the extra
congruence factors for parity and preservation of the exact parts. -/
theorem homogeneous_volume (X D : ℕ) (P : ι → ℕ) (h : ι → ℝ)
    (B : ℕ) (H : ℝ) :
    (X:ℝ)/H / ↑(D*B*2) * (∏ i, 2*(h i/H)/ ↑(P i*B*2)) =
      volume X D P h / (((B:ℝ)*2*H)^Fintype.card (Option ι)) := by
  unfold volume
  simp only [Nat.cast_mul,Nat.cast_ofNat,prod_div_distrib,prod_mul_distrib,
    prod_const,card_univ,Fintype.card_option,mul_pow,pow_succ]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

omit [Fintype ι] in
/-- Reading the linear forms of a bounded real combination. -/
theorem linear_combo [Fintype ξ] {z : Option ι → ℤ} {a : ξ → ℝ}
    (he : ∀ l, (z l:ℝ) = ∑ k, a k * (A k l:ℝ)) (α : ι → ℝ) (l : Option ι) :
    linear α z l = ∑ k, a k * linear α (A k) l := by
  cases l with
  | none => exact he none
  | some i =>
    simp only [linear,Option.elim_some,he,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring

/-- A short generating family follows from the individual parity classes. -/
theorem steps_from_parity [DecidableEq ι] {x : Option ι → Option ι → ℤ}
    {r : Option ι → ℝ} (hr : ∀ l, 0 < r l) (hL : 0 < L)
    (hp : ∀ j i, x j i ≡ (m i:ℤ) * (if i = j then 1 else 0) [ZMOD (m i:ℤ)*2])
    (hx : ∀ j l, |linear α (x j) l| ≤ 2*(r l/(factor ι * L))) :
    ∃ A : Directions ι → Option ι → ℤ, Steps A α m L r ∧
      ∀ i, ∃ c : Directions ι → ℤ, ∀ l, ∑ j, c j * A j l = if l = i then (m i:ℤ) else 0 := by
  obtain ⟨A,hs,hd,he⟩ := scaled_saturation m hp
  refine ⟨A,⟨hd,?_⟩,hs⟩
  intro j l
  obtain ⟨a,ha,hx'⟩ := he j
  rw [linear_combo hx']
  refine (combination_bound (fun k => hx k l) ha).trans ?_
  have hn := hr l
  unfold factor
  field_simp
  linarith

/-- The extra modulus needed for the finite parity prescription is
supported on the old set with at most the prime two adjoined. -/
theorem parity_supported {D : ℕ} (hD : sPart S D = D) :
    let T := insert (⟨2,by decide⟩ : Nat.Primes) S
    sPart T (D * primeBase S * 2) = D * primeBase S * 2 :=
  support_double (mem_insert_self _ _) (support_extend (subset_insert _ _)
    (supported_adjoin_base S hD))

/-- Contracted volume above the discrepancy guarantees a short basis
replacement. The threshold is uniform in D, P and all window widths. -/
theorem short_steps [DecidableEq ι] (S : Finset Nat.Primes)
    (hr : ResidueDiscrepancy (insert (⟨2,by decide⟩ : Nat.Primes) S) (fun n i => α i*n))
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ X : ℕ in atTop, ∀ D : ℕ, sPart S D = D → ∀ P : ι → ℕ,
      (∀ i, sPart S (P i) = P i) → ∀ h : ι → ℝ, (∀ i, 0 < h i ∧ h i ≤ 1/2) →
      ∀ L : ℕ, 0 < L → L^2 ≤ X →
      (L:ℝ)^Fintype.card (Option ι) * (X:ℝ)^(2*a) ≤ volume X D P h →
      ∃ A : Directions ι → Option ι → ℤ, Steps A α (mask S D P) L (widths X h) ∧
        ∀ i, ∃ c : Directions ι → ℤ, ∀ l, ∑ j, c j * A j l =
          if l = i then (mask S D P i:ℤ) else 0 := by
  classical
  obtain ⟨C,hC,hE⟩ := hr a ha
  obtain ⟨N,hN⟩ := eventually_atTop.mp hE
  let d := Fintype.card (Option ι)
  let B := primeBase S
  let F := factor ι
  have hF : 1 ≤ F := factor_ge_one ι
  have hf := zero_lt_one.trans_le hF
  have hb : (0:ℝ) < B := Nat.cast_pos.mpr (primeBase_pos S)
  filter_upwards [eventually_gt_atTop (0:ℕ),
    tendsto_natCast_atTop_atTop.eventually ((tendsto_rpow_atTop ha).eventually
      (eventually_gt_atTop (C*((B:ℝ)*2*F)^d))),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((N*F)^2))]
    with X hx h₁ h₂
  intro D hD P hP h hh L hL hxl hv
  let H := F * L
  let Y := (X:ℝ) / H
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le hF (by exact_mod_cast hL)
  have hH' := zero_lt_one.trans_le hH
  have hx' : (0:ℝ) < X := by positivity
  have hy : 0 < Y := div_pos hx' hH'
  have hy' : Y ≤ X := div_le_self hx'.le hH
  have hs : N ≤ Y := by
    unfold Y
    rw [le_div_iff₀ hH']
    have hxl' : (L:ℝ)^2 ≤ X := by exact_mod_cast hxl
    unfold H
    nlinarith [sq_nonneg (N*F - L)]
  have ht : C * Y^a < volume X D P h / (((B:ℝ)*2*H)^d) := by
    rw [lt_div_iff₀ (by positivity)]
    refine lt_of_lt_of_le ?_ hv
    calc
      _ = (C*((B:ℝ)*2*F)^d) * Y^a * (L:ℝ)^d := by
        unfold H
        rw [← mul_assoc ((B:ℝ)*2),mul_pow _ (L:ℝ)]
        ring
      _ < (X:ℝ)^a * X^a * (L:ℝ)^d := mul_lt_mul_of_pos_right
        ((mul_lt_mul_of_pos_right h₁ (by positivity : 0 < Y^a)).trans_le
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy.le hy' ha.le) (by positivity))) (by positivity)
      _ = _ := by rw [← Real.rpow_add hx',← two_mul,mul_comm]
  have hw (i : ι) : 0 < h i/H ∧ h i/H ≤ 1/2 :=
    ⟨div_pos (hh i).1 hH', (div_le_self (hh i).1.le hH).trans (hh i).2⟩
  have hhit (j : Option ι) :
      ∃ x : Option ι → ℤ, (∀ i, x i ≡ (mask S D P i:ℤ) * (if i = j then 1 else 0)
        [ZMOD (mask S D P i:ℤ)*2]) ∧
      ∀ l, |linear α x l| ≤ 2*(widths X h l / (factor ι * L)) := by
    let c := fun i : Option ι => (mask S D P i:ℤ)*(if i = j then 1 else 0)
    have he := hN Y hs _ (parity_supported hD) _ (fun i => parity_supported (hP i))
      (c none) (fun i => c (some i)) (fun i => h i/H) hw
    have hv' := homogeneous_volume X D P h B H
    have hvol : C * Y^a < Y / ↑(D*B*2) * (∏ i, 2*(h i/H) / ↑(P i*B*2)) :=
      ht.trans_eq hv'.symm
    have hpos : 0 < residueCount (block Y (D*B*2) (c none)) (fun n i => α i*n)
        (fun i => P i*B*2) (fun i => c (some i)) (fun i => h i/H) := by
      apply Nat.cast_pos (α := ℝ) |>.mp
      linarith only [(abs_le.mp he).1,hvol]
    unfold residueCount at hpos
    obtain ⟨n,hn⟩ := card_pos.mp hpos
    rw [mem_filter,mem_block] at hn
    refine ⟨fun l => l.elim (n:ℤ) (fun i => round (α i*n)),?_,?_⟩
    · rintro (_|i)
      · simpa only [mask,Option.elim_none,Nat.cast_mul,Nat.cast_ofNat,c,B] using hn.1.2.2
      · simpa only [mask,Option.elim_some,Nat.cast_mul,Nat.cast_ofNat,c,B] using (hn.2 i).2
    · rintro (_|i)
      · simpa [linear,widths,Y,H,F,abs_of_nonneg] using hn.1.2.1.le
      · have hi := (hn.2 i).1.trans_le (show h i/H ≤ 2*(h i/H) by linarith [(hw i).1])
        simpa [linear,widths,distZ,H,F] using hi.le
  choose x hp hx'' using hhit
  apply steps_from_parity _ hL hp hx''
  rintro (_|i)
  · exact hx'
  · exact (hh i).1

end OddZeta.GraphSieve
end

#lint+ docBlameThm
