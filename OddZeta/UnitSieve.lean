module

import Batteries.Tactic.Lint
public import OddZeta.UnitRestricted
public import OddZeta.PrimitiveUniform
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.UnitSieve · v0.3.1

The graph sieve with a varying set of local conditions. The only extra
loss is the number of divisor choices, never the product of the primes.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve.Units

open Finset Filter
open scoped Topology

open Curve Asym

variable {ι ξ : Type} [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
    {G : Finset (ι × ι)} {T : Finset (ι → ℤ)} {Q S : Finset Nat.Primes}
    {A : ξ → ι → ℤ} {d : ι → ℕ} {L K : ℕ} {V : ℝ}

/-- With no restrictions on bad primes, this gives the ordinary unit density. -/
theorem restrict_count (S : Finset Nat.Primes) (hL : 0 < L)
    (h : LatticeBounds G T A d L K V)
    (hd : ∀ i, 0 < d i) (ha : ∀ j i, (d i:ℤ) ∣ A j i)
    (ht : ∀ z ∈ T, ∀ i, (d i:ℤ) ∣ z i) :
    |((restrict S d T).card:ℝ) - partDensity S ^ Fintype.card ι * T.card| * L ≤
       cost (Fintype.card ι) (Fintype.card ξ) S * V := by
  have hu : modulus ∅ ≤ L := by rw [modulus_empty]; exact hL
  have he := restricted (S := S) (Q := ∅) h hd ha ht (by simp) hu (by simp)
  have em (T : Finset (ι → ℤ)) : events G ∅ T = T := by ext; simp
  simpa only [em,prob,prod_empty,one_mul,modulus_empty,Nat.cast_one,mul_one] using he

/-- The unit-restricted set satisfies the short-pattern hypothesis. -/
theorem controlled (h : LatticeBounds G T A d L K V)
    (hd : ∀ i, 0 < d i) (ha : ∀ j i, (d i:ℤ) ∣ A j i)
    (ht : ∀ z ∈ T, ∀ i, (d i:ℤ) ∣ z i)
    (hd' : ∀ p ∈ Q, ∀ i, ¬ p.val ∣ d i) (hq : modulus Q ≤ L)
    (hs : ∀ p ∈ Q, p ∉ S) :
    |((events G Q (restrict S d T)).card:ℝ) -
       prob G Q * (restrict S d T).card| * L ≤ prob G Q *
       ((1+2*cost (Fintype.card ι) (Fintype.card ξ) S)*V) * modulus Q := by
  let r := Fintype.card ι
  let k := Fintype.card ξ
  let u := partDensity S ^ r
  let p := prob G Q
  let q : ℝ := modulus Q
  have hp : 0 ≤ p := prob_nonneg _ _
  have hu : 0 < u := pow_pos (partDensity_pos _) _
  have hu' : u ≤ 1 := pow_le_one₀ (partDensity_pos _).le (Primitive.density_le S)
  have h1 := restricted h hd ha ht hd' hq hs
  have h2 := pattern_gap (G := G) h.span hd' hq h.border
  have h3 := restrict_count S ((modulus_pos Q).trans_le hq) h hd ha ht
  have h4 := abs_sub_le ((events G Q (restrict S d T)).card:ℝ)
    (u * (events G Q T).card) (p * (restrict S d T).card)
  have h5 := abs_sub_le (u * (events G Q T).card)
    (u * (p * T.card)) (p * (restrict S d T).card)
  have h6 : |u * (events G Q T).card - u * (p * T.card)| * L ≤ p*V*q := by
    rw [← mul_sub,abs_mul,abs_of_pos hu,mul_assoc]
    exact (mul_le_of_le_one_left (by positivity) hu').trans h2
  have h7 : |u * (p * T.card) - p * (restrict S d T).card| * L ≤ p * (cost r k S * V)*q := by
    rw [mul_left_comm,← mul_sub,abs_mul,abs_of_nonneg hp,abs_sub_comm,mul_assoc]
    exact (mul_le_mul_of_nonneg_left h3 hp).trans
      (le_mul_of_one_le_right (mul_nonneg hp ((mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)).trans h3))
        (by unfold q; exact_mod_cast (show 1 ≤ modulus Q from modulus_pos Q)))
  change |((events G Q (restrict S d T)).card:ℝ)-p*(restrict S d T).card| * L ≤ p*((1+2*cost r k S)*V)*q
  change _ ≤ p*(cost r k S * V)*q at h1
  linarith only [h1,h6,h7,mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg L),
    mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg L)]

omit [Fintype ι] [DecidableEq ι] in
/-- No prescribed prime spoils an edge whose two specified parts are coprime. -/
theorem local_safe (hc : ∀ e ∈ G, (d e.1).Coprime (d e.2))
    {x : ι → ℤ} (hx : ∀ i, (d i:ℤ) ∣ x i) (hu : mask (primeBase S) d x)
    (p : Nat.Primes) (hp : p ∈ S) : ¬ marked G p x := by
  have hl (i : ι) (h : (p.val:ℤ) ∣ x i) : p.val ∣ d i := by
    have he := Int.mul_ediv_cancel' (hx i)
    rw [← he,Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] at h
    refine (p.2.dvd_mul.mp h).resolve_right ?_
    exact p.2.coprime_iff_not_dvd.mp
      (Nat.Coprime.of_dvd_left (dvd_prod_of_mem _ hp) (hu i))
  rintro ⟨e,he,h₁,h₂⟩
  exact p.2.not_dvd_one ((hc e he).gcd_eq_one ▸ Nat.dvd_gcd (hl _ h₁) (hl _ h₂))

/-- The geometric finite-type estimate before substituting analytic scales. -/
theorem sieved {a : ℝ} (hG : ∀ e ∈ G, e.1 ≠ e.2)
    (he : 0 < a) (he' : a ≤ 1) (hL : 0 < L)
    (h : LatticeBounds G T A d L K V)
    (hd : ∀ i, sPart S (d i) = d i) (ha : ∀ j i, (d i:ℤ) ∣ A j i)
    (ht : ∀ z ∈ T, ∀ i, (d i:ℤ) ∣ z i)
    (hc : ∀ e ∈ G, (d e.1).Coprime (d e.2)) :
    |((survivors G (restrict S d T)).card:ℝ) -
       graphFactor G S * partDensity S ^ Fintype.card ι * T.card| * L ≤
     ((1+2*cost (Fintype.card ι) (Fintype.card ξ) S)*V) * (L:ℝ)^a *
       (1 + 2*(tailCost G.card (Fintype.card ξ) K:ℝ) + mass G a) * Real.exp (mass G a) +
       cost (Fintype.card ι) (Fintype.card ξ) S * V := by
  have hv := (Nat.cast_nonneg _).trans h.border.size
  have hp (i) : 0 < d i := (supported_iff S (d i)).mp (hd i) |>.1
  have hs (p : Nat.Primes) (he : p ∉ S) (i) : ¬ p.val ∣ d i :=
    fun h' => he (((supported_iff S (d i)).mp (hd i)).2 p h')
  have hvm : V ≤ (1 + 2*cost (Fintype.card ι) (Fintype.card ξ) S)*V :=
    le_mul_of_one_le_left hv (le_add_of_nonneg_right (by unfold cost; positivity))
  have hu : restrict S d T ⊆ T := fun _ hz => (mem_restrict.mp hz).1
  have hm := all_primes_filtered hG he he' hL h hu hvm hs
    (fun Q hQ hq => controlled h hp ha ht (fun p hh => hs p (hQ p hh)) hq hQ)
    (fun x hx => local_safe hc (ht _ (hu hx)) (mem_restrict.mp hx).2)
  refine (mul_le_mul_of_nonneg_right
    (abs_sub_le _ (graphFactor G S * (restrict S d T).card) _) (Nat.cast_nonneg L)).trans ?_
  rw [add_mul]
  refine add_le_add hm ?_
  rw [mul_assoc (graphFactor G S),← mul_sub,abs_mul,abs_of_pos (graphFactor_bounds hG S).1,mul_assoc]
  exact (mul_le_of_le_one_left (by positivity) (graphFactor_bounds hG S).2).trans
    (restrict_count S hL h hp ha ht)

end OddZeta.GraphSieve.Units
end

#lint+ docBlameThm
