module

import Batteries.Tactic.Lint
public import OddZeta.GraphSieveFaces
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.GraphSieveRows · v0.3.1

Identify the signed integral rows with the original count and
preserve the exact prime parts under the allowed shifts.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Finset


open Asym Curve Witness Filter

variable {ι : Type} {X D n : ℕ} {P : ι → ℕ} {S : Finset Nat.Primes}
    {u : ℕ → ι → ℝ} {h : ι → ℝ} {z : Option ι → ℤ}
    {G : Finset (Option ι × Option ι)}

/-- Signed integer vector for one actual row. -/
def signed (u : ℕ → ι → ℝ) (n : ℕ) (l : Option ι) : ℤ :=
  l.elim (n:ℤ) (fun i => round (u n i))

/-- The index uniquely identifies each signed vector. -/
theorem signed_injective (u : ℕ → ι → ℝ) : Function.Injective (signed u) := by
  intro n k h
  exact Int.ofNat_inj.mp (congrFun h none)

/-- All rows with exact local parts, before imposing the graph. -/
def rows (S : Finset Nat.Primes) (u : ℕ → ι → ℝ) (X D : ℕ) (P : ι → ℕ)
    (h : ι → ℝ) : Finset (Option ι → ℤ) := by
  classical
  exact (exactRows S u X D P h).image (signed u)

/-- Equality of the two unsifted counts. -/
theorem rows_card (S : Finset Nat.Primes) (u : ℕ → ι → ℝ) (X D : ℕ) (P : ι → ℕ)
    (h : ι → ℝ) : (rows S u X D P h).card = (exactRows S u X D P h).card := by
  classical
  exact card_image_of_injective _ (signed_injective u)

/-- The graph predicate on the original indices agrees with the one
on the associated signed integer vectors. -/
theorem signed_accepted : accepted G (signed u n) ↔
    coprimeOn G n (fun i => (round (u n i)).natAbs) := by
  have he (l : Option ι) :
      (signed u n l).natAbs = l.elim n (fun i => (round (u n i)).natAbs) := by
    cases l <;> simp [signed]
  simp only [accepted,coprimeOn,he]

/-- Equality of the two sifted counts. -/
theorem survivors_card (G : Finset (Option ι × Option ι))
    (S : Finset Nat.Primes) (u : ℕ → ι → ℝ) (X D : ℕ) (P : ι → ℕ) (h : ι → ℝ) :
    (survivors G (rows S u X D P h)).card = (graphRows G S u X D P h).card := by
  classical
  have he : survivors G (rows S u X D P h) = (graphRows G S u X D P h).image (signed u) := by
    ext y
    rw [mem_survivors,rows,mem_image,mem_image]
    constructor
    · rintro ⟨⟨k,hk,rfl⟩,ha⟩
      exact ⟨k,mem_filter.mpr ⟨hk,signed_accepted.mp ha⟩,rfl⟩
    · rintro ⟨k,hk,rfl⟩
      rw [graphRows,mem_filter] at hk
      exact ⟨⟨k,hk.1,rfl⟩,signed_accepted.mpr hk.2⟩
  rw [he,card_image_of_injective _ (signed_injective u)]

/-- An exact description of the signed rows by strict inequalities.
The strict half-width excludes all ties. -/
theorem mem_rows (hh : ∀ i, h i ≤ 1/2) :
    z ∈ rows S u X D P h ↔ (X:ℝ) ≤ z none ∧ (z none:ℝ) < 2*X ∧
      (∀ l : Option ι, sPart S (z l).natAbs = l.elim D P) ∧
      (∀ i, |u (z none).natAbs i - z (some i)| < h i) := by
  classical
  rw [rows,mem_image]
  constructor
  · rintro ⟨k,hk,rfl⟩
    obtain ⟨hl,hr,hd,hp⟩ := mem_exactRows.mp hk
    refine ⟨by simpa [signed] using hl,by simpa [signed] using hr,?_,fun i => ?_⟩
    · rintro (_|i)
      · simpa [signed] using hd
      · exact (hp i).2
    · simpa [distZ,signed] using (hp i).1
  · rintro ⟨hl,hr,hd,hp⟩
    let k := (z none).natAbs
    have h₀ : 0 ≤ z none := by
      have ht : (0:ℝ) ≤ z none := (Nat.cast_nonneg X).trans hl
      exact_mod_cast ht
    have he : (k:ℤ) = z none := (Int.natCast_natAbs _).trans (abs_of_nonneg h₀)
    have he' : (k:ℝ) = z none := by exact_mod_cast he
    have hr' (i : ι) : round (u k i) = z (some i) := by
      rw [round_eq_iff,Set.mem_Ico]
      have hs : |u k i - z (some i)| < 1/2 := (hp i).trans_le (hh i)
      obtain ⟨h₁,h₂⟩ := abs_lt.mp hs
      constructor <;> linarith
    refine ⟨k,mem_exactRows.mpr ⟨he'.symm ▸ hl,he'.symm ▸ hr,hd none,fun i => ?_⟩,?_⟩
    · rw [distZ,hr']
      exact ⟨hp i,hd (some i)⟩
    · ext l
      cases l with
      | none => exact he
      | some i => exact hr' i

/-- The local part of any signed vector coordinate is invariant under
a shift by that part times the product of the prescribed primes. -/
theorem part_congruent (hD : sPart S D = D) {x y : ℤ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hd : sPart S x.natAbs = D)
    (hm : (↑(D * primeBase S):ℤ) ∣ y - x) : sPart S y.natAbs = D := by
  obtain ⟨hr,hc⟩ := (partCode_iff S hD hx (partCode S D x)).mp ⟨hd,rfl⟩
  exact ((partCode_iff S hD hy _).mpr
    ⟨hr,(Int.modEq_iff_dvd.mpr hm).symm.trans hc⟩).1

/-- Each prime in S that divides the coordinate also divides the
prescribed part, as long as the coordinate is nonzero. -/
theorem part_divisor {x : ℤ} (hx : x ≠ 0) (hd : sPart S x.natAbs = D)
    {p : Nat.Primes} (hp : p ∈ S) (h : (p.val:ℤ) ∣ x) : p.val ∣ D := by
  have h₁ : sPart S p.val = p.val := by
    refine (supported_iff S _).mpr ⟨p.2.pos,fun q hq => ?_⟩
    exact (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.2 p.2).mp hq) : q = p).symm ▸ hp
  rw [← hd,← h₁]
  exact sPart_dvd_sPart S (Int.natCast_dvd.mp h) (Int.natAbs_ne_zero.mpr hx)

/-- Nonzero nearest coordinates and a positive block imply nonzero
signed entries. -/
theorem rows_nonzero (hx : 0 < X) (hn : ∀ n : ℕ, X ≤ n → ∀ i, round (u n i) ≠ 0)
    (hz : z ∈ rows S u X D P h) (l : Option ι) : z l ≠ 0 := by
  classical
  obtain ⟨n,h,rfl⟩ := mem_image.mp hz
  have hl := Nat.cast_le (α := ℝ) |>.mp (mem_exactRows.mp h).1
  cases l with
  | none => exact Int.ofNat_ne_zero.mpr (hx.trans_le hl).ne'
  | some i => exact hn n hl i

/-- No prime in S can be a new obstruction when the prescribed parts
are pairwise coprime on the edges. -/
theorem rows_local (hx : 0 < X) (hn : ∀ n : ℕ, X ≤ n → ∀ i, round (u n i) ≠ 0)
    (hh : ∀ i, h i ≤ 1/2) (hc : coprimeOn G D P) :
    ∀ z ∈ rows S u X D P h, ∀ p ∈ S, ¬ marked G p z := by
  rintro x hz p hp ⟨e,he,h₁,h₂⟩
  have hd := (mem_rows hh |>.mp hz).2.2.1
  have hy := rows_nonzero hx hn hz
  exact (Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨p.val,p.2,part_divisor (hy _) (hd _) hp h₁,part_divisor (hy _) (hd _) hp h₂⟩)
    (hc e he)

end OddZeta.GraphSieve
end

#lint+ docBlameThm
