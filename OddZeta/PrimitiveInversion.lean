module

import Batteries.Tactic.Lint
public import OddZeta.PrimitiveDensity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PrimitiveInversion · v0.3.1

Nearest-integer dilation is a bijection for strict boxes, with exact prime parts.
This gives a finite Möbius inversion with one common divisor cutoff (§8.2).
-/

@[expose] public section

noncomputable section
namespace OddZeta.Asym.Primitive

open Filter Finset Curve Approx
open scoped Topology

open Curve.Plane

variable {ι : Type} [Fintype ι] {α : ι → ℝ} {S : Finset Nat.Primes}
  {X : ℝ} {D g G : ℕ} {P : ι → ℕ} {h : ι → ℝ}

/-- The common divisor of the denominator and all signed nearest numerators. -/
def content (α : ι → ℝ) (n : ℕ) : ℕ :=
  univ.gcd (fun j : Option ι => j.elim n (fun i => (round (linRows α n i)).natAbs))

/-- A check of the gcd is equivalent to simultaneous divisibility. -/
theorem dvd_content {n : ℕ} :
    g ∣ content α n ↔ g ∣ n ∧ ∀ i, g ∣ (round (linRows α n i)).natAbs := by
  rw [content, Finset.dvd_gcd_iff]
  exact ⟨fun h => ⟨h none (mem_univ _), fun i => h (some i) (mem_univ _)⟩,
    fun h j _ => by cases j with
      | none => exact h.1
      | some i => exact h.2 i⟩

/-- Content is positive on every positive row. -/
theorem content_pos {n : ℕ} (hn : n ≠ 0) : 0 < content α n :=
  Nat.pos_of_dvd_of_pos (dvd_content.mp dvd_rfl).1 (Nat.pos_of_ne_zero hn)

/-- Round a dilated entry in a strict box of half-width at most one half. -/
theorem lift_round {a t : ℝ} {q : ℕ} (hg : 0 < g) (ht : t ≤ 1/2)
    (he : distZ (a * q) < t/g) :
    distZ (a * (↑(g*q):ℝ)) < t ∧ round (a * (↑(g*q):ℝ)) = g * round (a * q) := by
  have hp : (0:ℝ) < g := by exact_mod_cast hg
  have hl : |a * (↑(g*q):ℝ) - ((g * round (a*q) : ℤ) : ℝ)| < t := by
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
        show a * (g*q:ℝ) - g*↑(round (a*q)) = (a*q-↑(round (a*q)))*g by ring,
        abs_mul, abs_of_pos hp]
    exact (lt_div_iff₀ hp).mp he
  have hr : round (a * (↑(g*q):ℝ)) = g * round (a*q) := by
    rw [round_eq_iff, Set.mem_Ico]
    obtain ⟨h₁,h₂⟩ := abs_lt.mp (hl.trans_le ht)
    constructor <;> linarith
  exact ⟨by rw [distZ, hr]; exact hl, hr⟩

/-- Dilating a reduced-scale box recovers precisely the rows of content divisible by g. -/
theorem scaled_card (hx : 0 < X) (hg : 0 < g) (hb : g.Coprime (primeBase S))
    (ht : ∀ i, h i ≤ 1/2) (hc : JointlyPrimitive D P)
    (hne : ∀ n : ℕ, X ≤ n → ∀ i, round (linRows α n i) ≠ 0) :
    (exactRows S (linRows α) (X/g) D P (fun i => h i/g)).card =
    ((exactRows S (linRows α) X D P h).filter (fun n => g ∣ content α n)).card := by
  have hp : (0:ℝ) < g := by exact_mod_cast hg
  have hu := (sPart_eq_one_iff S hg.ne').mpr hb
  refine card_bij (fun q _ => g*q) ?_ (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hg h) ?_
  · intro q hq
    obtain ⟨hl, hr, hd, hi⟩ := mem_exactRows.mp hq
    have he : X ≤ (↑(g*q):ℝ) := by
      rw [Nat.cast_mul, mul_comm]
      exact (div_le_iff₀ hp).mp hl
    have hq0 := (Nat.cast_pos.mp ((div_pos hx hp).trans_le hl)).ne'
    have hj := fun i => lift_round (a := α i) (q := q) hg (ht i) (hi i).1
    rw [mem_filter, mem_exactRows, dvd_content]
    refine ⟨⟨he, ?_, ?_, ?_⟩, Nat.dvd_mul_right _ _, ?_⟩
    · rw [Nat.cast_mul, mul_comm]
      rw [← mul_div_assoc] at hr
      exact (lt_div_iff₀ hp).mp hr
    · rw [sPart_mul S hg.ne' hq0, hu, one_mul, hd]
    · intro i
      refine ⟨(hj i).1, ?_⟩
      have hz := hne _ he i
      unfold linRows at hz ⊢
      rw [(hj i).2] at hz
      rw [(hj i).2, Int.natAbs_mul, Int.natAbs_natCast,
        sPart_mul S hg.ne' (Int.natAbs_ne_zero.mpr (right_ne_zero_of_mul hz)), hu, one_mul]
      exact (hi i).2
    · intro i
      rw [linRows, (hj i).2, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.dvd_mul_right _ _
  · intro n hn
    obtain ⟨hm, hv⟩ := mem_filter.mp hn
    obtain ⟨⟨q, rfl⟩, hi⟩ := dvd_content.mp hv
    exact ⟨q, (primitive_division hx hg ht hc hm (hne _ (mem_exactRows.mp hm).1) hi).2, rfl⟩

/-- Vectors whose entries have no common prime divisor. -/
def primitiveRows (S : Finset Nat.Primes) (α : ι → ℝ) (X : ℝ) (D : ℕ)
    (P : ι → ℕ) (h : ι → ℝ) : Finset ℕ :=
  (exactRows S (linRows α) X D P h).filter (fun n => content α n = 1)

/-- Möbius inversion with a cutoff valid for every row, including the case of no rows. -/
theorem inversion (hx : 0 < X) (ht : ∀ i, h i ≤ 1/2) (hc : JointlyPrimitive D P)
    (hne : ∀ n : ℕ, X ≤ n → ∀ i, round (linRows α n i) ≠ 0)
    (hG : ∀ n ∈ exactRows S (linRows α) X D P h, content α n ≤ G) :
    ((primitiveRows S α X D P h).card : ℝ) =
      ∑ g ∈ Icc 1 G, Curve.Plane.weight (primeBase S) g *
        ((exactRows S (linRows α) (X/g) D P (fun i => h i/g)).card : ℝ) := by
  let A := exactRows S (linRows α) X D P h
  have hv (n) (hn : n ∈ A) : (content α n).Coprime (primeBase S) := by
    have he := (mem_exactRows.mp hn).1
    have hg : 0 < content α n := content_pos (Nat.cast_pos.mp (hx.trans_le he)).ne'
    have hh := hne n he
    obtain ⟨⟨q,hq⟩, hi⟩ := dvd_content.mp (dvd_rfl : content α n ∣ content α n)
    have hm := (show n ∈ exactRows S (linRows α) X D P h from hn)
    rw [hq] at hm hh
    exact (primitive_division hx hg ht hc hm hh (by rwa [← hq])).1
  rw [primitiveRows, ← sum_boole]
  calc
    _ = ∑ n ∈ A, ∑ g ∈ Icc 1 G, if g ∣ content α n then Curve.Plane.weight (primeBase S) g else 0 := by
      refine sum_congr rfl fun n hn => ?_
      have hp : 0 < content α n := content_pos (Nat.cast_pos.mp
        (hx.trans_le (mem_exactRows.mp hn).1)).ne'
      have he : (Icc 1 G).filter (· ∣ content α n) = (content α n).divisors := by
        ext g
        rw [mem_filter,mem_Icc]
        exact ⟨fun h => Nat.mem_divisors.mpr ⟨h.2,hp.ne'⟩, fun h =>
          ⟨⟨Nat.pos_of_mem_divisors h,(Nat.divisor_le h).trans (hG n hn)⟩, Nat.dvd_of_mem_divisors h⟩⟩
      rw [← sum_filter, he, ← sum_mobius]
      exact sum_congr rfl fun g h' => (ite_eq_left
        (Nat.Coprime.of_dvd_left (Nat.dvd_of_mem_divisors h') (hv n hn))).symm
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun g hg => ?_
      by_cases hb : g.Coprime (primeBase S)
      · rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm,
          scaled_card hx (mem_Icc.mp hg).1 hb ht hc hne]
      · simp [Curve.Plane.weight, hb]

end OddZeta.Asym.Primitive
end

#lint+ docBlameThm
