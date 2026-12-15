module

import Batteries.Tactic.Lint
public import OddZeta.UnitBoundary
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.UnitCongruences · v0.3.1

Simultaneous coordinate divisibility on a prescribed pattern of bad
primes. The bound is independent of the coordinate divisors.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve.Units

open Finset Filter
open scoped Topology

variable {ι ξ : Type} {b d : ι → ℕ} {A : ξ → ι → ℤ} {q : ℕ}

/-- Divide out the scales and reduce each coordinate separately. -/
def residues (d b : ι → ℕ) (x : ι → ℤ) (i : ι) : ZMod (b i) :=
  ↑(x i / (d i:ℤ))

/-- The residue class of the negative step of length q. -/
def move (A : ξ → ι → ℤ) (d b : ι → ℕ) (q : ℕ) (j : ξ) (i : ι) : ZMod (b i) :=
  -(q : ZMod (b i)) * ↑(A j i / (d i:ℤ))

/-- Division by the initial scales is exact on the lattice. -/
theorem move_eval (hd : ∀ i, 0 < d i) (ha : ∀ j i, (d i : ℤ) ∣ A j i)
    {x : ι → ℤ} (hx : ∀ i, (d i:ℤ) ∣ x i) (j : ξ) :
    residues d b (x - q • A j) = residues d b x + move A d b q j := by
  ext i
  have he : (x i - (q:ℤ)*A j i)/(d i:ℤ) = x i/(d i:ℤ) - (q:ℤ)*(A j i/(d i:ℤ)) := by
    have h₀ : (d i:ℤ) ≠ 0 := (Int.natCast_pos.mpr (hd i)).ne'
    apply mul_left_cancel₀ h₀
    rw [Int.mul_ediv_cancel' (dvd_sub (hx i) (dvd_mul_of_dvd_right (ha j i) (q:ℤ))),
        mul_sub,Int.mul_ediv_cancel' (hx i),mul_left_comm _ (q:ℤ),Int.mul_ediv_cancel' (ha j i)]
  change (((x i - q • A j i)/(d i:ℤ) : ℤ) : ZMod (b i)) = _
  simp only [residues,nsmul_eq_mul,he,Pi.add_apply,move,
    Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  ring

variable [Fintype ι] [DecidableEq ι] [Fintype ξ]

/-- Integer generation of the scaled axes becomes generation of the
product of the independent residue rings, even when their moduli overlap. -/
theorem generate (hd : ∀ i, 0 < d i) (ha : ∀ j i, (d i:ℤ) ∣ A j i)
    (hs : ∀ i, ∃ c : ξ → ℤ, ∀ l, ∑ j, c j * A j l = if l = i then (d i:ℤ) else 0)
    (hb : ∀ i, q.Coprime (b i))
    (H : AddSubgroup (∀ i, ZMod (b i))) (hm : ∀ j, move A d b q j ∈ H) :
    ∀ x, x ∈ H := by
  intro x
  choose c hc using hs
  have hbase (i l : ι) :
      (∑ j, c i j * (A j l/(d l:ℤ))) = if l = i then (1:ℤ) else 0 := by
    apply mul_left_cancel₀ (Int.natCast_pos.mpr (hd l)).ne'
    rw [mul_sum]
    simp_rw [mul_left_comm (d l:ℤ) (c i _),Int.mul_ediv_cancel' (ha _ l)]
    rw [hc]
    by_cases e : l = i <;> simp [e]
  have hbase' (i l : ι) :
      (∑ j, (c i j:ZMod (b l)) * ↑(A j l/(d l:ℤ))) = if l = i then 1 else 0 := by
    simpa using congrArg (fun z : ℤ => (z:ZMod (b l))) (hbase i l)
  let u := fun i => ZMod.unitOfCoprime q (hb i)
  choose r hr using fun i => ZMod.intCast_surjective (-((↑((u i)⁻¹) : ZMod (b i)) * x i))
  let y := fun i => ∑ j, (r i * c i j) • move A d b q j
  have hy (i) : y i ∈ H := H.sum_mem fun j _ => H.zsmul_mem (hm j) _
  have hy' (i l : ι) : y i l = if l = i then x l else 0 := by
    calc
      _ = (r i:ZMod (b l)) * (-(q:ZMod (b l))) *
            ∑ j, (c i j:ZMod (b l)) * ↑(A j l/(d l:ℤ)) := by
        unfold y
        rw [mul_sum]
        simp only [Fintype.sum_apply]
        refine sum_congr rfl fun j _ => ?_
        simp only [Pi.smul_apply, zsmul_eq_mul,Int.cast_mul,move]
        ring
      _ = _ := by
        rw [hbase']
        by_cases he : l = i
        · subst l
          simp only [ite_true, mul_one, hr, neg_mul_neg]
          rw [mul_comm _ (q:ZMod (b i)), ← mul_assoc, ← ZMod.coe_unitOfCoprime q (hb i)]
          rw [show ((ZMod.unitOfCoprime q (hb i)) : ZMod (b i)) * ↑((u i)⁻¹) = 1 from
            Units.mul_inv (u i), one_mul]
        · simp [he]
  have he : ∑ i, y i = x := by
    ext l
    simp [hy']
  rw [← he]
  exact H.sum_mem fun i _ => hy i

/-- Test simultaneous divisibility of the entries after removing d. -/
def multiple (d b : ι → ℕ) (z : ι → ℤ) : Prop :=
  ∀ i, b i ∣ (z i / (d i : ℤ)).natAbs

/-- Count a fixed system of auxiliary divisibilities inside a bad-prime pattern. -/
theorem divisor_pattern [DecidableEq ξ] {G : Finset (ι × ι)} {T : Finset (ι → ℤ)}
    {Q : Finset Nat.Primes} {L K : ℕ} {V : ℝ} (h : LatticeBounds G T A d L K V)
    (hd : ∀ i, 0 < d i) (ha : ∀ j i, (d i:ℤ) ∣ A j i)
    (ht : ∀ z ∈ T, ∀ i, (d i:ℤ) ∣ z i)
    (hd' : ∀ p ∈ Q, ∀ i, ¬ p.val ∣ d i) (hq : modulus Q ≤ L)
    (hb : ∀ i, (modulus Q).Coprime (b i)) (hb' : ∀ i, 0 < b i)
    [DecidablePred (multiple d b)] :
    |(∑ x ∈ events G Q T, if multiple d b x then (1:ℝ) else 0) -
      ((events G Q T).card:ℝ) / ∏ i, (b i:ℝ)| ≤
      (Fintype.card ξ:ℝ) * (3 * prob G Q * V * modulus Q / L) := by
  classical
  let : ∀ i, NeZero (b i) := fun i => ⟨(hb' i).ne'⟩
  have he := at_zero (move A d b (modulus Q))
    (fun j => stable_step (ψ := residues d b) h hd' hq j fun x hx =>
      move_eval hd ha (ht x hx) j) (generate hd ha h.span hb)
  have hm (x) : mark ⊥ (residues d b x) = if multiple d b x then 1 else 0 := by
    have he' : residues d b x ∈ (⊥ : AddSubgroup (∀ i, ZMod (b i))) ↔ multiple d b x := by
      simp [funext_iff,residues,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd,multiple]
    unfold mark
    by_cases e : multiple d b x
    · rw [ite_eq_left (he'.mpr e), ite_eq_left e]
    · rw [ite_eq_right (mt he'.mp e), ite_eq_right e]
  simp_rw [hm] at he
  simpa only [Fintype.card_pi,ZMod.card,Nat.cast_prod] using he

end OddZeta.GraphSieve.Units
end

#lint+ docBlameThm
