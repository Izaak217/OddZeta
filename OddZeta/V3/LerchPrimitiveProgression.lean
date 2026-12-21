module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveCosts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The reflected logarithm equations on residue coordinates · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


open Filter
open scoped Topology

variable {e L Q g : ℕ} [NeZero L] [NeZero e] [NeZero Q] {q : Nat.Primes}

/-- Unit multiplication preserves the gcd with the residue level. -/
theorem unit_gcd (u : (ZMod L)ˣ) (k : ℕ) :
    (u.val * (k : ZMod L)).val.gcd L = k.gcd L := by
  have he : u.val * (k : ZMod L) = ((k * u.val.val : ℕ) : ZMod L) := by
    rw [Nat.cast_mul, natCast_zmod_val, mul_comm]
  rw [he, val_natCast, ← Nat.gcd_rec, Nat.Coprime.gcd_mul_right_cancel_right k
    (ZMod.val_coe_unit_coprime u), Nat.gcd_comm]

/-- For divisors of the level we also have equality of the divisibility
tests, even when the integer index is reduced before evaluating the array. -/
theorem unit_dvd (u : (ZMod L)ˣ) (k : ℕ) {d : ℕ} (hd : d ∣ L) :
    d ∣ (u.val * (k : ZMod L)).val ↔ d ∣ k := by
  constructor
  · intro h
    have ht := Nat.dvd_gcd h hd
    rw [unit_gcd] at ht
    exact ht.trans (Nat.gcd_dvd_left _ _)
  · intro h
    have ht := Nat.dvd_gcd h hd
    rw [← unit_gcd u] at ht
    exact ht.trans (Nat.gcd_dvd_left _ _)

/-- A reflected logarithmic equation in one residue band. -/
def Progression (V : ZMod L → ℂ) (u : (ZMod L)ˣ) (t : ℂ) (e g : ℕ) : Prop :=
  Tendsto (fun n : ℕ =>
    (∑ k ∈ range n, term t (fun a => V (u.val * a)) (e * k + g)) +
      ∑ k ∈ range n, term (star t) (fun a => V ((-u).val * a))
        (e * (k + 1) - g)) atTop (𝓝 0)

namespace Chart.Solution

variable {C : Chart e L Q} (S : C.Solution q)

/-- The leading residue need not be a maximum, or even nonzero as a
coefficient. Its exact gcd determines the leading integer in the expansion. -/
theorem progression (r : ZMod L) (hg : r.val.gcd L = g) (hge : g < e) :
    ∃ (u : (ZMod L)ˣ) (t : ℂ), 0 < g ∧ r = u.val * (g : ZMod L) ∧
      t ^ (2 * e) = (q.val : ℂ)⁻¹ ∧ Progression S.V u t e g := by
  have hphase : stdAddChar ((L : ZMod Q) * C.lift r) = C.χ 1 := by
    rw [← C.char_first, C.first_lift, C.phase]
  obtain ⟨d,b,hd,hd',hb⟩ := lift_frequency C.full C.χ C.faithful hphase
  have hr : r = C.last (b.val * d) := by rw [← hb, C.last_lift]
  have hed : d = g := by rw [hr, C.divisor b hd'] at hg; exact hg
  subst d
  let u : (ZMod L)ˣ := (b.isUnit.map C.last).unit
  obtain ⟨t,ht,hl⟩ := S.kernel.equation C.full S.eigen b
  refine ⟨u,t,hd,by rw [hr,map_mul,map_natCast]; rfl,ht,?_⟩
  have hfirst : C.first (b.val * g) = C.s := by rw [← hb, C.first_lift]
  have hp (k : ℕ) : W S.w (b.val * ((e * k + g : ℕ) : ZMod Q)) =
      S.V (u.val * ((e * k + g : ℕ) : ZMod L)) := by
    rw [S.value (by
      rw [map_mul,map_natCast,Nat.cast_add,Nat.cast_mul,natCast_self,zero_mul,zero_add]
      rwa [map_mul,map_natCast] at hfirst), map_mul, map_natCast]
    rfl
  have hn (k : ℕ) : W S.w (-(b.val * ((e * (k + 1) - g : ℕ) : ZMod Q))) =
      S.V ((-u).val * ((e * (k + 1) - g : ℕ) : ZMod L)) := by
    have hle : g ≤ e * (k + 1) := hge.le.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos k))
    rw [S.value (by
      rw [map_neg,map_mul,map_natCast,Nat.cast_sub hle,Nat.cast_mul,natCast_self,
        zero_mul,zero_sub,mul_neg,neg_neg]
      rwa [map_mul,map_natCast] at hfirst), map_neg,map_mul,map_natCast, Units.val_neg,neg_mul]
    rfl
  have h := hl g hd hge
  simp only [term, hp, hn] at h
  exact h

end Chart.Solution

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
