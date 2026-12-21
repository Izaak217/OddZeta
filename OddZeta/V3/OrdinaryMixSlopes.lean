module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixBasic
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixSlopes · v3.0.0

The initial rational independence test and its scalar consequences.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

open Asym.Ray

/-- Unfold the grid slope exactly as in the initial independence test,
with s = k + 3 and B = p. -/
theorem alpha_grid (p : Nat.Primes) (k : {k : ℕ // 0 < k}) :
    alpha (.inl (p,k)) = ((p.val:ℝ)-1/2)/(k.val+2).factorial *
      ((4*Real.log ((p.val:ℝ)/(p.val-1:ℝ)))^k.val / (1-((p.val-1:ℝ)/p.val)^4)) := by
  rw [alpha,slope_eq_jet (prev_pos p)]
  simp only [shiftedJet,iteratedDeriv_zero,test,sub_self,mul_zero,Real.exp_zero,one_mul,g]
  rw [exp_point (prev_pos p),point,Nat.cast_sub p.property.pos,Nat.cast_one,
    sub_add_cancel,div_pow]
  ring

/-- The ordinary entry is the actual real coefficient, with no extra factor. -/
theorem alpha_ordinary (x : ℝ) : alpha (.inr x) = x := rfl

variable {ι : Type} {l : ι → Coordinate}

/-- Initial independence in the scalar equation form. -/
theorem initialLI_iff [Fintype ι] :
    InitialLI l ↔ ∀ (a : ℚ) (c : ι → ℚ),
      (a:ℝ) + (∑ i, (c i:ℝ)*alpha (l i)) = 0 → a = 0 ∧ ∀ i, c i = 0 := by
  rw [InitialLI,Fintype.linearIndependent_iff]
  constructor
  · intro h a c he
    have hz := h (fun j => j.elim a c) (by
      rw [Fintype.sum_option]
      simpa only [Option.elim_none,Option.elim_some,Rat.smul_def,mul_one] using he)
    exact ⟨hz none,fun i => hz (some i)⟩
  · intro h c he j
    rw [Fintype.sum_option] at he
    simp only [Option.elim_none,Option.elim_some,Rat.smul_def,mul_one] at he
    obtain ⟨ha,hc⟩ := h (c none) (fun i => c (some i)) he
    cases j with
    | none => exact ha
    | some i => exact hc i

/-- Independence implies distinct labels, even across the different
admissible descriptions of coordinates. -/
theorem InitialLI.injective (h : InitialLI l) : Function.Injective l := by
  unfold InitialLI at h
  intro i j hij
  have he : some i = some j := h.injective (congrArg alpha hij)
  exact Option.some.inj he

/-- Irrationality is exactly the independence test on one ordinary slope. -/
theorem singleton_iff {x : ℝ} : InitialLI (fun _ : Unit => .inr x) ↔ Irrational x := by
  rw [initialLI_iff]
  constructor
  · intro h
    rintro ⟨q,hq⟩
    have hz := h (-q) (fun _ => 1) (by simp [alpha,hq])
    exact one_ne_zero (hz.2 ())
  · intro h a c he
    simp only [Fintype.sum_unique,alpha] at he
    have hc : c () = 0 := by
      by_contra hn
      have hn' : (c ():ℝ) ≠ 0 := by exact_mod_cast hn
      apply h.ne_rat (-a/c ())
      push_cast
      rw [eq_div_iff hn']
      linarith
    have ha : (a:ℝ) = 0 := by simpa only [hc,Rat.cast_zero,zero_mul,add_zero] using he
    exact ⟨by exact_mod_cast ha,by rintro ⟨⟩; exact hc⟩

/-- Every individual slope is irrational, by restriction of the initial list. -/
theorem InitialLI.irrational (h : InitialLI l) (i : ι) : Irrational (alpha (l i)) := by
  apply singleton_iff.mp
  let f : Option Unit → Option ι := Option.map fun _ => i
  have hf : Function.Injective f := by
    rintro (_ | ⟨⟩) (_ | ⟨⟩) he <;> simp [f] at he ⊢
  unfold InitialLI at h ⊢
  have he : (fun j : Option Unit => j.elim (1:ℝ)
      (fun _ => alpha (.inr (alpha (l i))))) =
      (fun j : Option ι => j.elim (1:ℝ) (fun k => alpha (l k))) ∘ f := by
    funext j
    cases j <;> rfl
  rw [he]
  exact h.comp f hf

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
