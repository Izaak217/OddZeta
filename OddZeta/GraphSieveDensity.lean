module

import Batteries.Tactic.Lint
public import OddZeta.GraphSieveLarge
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.GraphSieveDensity · v0.3.1

Complete parameter boxes modulo a prime have the exact local density.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Finset


/-- On a finite additive group a surjective homomorphism produces a
uniform sample after any prescribed translation. -/
theorem uniform_sum {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Fintype A] [Fintype B] (F : A →+ B) (hF : Function.Surjective F)
    (b : B) (f : B → ℝ) :
    (∑ t, f (b + F t)) = ((∑ y, f y) / (Fintype.card B:ℝ)) * Fintype.card A := by
  have he (c : B) : (∑ t, f (c + F t)) = ∑ t, f (b + F t) := by
    obtain ⟨a,ha⟩ := hF (c-b)
    rw [← Equiv.sum_comp (Equiv.addLeft a) (fun t => f (b + F t))]
    refine sum_congr rfl fun t _ => ?_
    change f (c + F t) = f (b + F (a + t))
    rw [map_add,ha]
    congr 1
    abel
  have h : (Fintype.card B:ℝ) * (∑ t, f (b + F t)) =
      (Fintype.card A:ℝ) * ∑ y, f y := by
    calc
      _ = ∑ c : B, ∑ t, f (c + F t) := by simp only [he,sum_const,card_univ,nsmul_eq_mul]
      _ = ∑ t : A, ∑ c, f (c + F t) := sum_comm
      _ = _ := by
        have h' (t : A) : (∑ c, f (c + F t)) = ∑ y, f y :=
          Equiv.sum_comp (Equiv.addRight (F t)) f
        simp only [h',sum_const,card_univ,nsmul_eq_mul]
  rw [div_mul_eq_mul_div,eq_div_iff (by positivity),mul_comm, h, mul_comm]

variable {ι ξ : Type}

/-- An integer row has a failed edge at p. -/
def marked (G : Finset (ι × ι)) (p : Nat.Primes) (z : ι → ℤ) : Prop :=
  ∃ e ∈ G, fails z e p.val

variable [Fintype ξ]

/-- Translation in row space by a box parameter. -/
def shift (A : ξ → ι → ℤ) (t : ξ → ℕ) (i : ι) : ℤ :=
  ∑ j, A j i * (t j:ℤ)

/-- Translations add in the parameter. -/
theorem shift_add (A : ξ → ι → ℤ) (t u : ξ → ℕ) :
    shift A (t+u) = shift A t + shift A u := by
  ext i
  simp [shift,mul_add,sum_add_distrib]

/-- The contribution of a single prime acting with step multiplier q. -/
def primeShift (A : ξ → ι → ℤ) (q : ℕ) (p : Nat.Primes) :
    (ξ → ZMod p.val) →+ (ι → ZMod p.val) where
  toFun t i := ∑ j, (A j i:ZMod p.val) * ((q:ZMod p.val)*t j)
  map_zero' := by ext i; simp
  map_add' := by intro t u; ext i; simp [mul_add,sum_add_distrib]

variable [Fintype ι] [DecidableEq ι] {A : ξ → ι → ℤ} {d : ι → ℕ}
    {p : Nat.Primes} {q : ℕ}

/-- Integer generation of the scaled coordinate axes gives surjectivity
modulo every prime outside the scale and the step multiplier. -/
theorem primeShift_onto
    (hs : ∀ i, ∃ c : ξ → ℤ, ∀ l, ∑ j, c j * A j l = if l = i then (d i:ℤ) else 0)
    (hd : ∀ i, ¬ p.val ∣ d i) (hq : ¬ p.val ∣ q) :
    Function.Surjective (primeShift A q p) := by
  let : Fact p.val.Prime := ⟨p.2⟩
  choose c hc using hs
  have hc' (i l : ι) : (∑ j, (c i j:ZMod p.val) * A j l) =
      if l = i then (d i:ZMod p.val) else 0 := by
    simpa using congrArg (fun x : ℤ => (x:ZMod p.val)) (hc i l)
  have hq' : (q:ZMod p.val) ≠ 0 := by
    rwa [Ne,ZMod.natCast_eq_zero_iff]
  have hd' (i : ι) : (d i:ZMod p.val) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact hd i
  intro y
  let b := fun i => y i / (d i:ZMod p.val)
  refine ⟨fun j => (∑ i, b i * c i j) / (q:ZMod p.val),?_⟩
  ext l
  simp only [primeShift,AddMonoidHom.coe_mk,ZeroHom.coe_mk,mul_div_cancel₀ _ hq',mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ i, b i * (∑ j, (c i j:ZMod p.val) * A j l) := by
      refine sum_congr rfl ?_
      intro i _
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    _ = y l := by simp [hc',b,mul_ite,div_mul_cancel₀ _ (hd' l)]

set_option maxHeartbeats 600000 in
/-- The average over a complete parameter box modulo p is exactly the
local density, even when more columns than rows are used. -/
theorem prime_frequency
    (hs : ∀ i, ∃ c : ξ → ℤ, ∀ l, ∑ j, c j * A j l = if l = i then (d i:ℤ) else 0)
    (hd : ∀ i, ¬ p.val ∣ d i) (hq : ¬ p.val ∣ q) (G : Finset (ι × ι)) (z : ι → ℤ)
    [DecidableEq ξ] [NeZero p.val] [DecidablePred (marked G p)] :
    (∑ t : ξ → ZMod p.val,
      if marked G p (z + shift A (fun j => q*(t j).val)) then (1:ℝ) else 0) =
      delta G p * Fintype.card (ξ → ZMod p.val) := by
  classical
  let f := fun x => if x ∈ bad G p then (1:ℝ) else 0
  have h := uniform_sum _ (primeShift_onto hs hd hq) (fun i => (z i:ZMod p.val)) f
  have hf : (∑ x, f x) = ((bad G p).card:ℝ) := by
    unfold f
    rw [← sum_filter,show univ.filter (· ∈ bad G p) = bad G p by ext; simp,
      sum_const,nsmul_eq_mul,mul_one]
  rw [hf,Fintype.card_fun (α := ι),ZMod.card,Nat.cast_pow] at h
  refine Eq.trans (sum_congr rfl ?_) h
  intro t _
  have he (l : ι) : (z l:ZMod p.val) + primeShift A q p t l =
      ((z + shift A (fun j => q*(t j).val)) l:ℤ) := by
    simp [shift,primeShift]
  unfold f
  refine if_congr ?_ rfl rfl
  simp only [mem_bad,marked,fails,Pi.add_apply,he,ZMod.intCast_zmod_eq_zero_iff_dvd]

end OddZeta.GraphSieve
end

#lint+ docBlameThm
