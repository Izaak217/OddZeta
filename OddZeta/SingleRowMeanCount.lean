module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowPrimeMean
/-! # OddZeta.SingleRowMeanCount · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

/-- The quotient and the residue identify an integer uniquely. -/
theorem residue_count {Y p : ℕ} {I Z : Finset ℕ} (hi : I ⊆ range Y)
    (hz : ∀ n ∈ I, n%p ∈ Z) : I.card ≤ (Y/p+1)*Z.card := by
  let f : ℕ → ℕ × ℕ := fun n => (n/p,n%p)
  have hf : Set.InjOn f I := by
    intro a _ b _ he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    have ha := Nat.div_add_mod a p
    rw [h₁,h₂,Nat.div_add_mod] at ha
    exact ha.symm
  rw [← card_image_iff.mpr hf,← card_range (Y/p+1),← card_product]
  apply card_le_card
  intro x hx
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
  exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
    (Nat.div_le_div_right (mem_range.mp (hi hn)).le)),hz n hn⟩

/-- The number of incidences at one prime is at most 32Y/∛p. -/
theorem incidence_bound {Y p : ℕ} {I Z : Finset ℕ} (hp : 0<p) (hu : p≤Y)
    (hi : I ⊆ range Y) (hz : ∀ n ∈ I, n%p ∈ Z)
    (hcard : (Z.card:ℝ) ≤ 16*(cube p)^2) :
    (I.card:ℝ) ≤ 32*Y/cube p := by
  have hc := cube_pos (Nat.cast_pos (α:=ℝ) |>.mpr hp)
  have ht : ((Y/p:ℕ):ℝ)*p ≤ Y := by exact_mod_cast Nat.div_mul_le_self Y p
  have h' : ((Y/p:ℕ):ℝ)*p+p ≤ 2*Y := by
    linarith only [ht,Nat.cast_le (α:=ℝ) |>.mpr hu]
  have hs := Nat.cast_le (α:=ℝ) |>.mpr (residue_count hi hz)
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hs
  refine hs.trans ((mul_le_mul_of_nonneg_left hcard (by positivity)).trans ?_)
  rw [le_div_iff₀ hc]
  calc
    _ = 16*((Y/p:ℕ)+1:ℝ)*(cube p)^3 := by ring
    _ ≤ _ := by rw [cube_pow (by positivity)]; linarith only [h']

/-- Double counting the bad incidences against log p, with no
independence assumption on the prime supports. -/
theorem incidence_sum {Y : ℕ} {I : Finset ℕ} {M : ℕ → Finset ℕ}
    (hi : I ⊆ range Y) (hm : ∀ n ∈ I, M n ⊆ Y.primesLE)
    (hz : ∀ p ∈ Y.primesLE, ∃ Z : Finset ℕ, (Z.card:ℝ) ≤ 16*(cube p)^2 ∧
      ∀ n ∈ I, p ∈ M n → n%p ∈ Z) :
    ∑ n ∈ I, mass (M n) ≤ 128*log 4*Y*(cube Y)^2 := by
  have he : ∑ n ∈ I, mass (M n) = ∑ p ∈ Y.primesLE, log p *
      ((I.filter fun n => p ∈ M n).card:ℝ) := by
    calc
      _ = ∑ n ∈ I, ∑ p ∈ Y.primesLE, log p*inc (M n) p :=
        sum_congr rfl fun n hn => mass_eq (hm n hn)
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun p _ => ?_
        rw [← mul_sum]
        simp only [inc,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [he]
  calc
    _ ≤ ∑ p ∈ Y.primesLE, (32*Y:ℝ)*(log p/cube p) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨Z,hcard,hz'⟩ := hz p hp
      obtain ⟨hu,hp⟩ := Nat.mem_primesLE.mp hp
      refine (mul_le_mul_of_nonneg_left (incidence_bound (I:=I.filter fun n => p ∈ M n)
        hp.pos hu ((filter_subset _ _).trans hi) ?_ hcard) (log_natCast_nonneg p)).trans_eq ?_
      · intro n hn
        exact hz' n (mem_filter.mp hn).1 (mem_filter.mp hn).2
      · ring
    _ ≤ _ := by
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (inverse_cube_primes Y) (by positivity : (0:ℝ)≤32*Y)).trans_eq ?_
      ring

/-- Replacing the ambient length 4X by X in the incidence estimate. -/
theorem incidence_four {X : ℕ} {I : Finset ℕ} {M : ℕ → Finset ℕ}
    (hi : I ⊆ range (4*X)) (hm : ∀ n ∈ I, M n ⊆ (4*X).primesLE)
    (hz : ∀ p ∈ (4*X).primesLE, ∃ Z : Finset ℕ, (Z.card:ℝ) ≤ 16*(cube p)^2 ∧
      ∀ n ∈ I, p ∈ M n → n%p ∈ Z) :
    ∑ n ∈ I, mass (M n) ≤ 2048*log 4*X*(cube X)^2 := by
  refine (incidence_sum hi hm hz).trans ?_
  have h4 := log_nonneg (by norm_num : (1:ℝ)≤4)
  have hx : 0 ≤ cube X := Real.rpow_nonneg (by positivity) _
  have h : cube 4 ≤ 2 := by
    apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by norm_num)
    rw [cube_pow (by norm_num)]
    norm_num
  rw [Nat.cast_mul,Nat.cast_ofNat,cube_mul (by norm_num) (by positivity)]
  have hc := cube_pos (by norm_num : (0:ℝ)<4)
  have ht := pow_le_pow_left₀ (mul_nonneg hc.le hx) (mul_le_mul_of_nonneg_right h hx) 2
  refine (mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ 128*log 4*(4*X))).trans_eq ?_
  ring

end OddZeta.SingleRow

#lint+ docBlameThm

