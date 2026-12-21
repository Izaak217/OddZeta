module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveBand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact Fourier progression profiles of the primitive character data · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {N M Q m : ℕ} [NeZero N] [NeZero Q] [NeZero m] {I : Type} [Fintype I]

/-- A Fourier sum over lifts of a phase filters the shift class. -/
theorem phase_transform (hQ : Q = N * M) (h k : ℕ) (μ η : ℂ)
    (hμ : μ ^ M = 1) (hη : η ^ N = μ) :
    W (phaseWeight N h μ : ZMod Q → ℂ) (k : ZMod Q) =
      (if (k : ZMod N) = (h : ZMod N) then (N : ℂ) else 0) * ((η ^ h)⁻¹ * η ^ k) := by
  have ht := phaseRow_eq hQ h hμ hη 1 (fun z => (1 - z) ^ k)
  simp only [phaseRow, row, one_mul, sub_sub_cancel, smul_eq_mul] at ht
  have hp (b : ZMod Q) : stdAddChar (b * (k : ZMod Q)) = stdAddChar b ^ k := by
    rw [mul_comm, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  simp only [W, hp]
  rw [ht, ← phase_filter, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_pow, mul_pow, mul_inv_rev]
  ring

/-- Exactly one primitive contribution survives at a matching shift.
This includes the value at a nonunit, where the profile can vanish. -/
theorem weight_transform (hQ : Q = N * M) (i : Index) (hl : i.level = N)
    (hf : i.f ∣ M) (h : ℕ) (hh : 0 < h) (hhN : h ≤ N) (n : ℕ) :
    W (weight N i : ZMod Q → ℂ) ((h + N * n : ℕ) : ZMod Q) =
      if h = i.h then (N : ℂ) * i.χ (n : ZMod i.f) else 0 := by
  have hs : ((h + N * n : ℕ) : ZMod N) = ((i.h : ℕ) : ZMod N) ↔ h = i.h := by
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
    exact ⟨fun ht => shift_character_injective hh i.h_pos hhN
      (i.h_le.trans_eq hl) (congrArg stdAddChar ht), fun ht => by rw [ht]⟩
  have he (j : ZMod i.f) :
      W (phaseWeight N i.h (stdAddChar j) : ZMod Q → ℂ) ((h + N * n : ℕ) : ZMod Q) =
      if h = i.h then (N : ℂ) * stdAddChar j ^ n else 0 := by
    have hu : stdAddChar j ^ M = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (dvd_trans (orderOf_dvd_of_pow_eq_one (phase_pow_period j)) hf)
    have ht : liftPhase N j ≠ 0 := by
      intro hz
      exact phase_nonzero j (by rw [← liftPhase_pow N j, hz, zero_pow (NeZero.ne N)])
    rw [phase_transform hQ _ _ _ _ hu (liftPhase_pow _ _), if_congr hs rfl rfl]
    split
    · rename_i h'
      rw [h',pow_add,pow_mul,liftPhase_pow,inv_mul_cancel_left₀ (pow_ne_zero _ ht)]
    · rw [zero_mul]
  calc
    _ = ∑ j, coefficients i.f i.χ j *
        W (phaseWeight N i.h (stdAddChar j) : ZMod Q → ℂ) ((h + N * n : ℕ) : ZMod Q) := by
      simp only [W, weight_sum, sum_mul, mul_sum, mul_assoc]
      rw [sum_comm]
    _ = _ := by
      simp_rw [he]
      by_cases ht : h = i.h
      · simp only [ht, ↓reduceIte]
        rw [coefficients_eval (N := i.f) i.χ n, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        ring
      · simp [ht]

/-- The complete profile has one summand for each active primitive
character with the given lift shift. -/
def profile (N : ℕ) (x : I → Index) (c : I → ℂ) (h n : ℕ) : ℂ :=
  ∑ i, c i * (if h = (x i).h then (N : ℂ) * (x i).χ (n : ZMod (x i).f) else 0)

/-- Fourier inversion on the full phase array reads off the profile. -/
theorem total_transform (hQ : Q = N * M) (x : I → Index) (c : I → ℂ)
    (hl : ∀ i, (x i).level = N) (hf : ∀ i, (x i).f ∣ M)
    (h : ℕ) (hh : 0 < h) (hhN : h ≤ N) (n : ℕ) :
    W (total N x c : ZMod Q → ℂ) ((h + N * n : ℕ) : ZMod Q) = profile N x c h n := by
  unfold profile
  simp_rw [← fun i => weight_transform hQ (x i) (hl i) (hf i) h hh hhN n]
  simp only [W, total, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
