module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterInflation
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Ring

/-! # All imprimitive Gauss frequencies · v3.0.0

For the pullback from conductor m to level m times k, removing the
nonunits by Möbius inversion gives a closed divisor formula. It includes
the zero frequency and applies to the conductor-one character. The
calculation takes place in characteristic zero, prior to any analytic
specialization or finite numerical test.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Distribution

open Finset DirichletCharacter ArithmeticFunction
open scoped ArithmeticFunction.Moebius

variable {m k : ℕ} [NeZero m] [NeZero k]

/-- The arithmetic coefficient detecting coprimality to the extra factor. -/
theorem sieve (k : ℕ) [NeZero k] (a : ℕ) :
    (∑ d ∈ k.divisors, if d ∣ a then (μ d : ℂ) else 0) =
      if a.Coprime k then 1 else 0 := by
  have hn : a.gcd k ≠ 0 := (Nat.gcd_pos_of_pos_right a (NeZero.pos k)).ne'
  have he : k.divisors.filter (fun d => d ∣ a) = (a.gcd k).divisors := by
    ext d
    simp [Nat.mem_divisors, hn, NeZero.ne k, Nat.dvd_gcd_iff, and_comm]
  have hz := DFunLike.congr_fun (coe_moebius_mul_coe_zeta (R := ℂ)) (a.gcd k)
  rw [coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hz
  rw [← sum_filter, he]
  exact hz

/-- The sum over all lifts without the unit restriction. -/
def rawFrequency (χ : DirichletCharacter ℂ m) (k : ℕ) [NeZero k] (t : ℕ) :=
  ∑ a : ZMod (m*k), χ (a.val : ZMod m) * ZMod.stdAddChar a ^ t

/-- Orthogonality over all lifts enforces divisibility of the frequency. -/
theorem raw_frequency (χ : DirichletCharacter ℂ m) (k : ℕ) [NeZero k] (t : ℕ) :
    rawFrequency χ k t =
      if k ∣ t then (k : ℂ) * ∑ a : ZMod m, χ a * ZMod.stdAddChar a ^ (t/k) else 0 := by
  let e := Equiv.ofBijective _ (lift_bijective (m := m) (k := k))
  rw [rawFrequency, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hh (a : ZMod m) (b : ZMod k) : ZMod.stdAddChar (lift (a,b)) =
      ZMod.stdAddChar (a.val : ZMod (m*k)) * ZMod.stdAddChar b := by
    rw [lift, AddChar.map_add_eq_mul, phase_mul, ZMod.natCast_zmod_val]
  have hr (a : ZMod m) (b : ZMod k) : ((lift (a,b)).val : ZMod m) = a := by
    rw [lift_val, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
      add_zero, ZMod.natCast_zmod_val]
  simp only [e, Equiv.ofBijective_apply, hr, hh, mul_pow, ← mul_sum, root_sum]
  split
  next hd =>
    rw [mul_sum]
    apply sum_congr rfl
    intro a _
    have he : ZMod.stdAddChar (a.val : ZMod (m*k)) ^ t =
        ZMod.stdAddChar a ^ (t/k) := by
      conv_lhs => rw [← Nat.mul_div_cancel' hd]
      rw [pow_mul, phase_raise, ZMod.natCast_zmod_val]
    rw [he]
    ring
  next => simp

/-- At multiples of d the old phase and the common factor on the
character line can both be read on the smaller level. -/
theorem multiples_frequency (χ : DirichletCharacter ℂ m)
    (k d : ℕ) [NeZero k] [NeZero d] (t : ℕ) :
    (∑ a : ZMod (m*k*d), if d ∣ a.val then
        χ (a.val : ZMod m) * ZMod.stdAddChar a ^ t else 0) =
      χ (d : ZMod m) * rawFrequency χ k t := by
  rw [rawFrequency, mul_sum]
  symm
  refine Fintype.sum_of_injective (multiple d) (multiple_injective d) _ _ ?_ ?_
  · intro a ha
    rw [ite_eq_right]
    rintro ⟨l,hl⟩
    have hh := ZMod.val_lt a
    rw [hl, mul_comm (m*k) d] at hh
    have h : l < m*k := (Nat.mul_lt_mul_left (NeZero.pos d)).mp hh
    apply ha
    refine ⟨(l : ZMod (m*k)), ?_⟩
    rw [multiple, ZMod.val_natCast, Nat.mod_eq_of_lt h, ← Nat.cast_mul, ← hl,
      ZMod.natCast_zmod_val]
  · intro a
    have he : ZMod.stdAddChar (multiple d a) = ZMod.stdAddChar a := by
      rw [multiple, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, phase_raise,
        ZMod.natCast_zmod_val]
    rw [multiple_val, ite_eq_left (dvd_mul_right d _), Nat.cast_mul, map_mul, he, mul_assoc]

/-- Primitive finite transform on all residues. -/
theorem base_frequency {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) (t : ℕ) :
    ∑ a : ZMod m, χ⁻¹ a * ZMod.stdAddChar a ^ t = χ (t : ZMod m) * gauss χ := by
  rw [← gauss_frequency hχ]
  symm
  refine Fintype.sum_of_injective Units.val Units.val_injective _ _ ?_ ?_
  · intro a ha
    rw [MulChar.map_nonunit _ (show ¬IsUnit a from fun h => ha ⟨h.unit,h.unit_spec⟩), zero_mul]
  · intro a
    rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]

omit [NeZero m] [NeZero k] in
/-- The extra unit condition at a general, possibly composite, factor. -/
theorem inflated_sieve (χ : DirichletCharacter ℂ m) (k n : ℕ) :
    changeLevel (dvd_mul_right m k) χ (n : ZMod (m*k)) =
      χ (n : ZMod m) * (if n.Coprime k then 1 else 0) := by
  have hu : IsUnit (n : ZMod (m*k)) ↔ n.Coprime m ∧ n.Coprime k := by
    rw [ZMod.isUnit_iff_coprime, Nat.coprime_mul_iff_right]
  by_cases h : n.Coprime k
  · rw [ite_eq_left h, mul_one]
    by_cases hc : n.Coprime m
    · have hv := hu.mpr ⟨hc,h⟩
      rw [← hv.unit_spec, changeLevel_eq_cast_of_dvd, hv.unit_spec,
        ZMod.cast_natCast (dvd_mul_right m k)]
    · rw [MulChar.map_nonunit _ (fun u => hc (hu.mp u).1),
        MulChar.map_nonunit _ (fun u => hc ((ZMod.isUnit_iff_coprime n m).mp u))]
  · rw [ite_eq_right h, mul_zero, MulChar.map_nonunit _ (fun u => h (hu.mp u).2)]

/-- Exact arithmetic contribution of one divisor of the extra factor. -/
def divisorTerm (χ : DirichletCharacter ℂ m) (k t d : ℕ) : ℂ :=
  if (k/d) ∣ t then (μ d : ℂ) * χ⁻¹ (d : ZMod m) * ((k/d : ℕ) : ℂ) *
    χ ((t/(k/d) : ℕ) : ZMod m) else 0

/-- Frequency on the multiples of one divisor, with the primitive normalization. -/
theorem divisor_frequency {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive)
    (k d : ℕ) [NeZero k] (hd : d ∣ k) (t : ℕ) :
    (μ d : ℂ) * (∑ a : ZMod (m*k), if d ∣ a.val then
      χ⁻¹ (a.val : ZMod m) * ZMod.stdAddChar a ^ t else 0) =
      gauss χ * divisorTerm χ k t d := by
  obtain ⟨l,hl⟩ := hd
  rw [mul_comm d l] at hl
  subst k
  have : NeZero d := ⟨right_ne_zero_of_mul (NeZero.ne (l*d))⟩
  have : NeZero l := ⟨left_ne_zero_of_mul (NeZero.ne (l*d))⟩
  rw [divisorTerm, Nat.mul_div_cancel _ (NeZero.pos d)]
  have he : m * (l*d) = m*l*d := (mul_assoc _ _ _).symm
  have hs (N : ℕ) [NeZero N] (hN : N = m*l*d) :
      (∑ a : ZMod N, if d ∣ a.val then
        χ⁻¹ (a.val : ZMod m) * ZMod.stdAddChar a ^ t else 0) =
      χ⁻¹ (d : ZMod m) * rawFrequency χ⁻¹ l t := by
    subst N
    exact multiples_frequency _ _ _ _
  rw [hs _ he, raw_frequency]
  split
  next => rw [base_frequency hχ]; ring
  next => ring

/-- The imprimitive Fourier transform over all extra divisors. -/
theorem all_divisors {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive)
    (k : ℕ) [NeZero k] (t : ℕ) :
    ∑ a : (ZMod (m*k))ˣ, (changeLevel (dvd_mul_right m k) χ)⁻¹ a *
      ZMod.stdAddChar a.val ^ t = gauss χ * ∑ d ∈ k.divisors, divisorTerm χ k t d := by
  rw [← map_inv]
  let F := fun a : ZMod (m*k) => χ⁻¹ (a.val : ZMod m) * ZMod.stdAddChar a ^ t
  calc
    _ = ∑ a : ZMod (m*k), changeLevel (dvd_mul_right m k) χ⁻¹ a * ZMod.stdAddChar a ^ t := by
      refine Fintype.sum_of_injective Units.val Units.val_injective _ _ ?_ (fun _ => rfl)
      intro a ha
      rw [MulChar.map_nonunit _ (show ¬IsUnit a from fun h => ha ⟨h.unit,h.unit_spec⟩), zero_mul]
    _ = ∑ a : ZMod (m*k), ∑ d ∈ k.divisors,
        (μ d : ℂ) * (if d ∣ a.val then F a else 0) := by
      apply sum_congr rfl
      intro a _
      have h := inflated_sieve χ⁻¹ k a.val
      rw [ZMod.natCast_zmod_val] at h
      rw [h, ← sieve, mul_sum, sum_mul]
      apply sum_congr rfl
      intro d _
      dsimp only [F]
      split <;> ring
    _ = _ := by
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro d hd
      rw [← mul_sum]
      exact divisor_frequency hχ k d (Nat.dvd_of_mem_divisors hd) t

/-- Squarefree product of precisely the primes introduced by the common level. -/
def newRadical (m k : ℕ) := ∏ p ∈ k.primeFactors \ m.primeFactors, p

/-- The radical of the new primes divides the extra factor. -/
theorem newRadical_dvd (m k : ℕ) : newRadical m k ∣ k :=
  dvd_trans (prod_dvd_prod_of_subset _ _ _ sdiff_subset) (Nat.prod_primeFactors_dvd k)

/-- Nonzero terms come only from squarefree divisors supported on the new primes. -/
theorem support_new (χ : DirichletCharacter ℂ m) (k : ℕ) [NeZero k] {d : ℕ}
    (hd : d ∣ k) (t : ℕ) (h : divisorTerm χ k t d ≠ 0) : d ∣ newRadical m k := by
  have hm : μ d ≠ 0 := by
    intro hz
    simp [divisorTerm, hz] at h
  have hc : IsUnit (d : ZMod m) := by
    by_contra hn
    simp [divisorTerm, MulChar.map_nonunit χ⁻¹ hn] at h
  have hcop := (ZMod.isUnit_iff_coprime d m).mp hc
  have hs := moebius_ne_zero_iff_squarefree.mp hm
  rw [← Nat.prod_primeFactors_of_squarefree hs]
  apply prod_dvd_prod_of_subset
  intro p hp
  refine mem_sdiff.mpr ⟨Nat.primeFactors_mono hd (NeZero.ne k) hp, ?_⟩
  intro hp'
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have hpm := Nat.dvd_of_mem_primeFactors hp'
  exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one
    (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpd hpm)

/-- Closed Möbius divisor formula at every frequency. The extra level may
contain arbitrarily high powers of the primes of the conductor. -/
theorem imprimitive_frequency {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive)
    (k : ℕ) [NeZero k] (t : ℕ) :
    ∑ a : (ZMod (m*k))ˣ, (changeLevel (dvd_mul_right m k) χ)⁻¹ a *
      ZMod.stdAddChar a.val ^ t =
      gauss χ * ∑ d ∈ (newRadical m k).divisors, divisorTerm χ k t d := by
  have hn : newRadical m k ≠ 0 := by
    intro h
    have he := newRadical_dvd m k
    rw [h, zero_dvd_iff] at he
    exact NeZero.ne k he
  rw [all_divisors hχ]
  congr 1
  symm
  refine sum_subset (Nat.divisors_subset_of_dvd (NeZero.ne k) (newRadical_dvd m k)) ?_
  intro d hd hdn
  by_contra hh
  exact hdn (Nat.mem_divisors.mpr ⟨support_new χ k (Nat.dvd_of_mem_divisors hd) t hh, hn⟩)


end OddZeta.V3.Character.Distribution

#lint+ docBlameThm

