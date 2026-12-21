module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveProjected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A full unit symmetry excludes a primitive prime conductor · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {N M Q m : ℕ} [NeZero N] [NeZero Q] [Fact m.Prime] {I : Type} [Fintype I]

/-- If multiplication realizes every unit of a prime conductor while
preserving the weights and fixing rotations, the entire prime-conductor
block at any given shift has zero Fourier coefficients. -/
theorem prime_columns (hQ : Q = N * M) (x : I → Index) (c : I → ℂ)
    (hl : ∀ i, (x i).level = N) (h : ℕ) (hh : 0 < h) (hhN : h ≤ N)
    (hm : m ∣ M) (hcop : N.Coprime m)
    (hs : ∀ j : ZMod m, j ≠ 0 → ∃ d : ℕ, (d : ZMod m) = j ∧ (d : ZMod N) = 1 ∧
      ∀ b : ZMod Q, total N x c (b * (d : ZMod Q)) = total N x c b)
    (j : ZMod m) (hj : IsUnit j) :
    (∑ i : {i // (x i).f = m ∧ (x i).h = h},
      c i.val * coefficients m ((x i.val).atLevel i.property.1) j) = 0 := by
  let a := (N : ZMod m)⁻¹
  have ha : (N : ZMod m) * a = 1 :=
    mul_inv_cancel₀ ((ZMod.isUnit_iff_coprime _ _).mpr hcop).ne_zero
  have he : stdAddChar a ^ Q = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (dvd_trans (orderOf_dvd_of_pow_eq_one (phase_pow_period a))
      (hQ ▸ dvd_mul_of_dvd_right hm N))
  obtain ⟨b,hb,_⟩ := phase_unique he
  let K := component M (total N x c) (h : ZMod N) b
  let F : ZMod m → ℂ := fun u =>
    ∑ i : {i // (x i).f = m ∧ (x i).h = h},
      c i.val * coefficients m ((x i.val).atLevel i.property.1) u
  have ht (u : ZMod m) (hu : u ≠ 0) : (N : ℂ) * F u = K * stdAddChar u ^ (a.val * h) := by
    obtain ⟨d,hd,hd',hw⟩ := hs u hu
    have hd₀ : stdAddChar (b * (d : ZMod Q)) = stdAddChar u ^ a.val := by
      rw [mul_comm, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, hb,
        ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, hd, ← AddChar.map_nsmul_eq_pow,
        nsmul_eq_mul, natCast_zmod_val, mul_comm]
    have hd₁ : label N (b * (d : ZMod Q)) = stdAddChar u := by
      rw [label, hd₀, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, natCast_zmod_val,
        ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ← mul_assoc, ha, one_mul]
    refine (projected hQ x c hl h hh hhN _ u (isUnit_iff_ne_zero.mpr hu) hd₁).trans ?_
    rw [component_fixed hQ _ hw hd', hd₀, pow_mul]
  have hsum : ∑ u, F u = 0 := by
    unfold F
    rw [sum_comm]
    refine sum_eq_zero fun i _ => ?_
    rw [← mul_sum, coeff_sum, mul_zero]
  have hzero : F 0 = 0 := by
    refine sum_eq_zero fun i _ => ?_
    rw [Boundary.primitive_support ((x i.val).primitive_level i.property.1) _ (by simp),
      mul_zero]
  rw [← add_sum_erase _ _ (mem_univ 0), hzero, zero_add] at hsum
  have hk : K = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_right (erase_phase (m := m) (a.val * h))
    rw [mul_sum, ← mul_zero (N : ℂ), ← hsum, mul_sum]
    refine sum_congr rfl fun u hu => (ht u (mem_erase.mp hu).1).symm
  have hv := ht j hj.ne_zero
  rw [hk, zero_mul] at hv
  exact (mul_eq_zero.mp hv).resolve_left (NeZero.ne _)

variable {J : Finset Index} {q : Nat.Primes} {e : ℕ} [NeZero e] [NeZero (2 * M)]
    {x : I → Index} {c : I → ℂ}

/-- In a nonzero primitive band, symmetry under all units of a given
prime cannot coexist with an active entry of that conductor. -/
theorem Band.excludes_prime (B : Band J q e M Q x c) (C : Chart e (2 * M) Q)
    (S : C.Solution q) (hw : S.w = B.w)
    (hc : (2 * e).Coprime m)
    (hs : ∀ j : ZMod m, j ≠ 0 → ∃ d : ℕ, (d : ZMod m) = j ∧ Fixed q.val e (2 * M) d)
    (hm : m ∈ orders (2 * e) B.w) : False := by
  rw [B.orders_eq] at hm
  obtain ⟨i,_,hi⟩ := mem_image.mp hm
  apply B.active i
  let T := {j // (x j).f = m ∧ (x j).h = (x i).h}
  let u : T → DirichletCharacter ℂ m := fun j => (x j.val).atLevel j.property.1
  have hu : Function.Injective u := by
    intro j l he
    apply Subtype.ext
    exact B.distinct (index_ext _ _ ((B.prime _).trans (B.prime _).symm) ((B.weight _).trans (B.weight _).symm)
      ((B.level _).trans (B.level _).symm) (j.property.2.trans l.property.2.symm)
      j.property.1 l.property.1 he)
  exact Boundary.primitive_detect u hu (fun j => (x j.val).primitive_level j.property.1)
    (fun j => c j.val) (prime_columns B.full x c B.level (x i).h (x i).h_pos
      ((x i).h_le.trans_eq (B.level i)) (hi ▸ B.divides i) hc (fun j hj => by
        obtain ⟨d,hd,ht⟩ := hs j hj
        exact ⟨d, hd, ht.2.1, by rw [← show S.w = total (2 * e) x c from hw]; exact S.original ht⟩))
      ⟨i, hi, rfl⟩

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
