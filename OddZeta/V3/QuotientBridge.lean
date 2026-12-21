module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientBeta
public import OddZeta.V3.QuotientReciprocal
public import OddZeta.V3.QuotientSelector
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientBridge · v3.0.0

From first-beta extraction to the normalized short-row equations.
All inverses and the dual representative are chosen once per fixed
circle multiplier, before either progression parameter is quantified.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Obstruction

open Polynomial Finset

variable {F : Type*} [Field F]

variable {s m n h b : ℕ} {A T U R : F[X]} {a c : F}

/-- Uniform normalization constant of the first-beta representative. -/
def multiplier (F : Type*) [Field F] (m : ℕ) : F := (-2 : F) ^ m * m.factorial

/-- The constant is invertible in characteristic zero. -/
theorem multiplier_ne [CharZero F] (m : ℕ) : multiplier F m ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')

/-- Any normalized functional extraction gives a congruence of Laurent rows. -/
theorem extraction_congruence (hs : s = m + 1)
    (ha : ∀ P, top (circle F s) (A * P) = moment 2 0 m (-1) P)
    (ht : circle F s ∣ X * T - 1) {w : Fin (n+1) → F}
    (he : ∀ P : F[X], ∑ j, w j * residual (circle F s) (U * P) (b + j.val * h) =
        moment 2 0 (s - 1) (-1) P + c * moment 2 1 0 (-1) P) :
    circle F s ∣ T ^ (b+1) * (row w).comp (T ^ h) * U - (A + C c * circle F m) := by
  subst s
  have hd : 0 < (circle F (m+1)).natDegree := by rw [circle_degree]; omega
  apply (top_duality (circle_monic _) hd).mp
  intro P
  rw [← row_residual (circle_monic _) (circle_zero _) hd ht, he P, Nat.add_sub_cancel,
    ← ha, eta_zero, ← top_layer m P, add_mul, mul_assoc (C c), C_mul']
  change _ = topLinear (circle F (m+1)) _
  rw [map_add, map_smul, smul_eq_mul]
  rfl

/-- Every multiple of a positive circle power vanishes at either node. -/
theorem at_root (ha : a ^ 2 = -1) (hs : 0 < s) {P : F[X]}
    (hp : circle F s ∣ P) : P.eval a = 0 := by
  obtain ⟨Q, rfl⟩ := hp
  rw [circle, eval_mul, eval_pow, eval_sub, eval_pow, eval_X, eval_C, ha, sub_self,
    zero_pow hs.ne', zero_mul]

/-- Inversion negates a circle node. -/
theorem inverse_eval (ha : a ^ 2 = -1) (hs : 0 < s)
    (ht : circle F s ∣ X * T - 1) : T.eval a = -a := by
  have he := at_root ha hs ht
  rw [eval_sub, eval_mul, eval_X, eval_one, sub_eq_zero] at he
  apply mul_left_cancel₀ (root_ne ha)
  rw [he, mul_neg, ← sq, ha, neg_neg]

variable [CharZero F]

/-- A successful row forces the fixed circle numerator to be nonzero at
both nodes, even if the original polynomial was not assumed to be a unit. -/
theorem forced_unit (ha : a ^ 2 = -1) (hm : 0 < m)
    (hd : circle F 1 ∣ A - C (multiplier F m) * X)
    (ht : circle F s ∣ X * T - 1) (hs : 0 < s)
    {P : F[X]} (he : circle F s ∣ P * U - (A + C c * circle F m)) :
    (U.comp T).eval a ≠ 0 := by
  rw [eval_comp, inverse_eval ha hs ht]
  have ha' : (-a) ^ 2 = -1 := (neg_sq a).trans ha
  have hx := at_root ha' (by decide : 0 < 1) hd
  rw [eval_sub, eval_mul, eval_C, eval_X, sub_eq_zero] at hx
  have hv := at_root ha' hs he
  rw [eval_sub, eval_add, eval_mul, eval_mul, hx, at_root ha' hm (dvd_refl _),
    mul_zero, add_zero, sub_eq_zero] at hv
  intro hz
  rw [hz, mul_zero] at hv
  exact mul_ne_zero (multiplier_ne m) (root_ne ha') hv.symm

/-- Fixed source constructed from a dual representative, the inverse of X
and an inverse of the reflected circle numerator. -/
def sourceOf (ha : a ^ 2 = -1) (hs : 0 < s)
    (hd : circle F 1 ∣ A - C (multiplier F m) * X)
    (ht : circle F s ∣ X * T - 1) (hr : circle F s ∣ R * U.comp T - 1) : Source F where
  a := a
  sq := ha
  A := R * A.comp T
  B := R * T ^ (2*m)
  scale := -multiplier F m / (-1) ^ m
  nonzero := div_ne_zero (neg_ne_zero.mpr (multiplier_ne m))
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  unit t := by
    have hy := point_sq ha t
    have hv := at_root hy hs hr
    rw [eval_sub, eval_mul, eval_one, sub_eq_zero] at hv
    rw [eval_mul, eval_pow, inverse_eval hy hs ht]
    exact mul_ne_zero (left_ne_zero_of_mul_eq_one hv)
      (pow_ne_zero _ (neg_ne_zero.mpr (point_ne ha t)))
  profile t := by
    have hy := point_sq ha t
    have hv := at_root (show (-point a t) ^ 2 = -1 by rw [neg_sq, hy])
      (by decide : 0 < 1) hd
    rw [eval_sub, eval_mul, eval_C, eval_X, sub_eq_zero] at hv
    rw [eval_mul, eval_comp, eval_mul, eval_pow, inverse_eval hy hs ht, hv,
      pow_mul, neg_sq, hy]
    have hn := pow_ne_zero m (neg_ne_zero.mpr (one_ne_zero (α := F)))
    field_simp

/-- The fixed source is chosen before any row span, origin, step or multiplier
in the free top column. A failure of the unit condition makes extraction
impossible for every pair. -/
theorem source_exists (ha : a ^ 2 = -1) (hs : 4 ≤ s) (U : F[X]) :
    ∃ D : Source F, ∀ n b h : ℕ, ∀ w : Fin (n+1) → F, ∀ c : F,
      (∀ P : F[X], ∑ j, w j * residual (circle F s) (U * P) (b + j.val * h) =
        moment 2 0 (s - 1) (-1) P + c * moment 2 1 0 (-1) P) →
      ∀ G Q : F[X], Q.natDegree ≤ s → row w = G * Q → Selects D s (b+1) h G := by
  have hs' : 0 < s := by omega
  have hm : s = s - 1 + 1 := by omega
  obtain ⟨A, hA, hd⟩ := beta_representative F (s - 1)
  rw [← hm] at hA
  obtain ⟨T, ht⟩ := exists_inverse_X (circle_zero (F := F) s)
  by_cases hu : ∀ t, (U.comp T).eval (point a t) ≠ 0
  · obtain ⟨R, hr⟩ := inverse_at_nodes ha hu s
    refine ⟨sourceOf ha hs' hd ht hr, ?_⟩
    intro n b h w c he G Q hq hw
    have hz := extraction_congruence hm hA ht he
    rw [hw] at hz
    exact ⟨Q, hq, c, solve_inverted ht hr hz⟩
  · let D : Source F := ⟨a, ha, X, 1, 1, one_ne_zero, by simp, by simp⟩
    refine ⟨D, ?_⟩
    intro n b h w c he _ _ _ _
    have hz := extraction_congruence hm hA ht he
    exact (hu (fun t => forced_unit (point_sq ha t) (by omega) hd ht hs' hz)).elim

end OddZeta.V3.Quotient.Obstruction

#lint+ docBlameThm
