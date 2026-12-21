module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightMean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A maximum principle with descent on the least representative · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


namespace Dist

open Character.Distribution


open ZMod (dft)

variable {N m k : ℕ} [NeZero N] [NeZero m] [NeZero k]

/-- A nonzero maximum at a multiple forces equality at the zeroth lift.
Only the triangle inequality is needed, including for complex values. -/
theorem attained {f : ZMod (m*k) → ℂ} (hf : f ∈ space (m*k)) (a : ZMod m)
    (h : ∀ x, ‖fourier f x‖ ≤ ‖fourier f (multiple k a)‖) :
    ‖fourier f (lift (a,(0 : ZMod k)))‖ = ‖fourier f (multiple k a)‖ := by
  refine le_antisymm (h _) (le_of_not_gt ?_)
  intro ht
  have hs : (∑ j : ZMod k, ‖fourier f (lift (a,j))‖) <
      ∑ _j : ZMod k, ‖fourier f (multiple k a)‖ :=
    sum_lt_sum (fun j _ ↦ h (lift (a,j))) ⟨0,mem_univ _,ht⟩
  have he := (norm_sum_le _ _).trans_lt hs
  rw [mean hf,norm_mul,Complex.norm_natCast,sum_const,card_univ,ZMod.card,
    nsmul_eq_mul] at he
  exact lt_irrefl _ he

/-- The least positive representative attaining the maximum must be a unit.
No assertion is made about the other maximum points. -/
theorem descent {f : ZMod (m*k) → ℂ} (hf : f ∈ space (m*k)) (hk : 1 < k)
    (z : ZMod (m*k)) (hz : 0 < z.val) (hd : k ∣ z.val)
    (hm : ∀ x, ‖fourier f x‖ ≤ ‖fourier f z‖)
    (hl : ∀ x, ‖fourier f x‖ = ‖fourier f z‖ → z.val ≤ x.val) : False := by
  obtain ⟨w,hw⟩ := hd
  have hw' : w < m := by
    have h := ZMod.val_lt z
    rw [hw,mul_comm m k] at h
    exact (Nat.mul_lt_mul_left (NeZero.pos k)).mp h
  let a := (w : ZMod m)
  have he : a.val = w := ZMod.val_natCast_of_lt hw'
  have hh : multiple k a = z := ZMod.val_injective _ (by rw [multiple_val,he,hw])
  have hm' : ∀ x, ‖fourier f x‖ ≤ ‖fourier f (multiple k a)‖ := by rw [hh]; exact hm
  have ha := attained hf a hm'
  rw [hh] at ha
  have hlt := hl _ ha
  rw [lift_val,ZMod.val_zero,mul_zero,add_zero,he,hw] at hlt
  have hp : 0 < w := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,mul_zero] at hw
    omega
  have hs := Nat.mul_lt_mul_of_pos_right hk hp
  rw [one_mul] at hs
  exact hs.not_ge hlt

/-- No proper common divisor is possible at a positive least maximizer. -/
theorem primitive {f : ZMod N → ℂ} (hf : f ∈ space N)
    (z : ZMod N) (hz : 0 < z.val)
    (hm : ∀ x, ‖fourier f x‖ ≤ ‖fourier f z‖)
    (hl : ∀ x, ‖fourier f x‖ = ‖fourier f z‖ → z.val ≤ x.val) :
    IsUnit z := by
  have hdiv (r : ℕ) (hr : 1 < r) (h : r ∣ N) (hd : r ∣ z.val) : False := by
    obtain ⟨s,hs⟩ := h
    rw [mul_comm] at hs
    subst N
    have : NeZero s := ⟨left_ne_zero_of_mul (NeZero.ne (s*r))⟩
    have : NeZero r := ⟨right_ne_zero_of_mul (NeZero.ne (s*r))⟩
    exact descent hf hr z hz hd hm hl
  rw [← ZMod.natCast_zmod_val z,ZMod.isUnit_iff_coprime]
  change z.val.gcd N = 1
  have h := Nat.gcd_pos_of_pos_left N hz
  exact le_antisymm (le_of_not_gt (fun hr ↦
    hdiv _ hr (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))) h

/-- Unit frequencies alone detect every odd distribution on the composite
cyclic group. This is a statement about additive Fourier frequencies. -/
theorem detect {f : ZMod N → ℂ} (hf : f ∈ space N)
    (hu : ∀ u : (ZMod N)ˣ, fourier f u = 0) : f = 0 := by
  obtain ⟨y,_,hy⟩ := exists_max_image univ (fun x ↦ ‖fourier f x‖) univ_nonempty
  let M := univ.filter (fun x ↦ ‖fourier f x‖ = ‖fourier f y‖)
  obtain ⟨z,hz,hl⟩ := exists_min_image M ZMod.val
    ⟨y,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have hzy := (mem_filter.mp hz).2
  have hm (x) : ‖fourier f x‖ ≤ ‖fourier f z‖ := (hy x (mem_univ _)).trans_eq hzy.symm
  have h0 : fourier f z = 0 := by
    by_cases he : z = 0
    · subst z
      have ho := (ZMod.dft_odd_iff.mpr hf.1) 0
      rw [neg_zero] at ho
      rw [fourier,neg_zero]
      have ht : (2 : ℂ)*dft f 0 = 0 := by rw [two_mul,← eq_neg_iff_add_eq_zero]; exact ho
      exact (mul_eq_zero.mp ht).resolve_left two_ne_zero
    have hz' := Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr he)
    have hv := primitive hf z hz' hm
      (fun x hx ↦ hl x (mem_filter.mpr ⟨mem_univ _,hx.trans hzy⟩))
    exact hu hv.unit
  apply ZMod.dft.injective
  rw [map_zero]
  funext x
  have hh := hm (-x)
  rw [h0,norm_zero,fourier,neg_neg] at hh
  exact norm_le_zero_iff.mp hh

end Dist


end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
