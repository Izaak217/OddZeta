module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDampingCollapse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A relation at any denominator gives a faithful relation for every active frequency · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Damping

open Finset
open scoped Classical

open ZMod

variable {N e M Q T h : ℕ} [NeZero N] [NeZero e] [NeZero Q] [NeZero T] [NeZero h]
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

omit [NeZero e] [NeZero N] [NeZero h] in
/-- The support orders are identical before and after compression. In particular
a chosen nonzero label need not belong to a full nonzero Galois orbit. -/
theorem compress_orders (hQ : Q = h * T) (hN : N = e * h) (w : ZMod Q → ℂ)
    (hp : ∀ b, w (b + (T : ZMod Q)) = w b) :
    orders e (compress T w) = orders N w := by
  have : NeZero h := ⟨by intro hz; exact NeZero.ne Q (by rw [hQ, hz, zero_mul])⟩
  ext m
  rw [mem_orders, mem_orders]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨(j.val : ZMod Q), hj, (compress_order hN _ _ (phase_section hQ j)).symm⟩
  · rintro ⟨b, hb, rfl⟩
    have hm : (stdAddChar b ^ h) ^ T = 1 := by
      rw [← pow_mul, ← hQ, phase_pow_period]
    obtain ⟨j, hj, _⟩ := phase_unique hm
    exact ⟨j, by rw [compress_eq hQ w hp j b hj.symm]; exact hb, compress_order hN b j hj.symm⟩

/-- The filtered nonzero label has an equally nonzero coefficient after
kernel collapse. Its order is retained, the argument is raised to h, and the
new character is faithful. This holds separately for every active frequency. -/
theorem extract (hQ : Q = N * M) {v : ℂ → V} (hv : IsBracket v)
    {t : ℂ} (ht : Radical t) (ha : t ∈ algebraicClosure ℚ ℂ)
    (w : ZMod Q → ℂ) (U : Submodule ℂ V)
    (hU : (∑ b, w b • v (1 - t * stdAddChar b)) ∈ U)
    (ρ : V →ₗ[ℂ] V) (hρ : ∀ y ∈ U, ρ y = y)
    (hx : ∀ b : ZMod Q, ρ (v (1 - t * stdAddChar b)) =
      v (1 - t * stdAddChar (b + (M : ZMod Q))))
    (s : ZMod N) (b : ZMod Q) (hb : component M w s b ≠ 0)
    (he : e = frequencyOrder s) (hN : N = e * h) (hT : T = e * M) :
    ∃ (χ : AddChar (ZMod e) ℂ) (w' : ZMod T → ℂ), Function.Injective χ ∧
      χ 1 = stdAddChar s ∧ w' ≠ 0 ∧
      (∀ j, w' (j + (M : ZMod T)) = (χ 1)⁻¹ * w' j) ∧
      orders e w' = orders N (component M w s) ∧ labelOrder N b ∈ orders e w' ∧
      (∑ j, w' j • v (1 - t ^ h * stdAddChar j)) ∈ U := by
  have hQT : Q = h * T := by rw [hQ, hT, hN]; ring
  have hc := component_shift hQ w s
  have hp := kernel_period hT s he _ hc
  obtain ⟨χ, hi, hs⟩ := faithful_character s he
  have ho := compress_orders hQT hN _ hp
  have hj : labelOrder N b ∈ orders e (compress T (component M w s)) := by
    rw [ho]
    exact mem_orders.mpr ⟨b, hb, rfl⟩
  refine ⟨χ, compress T (component M w s), hi, hs, ?_, ?_, ho, hj, ?_⟩
  · obtain ⟨j, hj, _⟩ := mem_orders.mp hj
    exact fun hzero => hj (congrFun hzero j)
  · rw [hs]
    exact compress_shift hQT hT s he _ hc
  · rw [← compress_relation hQT hv ht ha _ hp]
    exact component_mem hQ w (fun b => v (1 - t * stdAddChar b)) U hU ρ hρ hx s


end OddZeta.V3.Lerch.Damping
end

#lint+ docBlameThm
