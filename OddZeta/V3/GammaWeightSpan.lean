module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightAnnihilator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Scalar extension and finite symbolic sublists · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


namespace Dist

open Character.Distribution


variable (F : Type) [Field F] [Algebra F ℂ]

/-- A rational power of a nonzero algebraic exponential remains algebraic
over any coefficient field. -/
def relativeLogs : Submodule ℚ ℝ where
  carrier := {x | IsAlgebraic F (Complex.exp (x : ℂ))}
  zero_mem' := by simp; exact isAlgebraic_one
  add_mem' := by
    intro x y hx hy
    change IsAlgebraic F (Complex.exp ((x+y : ℝ) : ℂ))
    rw [Complex.ofReal_add,Complex.exp_add]
    exact IsAlgebraic.mul hx hy
  smul_mem' := by
    intro q x hx
    change IsAlgebraic F (Complex.exp ((q • x : ℝ) : ℂ))
    apply IsAlgebraic.of_pow (Nat.pos_of_ne_zero q.den_ne_zero)
    rw [← Complex.exp_nat_mul,Rat.smul_def,Complex.ofReal_mul,Complex.ofReal_ratCast,
      ← mul_assoc,mul_comm (q.den : ℂ),Rat.cast_def,
      div_mul_cancel₀ _ (by exact_mod_cast q.den_ne_zero),Complex.exp_int_mul]
    exact mem_algebraicClosure_iff.mp ((algebraicClosure F ℂ).toSubfield.zpow_mem
      (mem_algebraicClosure_iff.mpr hx) q.num)

/-- The rational logarithms are old over every characteristic-zero field. -/
theorem logs_le [CharZero F] : logs ≤ relativeLogs F := by
  intro x hx
  exact (mem_algebraicClosure_iff.mp (show Complex.exp (x : ℂ) ∈ AlgNumbers from hx)).tower_top F

variable {ι κ V : Type} [Fintype ι] [Fintype κ] [AddCommGroup V] [Module ℚ V]

/-- A finite subset spanning all the weights also spans the readings
modulo algebraic exponentials. -/
theorem transfer_span (w : ι → V) (x : ι → ℝ) (S : Submodule ℚ ℝ)
    (hk : ∀ q : ι → ℚ, (∑ i, q i • w i) = 0 → (∑ i, q i • x i) ∈ S)
    (pick : κ → ι) (hp : ∀ j, x (pick j) ∈ S)
    {i : ι} (hi : w i ∈ Submodule.span ℚ (Set.range (w ∘ pick))) : x i ∈ S := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hi
  let q : ι → ℚ := Pi.single i 1 - ∑ j, c j • Pi.single (pick j) 1
  have hw : ∑ j, q j • w j = 0 := by
    rw [← Fintype.linearCombination_apply]
    simp only [q,map_sub,map_sum,map_smul,Fintype.linearCombination_apply_single,one_smul]
    exact sub_eq_zero.mpr hc.symm
  have hh := hk q hw
  rw [← Fintype.linearCombination_apply] at hh
  simp only [q,map_sub,map_sum,map_smul,Fintype.linearCombination_apply_single,one_smul] at hh
  have hu := S.add_mem hh (S.sum_mem (t := univ) fun j _ ↦ S.smul_mem (c j) (hp j))
  rwa [sub_add_cancel] at hu

end Dist


end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
