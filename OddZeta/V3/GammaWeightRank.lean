module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightSpectrum
public import OddZeta.V3.GammaWeightTelescoping
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact rational rank of all normalized Gamma weights · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical

open Character.Distribution Submodule

variable {N : ℕ} [NeZero N]

/-- The sawtooth is odd even at a nonunit numerator because multiplication
by a unit preserves nonzero classes. -/
theorem H_neg (a : Num N) (u : (ZMod N)ˣ) : H a (-u) = -H a u := by
  have : NeZero (u.val * a.val) := ⟨residue_ne_zero a u⟩
  rw [H,H,Units.val_neg,neg_mul,ZMod.val_neg_of_ne_zero,
    Nat.cast_sub (ZMod.val_lt _).le]
  ring

/-- The full rational span consists of odd functions. -/
theorem span_odd {x : (ZMod N)ˣ → ℚ} (hx : x ∈ span ℚ (Set.range weight))
    (u : (ZMod N)ˣ) : x (-u) = -x u := by
  induction hx using span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    rw [weight,weight,H_neg,Int.cast_neg]
  | zero => simp
  | add x y hx hy h1 h2 => rw [Pi.add_apply,Pi.add_apply,h1,h2,neg_add]
  | smul k x hx h => rw [Pi.smul_apply,Pi.smul_apply,h,smul_neg]

/-- Restriction to one representative from each sign pair proves the
upper bound over the rationals. -/
theorem upper (hN : 3 ≤ N) :
    Module.finrank ℚ (span ℚ (Set.range (weight (N := N)))) ≤ N.totient / 2 := by
  have : Fact (2 < N) := ⟨hN⟩
  let M := span ℚ (Set.range (weight (N := N)))
  let T : M →ₗ[ℚ] (Half N → ℚ) :=
    LinearMap.pi (fun a ↦ (LinearMap.proj (rep a)).comp M.subtype)
  have hi : Function.Injective T := by
    intro x y he
    have hf (a : Half N) : x.val (rep a) = y.val (rep a) := congrFun he a
    apply Subtype.ext
    funext u
    obtain ⟨⟨i,a⟩,rfl⟩ := signed_surjective (ZMod.neg_one_ne_one (n := N)) u
    cases i
    · exact hf a
    · change x.val (-rep a) = y.val (-rep a)
      rw [span_odd x.property,span_odd y.property,hf]
  have h := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi] at h
  have hc := half_card (ZMod.neg_one_ne_one (n := N))
  exact h.trans (by omega)

/-- Extension of the coefficient field cannot increase the number of
independent columns. -/
theorem lower (hN : 3 ≤ N) :
    N.totient / 2 ≤ Module.finrank ℚ (span ℚ (Set.range (weight (N := N)))) := by
  let T : ((ZMod N)ˣ → ℚ) →ₗ[ℚ] ((ZMod N)ˣ → ℂ) :=
    LinearMap.pi (fun u ↦ (Algebra.linearMap ℚ ℂ).comp (LinearMap.proj u))
  have hc : T '' (Set.range (weight (N := N))) = Set.range (column (N := N)) := by
    rw [← Set.range_comp]
    rfl
  refine (lower_complex hN).trans ?_
  refine (Submodule.finrank_span_le_finrank_span (R := ℚ)
    (Set.finite_range (column (N := N)))).trans ?_
  rw [← hc,← Submodule.map_span]
  exact Submodule.finrank_map_le _ _

/-- At every denominator at least three, including all imprimitive
numerators, the normalized rational weights have rank exactly φ(N)/2. -/
theorem rank (hN : 3 ≤ N) :
    Module.finrank ℚ (span ℚ (Set.range (weight (N := N)))) = N.totient / 2 :=
  le_antisymm (upper hN) (lower hN)

end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
