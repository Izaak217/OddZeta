module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightFamily
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Level independence of normalized Gamma powers and their weight ranks · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical

open Submodule

variable {N d : ℕ} [NeZero N] [NeZero d]

/-- Enlarging the common level replaces a normalized period by an exact
positive integral power, with no undetermined scalar. -/
theorem inflate_Y (h : d ∣ N) (a : Num d) :
    Y (inflate h a) = Y a ^ (N/d) := by
  rw [Y,Y,inflate_gamma,div_pow,← pow_mul,← pow_mul,
    mul_assoc,mul_comm d (N/d),Nat.div_mul_cancel h]

/-- The linear map of rational weight vectors for a change of level. -/
def expand (h : d ∣ N) : ((ZMod d)ˣ → ℚ) →ₗ[ℚ] ((ZMod N)ˣ → ℚ) :=
  ((N/d : ℕ) : ℚ) • LinearMap.pi (fun u ↦ LinearMap.proj (ZMod.unitsMap h u))

/-- No rational direction is lost on passage to any multiple. -/
theorem expand_injective (h : d ∣ N) : Function.Injective (expand h) := by
  have hn : ((N/d : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) h) (NeZero.pos d)).ne'
  intro v w he
  funext u
  obtain ⟨x,rfl⟩ := ZMod.unitsMap_surjective h u
  exact mul_left_cancel₀ hn (congrFun he x)

/-- Every column is transported by this same linear map. -/
theorem expand_weight (h : d ∣ N) (a : Num d) :
    expand h (weight a) = weight (inflate h a) := by
  funext u
  change ((N/d : ℕ) : ℚ) * weight a (ZMod.unitsMap h u) = _
  rw [weight,weight,inflate_H,Int.cast_mul,Int.cast_natCast]

variable {ι : Type}

/-- Changing the common denominator does not alter the independence test
for a specified list, with no injectivity requirement on its labels. -/
theorem level_independent (h : d ∣ N) (a : ι → Num d) :
    LinearIndependent ℚ (fun i ↦ weight (inflate h (a i))) ↔
      LinearIndependent ℚ (weight ∘ a) := by
  have he : (fun i ↦ weight (inflate h (a i))) = expand h ∘ (weight ∘ a) :=
    funext fun i ↦ (expand_weight h (a i)).symm
  rw [he]
  exact ⟨LinearIndependent.of_comp _,fun H ↦ H.map' _
    (LinearMap.ker_eq_bot.mpr (expand_injective h))⟩

/-- The rational rank of every family is independent of the common denominator. -/
theorem level_rank (h : d ∣ N) (a : ι → Num d) :
    Module.finrank ℚ (span ℚ (Set.range (fun i ↦ weight (inflate h (a i))))) =
      Module.finrank ℚ (span ℚ (Set.range (weight ∘ a))) := by
  have he : (fun i ↦ weight (inflate h (a i))) = expand h ∘ (weight ∘ a) :=
    funext fun i ↦ (expand_weight h (a i)).symm
  rw [he,Set.range_comp,← Submodule.map_span]
  exact (Submodule.equivMapOfInjective (expand h) (expand_injective h) _).finrank_eq.symm

end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
