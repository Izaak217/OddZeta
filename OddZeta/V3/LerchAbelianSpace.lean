module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchAbelianCyclo
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The algebraic span of cyclotomic arguments at arbitrary levels · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Abelian

open Finset
open scoped Classical

open Primitive


open Ordinary

variable {V : Type} [AddCommGroup V] [Module ℂ V] {v : ℂ → V}
    {K L : IntermediateField ℚ AlgNumbers}

/-- A nonzero number in a subfield gives a generator at that level. -/
theorem in_level (v : ℂ → V) {x : AlgNumbers} (hx : x ∈ K) (hn : x ≠ 0) :
    v x ∈ levelSpace v K := by
  let y : K := ⟨x,hx⟩
  have hy : y ≠ 0 := fun e ↦ hn (congrArg Subtype.val e)
  exact Submodule.subset_span ⟨Additive.ofMul (Units.mk0 y hy),rfl⟩

/-- Increasing the field only increases its bracket space. -/
theorem levels_le (v : ℂ → V) (h : K ≤ L) : levelSpace v K ≤ levelSpace v L := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  exact in_level v (h x.toMul.val.property) (number_ne x)

/-- Only genuine nonzero algebraic arguments were used. -/
theorem level_supported (v : ℂ → V) (K : IntermediateField ℚ AlgNumbers) :
    levelSpace v K ≤ supported v := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  exact Submodule.subset_span ⟨number x,number_ne x,rfl⟩

/-- The directed union of the common levels, always enlarged past two. -/
def space (v : ℂ → V) : Submodule AlgNumbers V where
  carrier := {z | ∃ N : ℕ, ∃ _ : NeZero N, 2 < N ∧ z ∈ levelSpace v (cyclo N)}
  zero_mem' := ⟨4,inferInstance,by decide,zero_mem _⟩
  add_mem' := by
    rintro x y ⟨m,hm,hm',hx⟩ ⟨n,hn,hn',hy⟩
    have h : m ≤ m*n := Nat.le_mul_of_pos_right m (by omega)
    refine ⟨m*n,inferInstance,hm'.trans_le h,?_⟩
    exact add_mem (levels_le v (cyclo_le (dvd_mul_right m n)) hx)
      (levels_le v (cyclo_le (dvd_mul_left n m)) hy)
  smul_mem' := by
    rintro c x ⟨m,hm,hm',hx⟩
    exact ⟨m,hm,hm',(levelSpace v (cyclo m)).smul_mem c hx⟩

/-- Every rational prime occurs already at level four. -/
theorem prime_in_space (v : ℂ → V) (q : Nat.Primes) : v (q.val : ℂ) ∈ space v := by
  refine ⟨4,inferInstance,by decide,?_⟩
  have ht : ((q.val : AlgNumbers) : ℂ) = (q.val : ℂ) := by simp
  rw [← ht]
  exact in_level v (natCast_mem _ _) (Nat.cast_ne_zero.mpr q.property.ne_zero)

/-- Either sign of the prime square root lies in the common field. -/
theorem sqrt_mem {p N : ℕ} [NeZero N] (hp : p.Prime) (hd : p ∣ N) (h8 : 8 ∣ N) :
    ∃ y : AlgNumbers, y ∈ cyclo N ∧ (y : ℂ) = (Real.sqrt p : ℂ) := by
  obtain ⟨y,hy,he⟩ := radical_exists hp hd h8
  have ht : (Real.sqrt p : ℂ) ^ 2 = (y : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    change _ = algebraMap AlgNumbers ℂ y ^ 2
    rw [← map_pow,he,map_natCast,Complex.ofReal_natCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with h|h
  · exact ⟨y,hy,h.symm⟩
  · exact ⟨-y,neg_mem hy,h.symm⟩

/-- Both endpoint signs and all root-of-unity twists belong to the
directed union, after taking the complementary argument. -/
theorem endpoint_in_space (v : ℂ → V) {x : ℂ} (hx : EndpointArgument x) :
    v (1 - x) ∈ space v := by
  have hn := (Alternating.arguments hx).2.2.2
  obtain ⟨p,hp,η,⟨m,hm,he⟩,rfl⟩ := hx
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨i,rfl,-⟩ := phase_unique he
  let N := 8 * (p*m)
  have h8 : 8 ∣ N := dvd_mul_right _ _
  have hd : p ∣ N := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hm' : m ∣ N := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hN : 2 < N := lt_of_lt_of_le (by decide : 2 < 8) (Nat.le_of_dvd (NeZero.pos _) h8)
  obtain ⟨y,hy,hy'⟩ := sqrt_mem hp hd h8
  let z : AlgNumbers := 1 - y⁻¹ * ph i
  have hz : z ∈ cyclo N :=
    sub_mem (one_mem _) (mul_mem (inv_mem hy) (root_mem hm' (ph_pow i)))
  have h : (z : ℂ) = 1 - radial p 2 * ZMod.stdAddChar i := by
    change algebraMap AlgNumbers ℂ (1 - y⁻¹ * ph i) = _
    rw [map_sub,map_one,map_mul,map_inv₀,radial_two]
    exact congrArg (fun w : ℂ ↦ 1 - w⁻¹ * ZMod.stdAddChar i) hy'
  rw [← h] at hn ⊢
  exact ⟨N,inferInstance,hN,in_level v hz (fun e ↦ hn (congrArg Subtype.val e))⟩

end OddZeta.V3.Lerch.Abelian
end

#lint+ docBlameThm
