module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveFactorPlace
public import OddZeta.V3.LerchPrimitiveNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Meeting primitive conjugates at full or split cyclotomic factors · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {q : Nat.Primes} {ℓ m : ℕ} {x y R : AlgNumbers} {a : ℤ} {f : AlgNumbers → AlgNumbers}

/-- A selected normalized place sees the given argument as one. -/
def Meets (ℓ : ℕ) (x : AlgNumbers) : Prop :=
  ∃ A : Adic ℓ, 0 < A.v ((1 - x : AlgNumbers) : ℂ)

/-- Conjugating the place lets us use any specified member of the orbit. -/
theorem Meets.conjugate {σ : Gamma} (h : Meets ℓ (σ x)) : Meets ℓ x := by
  obtain ⟨A,hA⟩ := h
  obtain ⟨B,hB⟩ := conjugate_place A σ
  exact ⟨B,by rw [hB,map_sub,map_one]; exact hA⟩

/-- Removing the radical from an integral factor leaves a positive valuation. -/
theorem meets_of_factor (A : Adic ℓ) (hq : ¬ℓ ∣ q.val) (hr : R ^ 2 = q.val)
    (hn : ((R - R * x : AlgNumbers) : ℂ) ≠ 0) (hp : 0 < A.v ((R - R * x : AlgNumbers) : ℂ)) :
    Meets ℓ x := by
  have he : ((R - R * x : AlgNumbers) : ℂ) = (R : ℂ) * ((1 - x : AlgNumbers) : ℂ) :=
    congrArg Subtype.val (mul_one_sub R x).symm
  rw [he] at hn hp
  rw [A.mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),sqrt_unit A hq hr,zero_add] at hp
  exact ⟨A,hp⟩

/-- A prime in the individual signed factor meets that exact lift. -/
theorem SignOrbit.meets [NeZero m] (H : SignOrbit q m R y f) (A : Adic ℓ)
    (hq : ¬ℓ ∣ q.val) (ha : signedProduct m R f = a) (hn : a.natAbs ≠ 0)
    (hd : ℓ ∣ a.natAbs) : Meets ℓ (y / R) := by
  obtain ⟨z,hz,h₀,hz'⟩ := positive_factor A (primitiveRoots m AlgNumbers)
    (fun z ↦ R - R * f z) ha hn hd
  have h := meets_of_factor A hq H.square h₀ hz'
  obtain ⟨σ,-,he⟩ := H.conjugate hz
  rw [he] at h
  exact h.conjugate

/-- An elementary identity comparing the two signed factors with their square. -/
theorem pair_identity (hr : R ^ 2 = q.val) (y : AlgNumbers) :
    (R - R * (y / R)) * (R - R * (-(y / R))) = (q.val : AlgNumbers) - y ^ 2 := by
  have hR : R ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 2 ≠ 0)] at hr
    exact Nat.cast_ne_zero.mpr q.property.ne_zero hr.symm
  rw [mul_neg,sub_neg_eq_add,mul_comm R (y / R),div_mul_cancel₀ _ hR,
    mul_comm,← sq_sub_sq,hr]

/-- A prime in the full cyclotomic value meets a lift over the specified
primitive phase, with one of the two possible signs. -/
theorem full_meets [NeZero m] (A : Adic ℓ) (hq : ¬ℓ ∣ q.val) (hr : R ^ 2 = q.val)
    (hy : IsPrimitiveRoot (y ^ 2) m) (hd : ℓ ∣ cyclo q m) :
    Meets ℓ (y / R) ∨ Meets ℓ (-(y / R)) := by
  have he : (∏ z ∈ primitiveRoots m AlgNumbers, ((q.val : AlgNumbers) - z)) =
      ((cyclo q m : ℤ) : AlgNumbers) := by rw [Int.cast_natCast,orbit_product q hy]
  obtain ⟨z,hz,h₀,hz'⟩ := positive_factor A (primitiveRoots m AlgNumbers)
    (fun z ↦ (q.val : AlgNumbers) - z) he (by rw [Int.natAbs_natCast]; exact (cyclo_pos q m).ne')
    (by rw [Int.natAbs_natCast]; exact hd)
  obtain ⟨σ,rfl⟩ := primitive_conjugate hy ((mem_primitiveRoots (NeZero.pos m)).mp hz)
  have hs : σ R ^ 2 = q.val := by rw [← map_pow,hr,map_natCast]
  have ht : (q.val : AlgNumbers) - σ (y ^ 2) =
      (σ R - σ R * σ (y / R)) * (σ R - σ R * σ (-(y / R))) := by
    rw [map_neg,map_div₀,map_pow,pair_identity hs]
  rw [ht] at h₀ hz'
  let u := σ R - σ R * σ (y / R)
  let w := σ R - σ R * σ (-(y / R))
  change (u : ℂ) * w ≠ 0 at h₀
  change 0 < A.v ((u : ℂ) * w) at hz'
  rcases positive_pair A h₀ hz' with h|h
  · exact Or.inl (Meets.conjugate (σ := σ)
      (meets_of_factor A hq hs (left_ne_zero_of_mul h₀) h))
  · exact Or.inr (Meets.conjugate (σ := σ)
      (meets_of_factor A hq hs (right_ne_zero_of_mul h₀) h))

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
