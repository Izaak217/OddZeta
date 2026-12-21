module

import Batteries.Tactic.Lint
public import OddZeta.V3.PeriodBridge
public import OddZeta.V3.EllipticChange
public import OddZeta.V3.PeriodOldRow

/-! # Simultaneous non-CM planes after a finite restriction · v3.0.0

Lombardo's input concerns the common-determinant product for the
whole chosen list, with non-CM pairwise geometrically nonisogenous
curves. The restricted elementary directions are derived from powers
of actual elements of that product.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

namespace Planes

open Module Elliptic
open Period (Cyclic OldRow PairClosed Slice table code geometricRow)
open scoped Classical

variable {Γ K I B : Type} [Group Γ] [Field K] {J : I → Type}
    {ρ : Action Γ K I} {c : Γ → Block K J} {H : Subgroup Γ}

/-- Restriction to the subgroup fixing all data in a finite test. -/
def restrict (ρ : Action Γ K I) (H : Subgroup Γ) : Action H K I :=
  fun i => (ρ i).comp H.subtype

/-- The simultaneous compact kernel is the pullback of the old one. -/
theorem kernel_restrict (s : H) : s ∈ kernel (restrict ρ H) ↔ s.val ∈ kernel ρ := by
  rw [mem_kernel,mem_kernel]
  rfl

variable {ρ₀ : Action Γ ℚ_[2] I}

/-- A positive power of each common-determinant integral point still
lies in the joint image after shrinking the arithmetic group. -/
theorem power (ho : Lombardo ρ₀) (hH : H.index ≠ 0) {a : Elliptic.Frame ℚ_[2] I}
    (ha : a ∈ commonGroup I) :
    ∃ n : ℕ, 0 < n ∧ ∃ g : H, frame (restrict ρ₀ H) g = a^n := by
  obtain ⟨n,hn,g,hg⟩ := ho.power ha
  obtain ⟨m,hm,_,h⟩ := H.exists_pow_mem_of_index_ne_zero hH g
  refine ⟨n*m,Nat.mul_pos hn hm,⟨g^m,h⟩,?_⟩
  change frame ρ₀ (g^m) = a^(n*m)
  rw [map_pow,hg,pow_mul]

/-- The restricted elementary motions follow simultaneously on all
nonisogenous planes. -/
theorem open_restrict (ho : Lombardo ρ₀) (hH : H.index ≠ 0) :
    OpenImage (restrict ρ₀ H) := by
  constructor
  · obtain ⟨n,hn,g,hg⟩ := power ho hH (triple_mem I)
    refine ⟨g,3^n,triple_infinite hn,?_⟩
    intro i x
    exact (DFunLike.congr_fun (congrFun hg i) x).trans (triple_pow i n x)
  · intro i
    obtain ⟨n,hn,g,hg⟩ := power ho hH (up_mem i)
    refine ⟨g,n,Nat.cast_ne_zero.mpr hn.ne',upper_iff.mpr ?_⟩
    rw [hg,← map_pow,up_pow,mul_one]
  · intro i
    obtain ⟨n,hn,g,hg⟩ := power ho hH (down_mem i)
    refine ⟨g,n,Nat.cast_ne_zero.mpr hn.ne',lower_iff.mpr ?_⟩
    rw [hg,← map_pow,down_pow,mul_one]

/-- The same motions hold after extending local scalars. -/
theorem scalar_restrict [Algebra ℚ_[2] K] (ho : Lombardo ρ₀) (hH : H.index ≠ 0) :
    OpenImage (restrict (Scalars.action (algebraMap ℚ_[2] K) ρ₀) H) :=
  Scalars.openImage (algebraMap ℚ_[2] K) (open_restrict ho hH)

end Planes
end OddZeta.V3.Symplectic

#lint+ docBlameThm
