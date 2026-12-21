module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreRank
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreSaturation · v3.0.0

Clearing a rational span relation in a possibly torsion group
using the quotient by a known subgroup.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre

variable {p q l : ℕ}


open TensorProduct

/-- A rational-span relation gives an actual nonzero integral multiple
inside any additive subgroup containing the generators. The quotient
may have torsion. -/
theorem saturation {A I : Type*} [AddCommGroup A] (S : AddSubgroup A)
    (v : I → A) (hv : ∀ i, v i ∈ S) {P : A}
    (hP : (1:ℚ) ⊗ₜ[ℤ] P ∈ Submodule.span ℚ
      (Set.range (fun i => (1:ℚ) ⊗ₜ[ℤ] v i))) :
    ∃ n : ℕ, 0 < n ∧ n • P ∈ S := by
  let M := S.toIntSubmodule
  let f := M.mkQ.baseChange ℚ
  have hk : Submodule.span ℚ (Set.range (fun i => (1:ℚ) ⊗ₜ[ℤ] v i)) ≤ LinearMap.ker f := by
    rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    have he : M.mkQ (v i) = 0 := (Submodule.Quotient.mk_eq_zero M).mpr (hv i)
    rw [SetLike.mem_coe,LinearMap.mem_ker]
    unfold f
    rw [LinearMap.baseChange_tmul,he,tmul_zero]
  have hz := LinearMap.mem_ker.mp (hk hP)
  unfold f at hz
  rw [LinearMap.baseChange_tmul] at hz
  obtain ⟨n,hn⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ)
    (TensorProduct.mk ℤ ℚ (A ⧸ M) 1) (m := M.mkQ P)).mp hz
  refine ⟨n.val.natAbs,Int.natAbs_pos.mpr (nonZeroDivisors.coe_ne_zero n),?_⟩
  have he : M.mkQ (n.val.natAbs • P) = 0 := by
    rw [map_nsmul]
    exact natAbs_nsmul_eq_zero.mpr hn
  exact (Submodule.Quotient.mk_eq_zero M).mp he


end OddZeta.V3.Legendre

#lint+ docBlameThm
