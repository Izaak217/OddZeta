module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchRadicals
public import OddZeta.V3.LerchSpan
public import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Algebraic constants and actual value spans · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open Finset ZMod Submodule

variable {N : ℕ} [NeZero N] {z : ℂ} {a : ℝ}

variable {K : IntermediateField ℚ ℂ}

/-- A complex phase is an algebraic number. -/
theorem phase_mem (j : ZMod N) : stdAddChar j ∈ algebraicClosure ℚ ℂ := by
  apply mem_algebraicClosure_iff.mpr
  apply IsAlgebraic.of_pow (Nat.pos_of_ne_zero (NeZero.ne N))
  rw [phase_pow_period]
  exact isAlgebraic_one

/-- Every lifted phase, including each of the two signs at the endpoints, is algebraic. -/
theorem phaseRoot_mem {Q : ℕ} [NeZero Q] (j : ZMod N) (i : ZMod Q) :
    phaseRoot j i ∈ algebraicClosure ℚ ℂ := by
  apply mem_algebraicClosure_iff.mpr
  apply IsAlgebraic.of_pow (Nat.pos_of_ne_zero (NeZero.ne Q))
  rw [phaseRoot_pow]
  exact mem_algebraicClosure_iff.mp (phase_mem j)

/-- The positive radical used to damp the series is algebraic. -/
theorem radial_mem (p Q : ℕ) [NeZero Q] : radial p Q ∈ algebraicClosure ℚ ℂ := by
  apply mem_algebraicClosure_iff.mpr
  apply IsAlgebraic.of_pow (Nat.pos_of_ne_zero (NeZero.ne Q))
  rw [radial_pow]
  exact mem_algebraicClosure_iff.mp (inv_mem ((algebraicClosure ℚ ℂ).natCast_mem p))

/-- Coefficients of every Dirichlet character are algebraic, including zero on nonunits. -/
theorem character_mem (χ : DirichletCharacter ℂ N) (n : ZMod N) :
    χ n ∈ algebraicClosure ℚ ℂ := by
  by_cases hn : IsUnit n
  · obtain ⟨u, rfl⟩ := hn
    apply mem_algebraicClosure_iff.mpr
    apply IsAlgebraic.of_pow (Fintype.card_pos (α := (ZMod N)ˣ))
    rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    exact isAlgebraic_one
  · rw [MulChar.map_nonunit χ hn]
    exact zero_mem _

/-- Normalized Fourier coefficients stay in the chosen comparison field. -/
theorem coefficients_mem (hK : algebraicClosure ℚ ℂ ≤ K) {c : ZMod N → ℂ}
    (hc : ∀ j, c j ∈ K) (i : ZMod N) : coefficients N c i ∈ K := by
  rw [coefficients_apply, dft_apply]
  exact mul_mem (inv_mem (K.natCast_mem N)) (sum_mem fun j _ =>
    mul_mem (hK (phase_mem _)) (hc j))

/-- A scalar lying in the comparison field multiplies any vector in a K-linear subspace. -/
theorem mul_mem_space {U : Submodule K ℂ} {b x : ℂ} (hb : b ∈ K) (hx : x ∈ U) :
    b * x ∈ U :=
  U.smul_mem (⟨b, hb⟩ : K) hx

/-- A finite Fourier sum of entries of a comparison subspace stays in that subspace. -/
theorem dft_mem_space (hK : algebraicClosure ℚ ℂ ≤ K) {U : Submodule K ℂ} {v : ZMod N → ℂ}
    (hv : ∀ j, v j ∈ U) (i : ZMod N) : dft v i ∈ U := by
  rw [dft_apply]
  exact U.sum_mem fun j _ => mul_mem_space (hK (phase_mem _)) (hv j)

/-- Joint variable ranks can be compared over the algebraic numbers or a larger base.
For complex damping it suffices that the damping factor lies in that base. -/
theorem span_modes_eq_grid (N : ℕ) [NeZero N] (hK : algebraicClosure ℚ ℂ ≤ K)
    (hzK : z ∈ K) (hz : ‖z‖ < 1) (hz0 : z ≠ 0) (k : ℕ) (ha : 0 < a) :
    span K (Set.range (modes N z k a)) = span K (Set.range (grid N z k a)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [modes_apply i hz k ha]
    refine dft_mem_space hK (fun j => ?_) (-i)
    rw [residue]
    exact mul_mem_space (div_mem (pow_mem hzK _) (pow_mem (K.natCast_mem N) _))
      (subset_span ⟨j, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    rw [grid_from_modes j hz hz0 k ha]
    exact mul_mem_space
      (div_mem (pow_mem (K.natCast_mem N) _) (mul_mem (K.natCast_mem N) (pow_mem hzK _)))
      (dft_mem_space (U := span K (Set.range (modes N z k a))) (v := modes N z k a)
        hK (fun i => subset_span ⟨i, rfl⟩) j)

/-- The actual polylogarithms at all roots and the full shifted grid have equal spans. -/
theorem span_li_eq_grid (N : ℕ) [NeZero N] (hK : algebraicClosure ℚ ℂ ≤ K)
    (hzK : z ∈ K) (hz : ‖z‖ < 1) (hz0 : z ≠ 0) (k : ℕ) :
    span K (Set.range (fun i : ZMod N => li (z * stdAddChar i) k)) =
      span K (Set.range (grid N z k 1)) := by
  rw [← span_modes_eq_grid N hK hzK hz hz0 k (by norm_num)]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    dsimp only
    rw [li_eq_mul_phi]
    exact mul_mem_space (mul_mem hzK (hK (phase_mem i))) (subset_span ⟨i, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hi : stdAddChar i ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [phase_norm]; exact one_ne_zero)
    have he : modes N z k 1 i = (z * stdAddChar i)⁻¹ * li (z * stdAddChar i) k := by
      rw [li_eq_mul_phi, inv_mul_cancel_left₀ (mul_ne_zero hz0 hi), modes]
    rw [he]
    exact mul_mem_space (inv_mem (mul_mem hzK (hK (phase_mem i)))) (subset_span ⟨i, rfl⟩)

/-- The phase and residue lists are equivalent for polynomial independence, with every index
counted. This statement alone makes no independence assertion about either list. -/
theorem algebraicIndependent_modes_iff (N : ℕ) [NeZero N] (hK : algebraicClosure ℚ ℂ ≤ K)
    (hzK : z ∈ K) (hz : ‖z‖ < 1) (hz0 : z ≠ 0) (k : ℕ) (ha : 0 < a) :
    AlgebraicIndependent K (modes N z k a) ↔ AlgebraicIndependent K (grid N z k a) :=
  algebraicIndependent_iff_of_span_eq (span_modes_eq_grid N hK hzK hz hz0 k ha) rfl

/-- Polylogarithm and shifted coordinates are equivalent for polynomial independence. -/
theorem algebraicIndependent_li_iff (N : ℕ) [NeZero N] (hK : algebraicClosure ℚ ℂ ≤ K)
    (hzK : z ∈ K) (hz : ‖z‖ < 1) (hz0 : z ≠ 0) (k : ℕ) :
    AlgebraicIndependent K (fun i : ZMod N => li (z * stdAddChar i) k) ↔
      AlgebraicIndependent K (grid N z k 1) :=
  algebraicIndependent_iff_of_span_eq (span_li_eq_grid N hK hzK hz hz0 k) rfl

/-- Every Dirichlet twist of a period dividing N is in the span of the corresponding
residue grid over the algebraic numbers. -/
theorem dirichlet_mem_span {d p : ℕ} [NeZero d] (hd : d ∣ N)
    (χ : DirichletCharacter ℂ d) (hp : 1 < p) (k : ℕ) (ha : 0 < a) :
    dirichlet χ p k a ∈ span (algebraicClosure ℚ ℂ) (Set.range (grid N (p : ℂ)⁻¹ k a)) := by
  rw [dirichlet_eq_sum_grid hd χ hp k ha]
  apply Submodule.sum_mem
  intro j _
  rw [residue]
  exact mul_mem_space (character_mem χ _)
    (mul_mem_space (div_mem (pow_mem (inv_mem ((algebraicClosure ℚ ℂ).natCast_mem p)) _)
      (pow_mem ((algebraicClosure ℚ ℂ).natCast_mem N) _)) (subset_span ⟨j, rfl⟩))

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
