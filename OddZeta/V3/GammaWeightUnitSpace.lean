module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightUnitFourier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact denominator and surviving character lines · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


namespace Exact

open Character.Distribution Submodule


variable {N : ℕ} [NeZero N]

/-- Odd characters of the common level whose Bernoulli coefficient is nonzero. -/
abbrev Alive (N : ℕ) := {χ : Band N 2 // Survives χ}

/-- A surviving character as a function on the units. -/
def line (χ : Alive N) (u : (ZMod N)ˣ) : ℂ := χ.val.val u

/-- Translation extracts each surviving line from the span of the unit rows. -/
theorem line_mem (χ : Alive N) :
    line χ ∈ span ℂ (Set.range (wave (N := N))) := by
  have he : responseAt χ.val.val⁻¹ • line χ =
      ∑ x : (ZMod N)ˣ, χ.val.val⁻¹ x • wave x := by
    funext v
    simp only [line,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,translated_row]
    exact mul_comm _ _
  apply (Submodule.smul_mem_iff _ ((response_ne χ.val).mpr χ.property)).mp
  rw [he]
  exact Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ (subset_span ⟨x,rfl⟩)

/-- No other character lines occur, by inversion and parity. -/
theorem wave_mem (v : (ZMod N)ˣ) :
    wave v ∈ span ℂ (Set.range (line (N := N))) := by
  let X (χ : DirichletCharacter ℂ N) := (χ v * responseAt χ⁻¹) •
    (fun u : (ZMod N)ˣ ↦ χ u)
  have hφ : (N.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos N)).ne'
  have he : (N.totient : ℂ) • wave v = ∑ χ, X χ := by
    funext u
    simp only [wave,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,X,← Units.val_mul,← reconstruct]
    refine sum_congr rfl fun χ _ ↦ ?_
    rw [Units.val_mul,map_mul]
    ring
  apply (Submodule.smul_mem_iff _ hφ).mp
  rw [he]
  refine Submodule.sum_mem _ fun χ _ ↦ ?_
  by_cases ho : χ (-1) = (-1 : ℂ) ^ (2-1 : ℕ)
  · let ψ : Band N 2 := ⟨χ,ho⟩
    by_cases hs : Survives ψ
    · exact Submodule.smul_mem _ _ (subset_span ⟨⟨ψ,hs⟩,rfl⟩)
    have hz : responseAt χ⁻¹ = 0 := not_ne_iff.mp (fun hn ↦ hs ((response_ne ψ).mp hn))
    simp [X,hz]
  · simp [X,even_response ho]

/-- The complex span at exact denominator is the sum of precisely the
surviving character lines. -/
theorem wave_space :
    span ℂ (Set.range (wave (N := N))) = span ℂ (Set.range (line (N := N))) := by
  refine le_antisymm (span_le.mpr ?_) (span_le.mpr ?_)
  · rintro _ ⟨v,rfl⟩
    exact wave_mem v
  · rintro _ ⟨χ,rfl⟩
    exact line_mem χ

/-- Exact dimension over the complex numbers. -/
theorem wave_rank :
    Module.finrank ℂ (span ℂ (Set.range (wave (N := N)))) = Fintype.card (Alive N) := by
  rw [wave_space]
  apply finrank_span_eq_card
  exact (independent (N := N)).comp Subtype.val Subtype.val_injective
end Exact


end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
