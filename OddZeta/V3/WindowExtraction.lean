module

import Batteries.Tactic.Lint
public import OddZeta.V3.WindowPacket
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! # What a minimal window necessarily extracts · v3.0.0

At the dimension bound the first critical coordinate is forced. We
preserve the harmonic correction rather than assuming it vanishes.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.EulerWindow

open Polynomial Finset WindowField IntermediateField

variable {K I J τ : Type} [Field K] {s : ℕ}

/-- Index of the arctangent at 1. -/
def betaSlot (hs : 1 < s) : Slots s := (0, ⟨s-1,by omega⟩)

/-- The direct harmonic summand enters only this coordinate. -/
def harmSlot (hs : 1 < s) : Slots s := (1, ⟨0,by omega⟩)

/-- Adding the contribution of the direct harmonic summand. -/
def adjust (hs : 1 < s) (a : K) (L : Slots s → K) (i : Slots s) :=
  L i + if i = harmSlot hs then a * ((ratio s)⁻¹ : ℚ) else 0

variable [Algebra K ℂ]

/-- Formula for the adjusted row evaluated on an arbitrary circular vector. -/
theorem adjust_pair (hs : 1 < s) (a : K) (L : Slots s → K) (v : Slots s → ℂ) :
    pair (adjust hs a L) v = pair L v +
      algebraMap K ℂ (a * ((ratio s)⁻¹ : ℚ)) * v (harmSlot hs) := by
  simp [pair, adjust, add_mul, sum_add_distrib, apply_ite (algebraMap K ℂ), ite_mul]

/-- Correct normalization and sign, including at an even order. -/
theorem adjust_limit (hs : 1 < s) (a : K) (L : Slots s → K) :
    pair (adjust hs a L) (circleLimit s) =
      algebraMap K ℂ a * riemannZeta s + pair L (circleLimit s) := by
  rw [adjust_pair, map_mul, map_ratCast, mul_assoc, harmSlot, harmonic_slot hs, add_comm]

variable [Fintype J] [Fintype I] [Fintype τ]

omit [Algebra K ℂ] in
/-- The two channels determine every circular coefficient of the extractor. -/
theorem extract_slots [CharZero K] (hs : 1 < s) (L : J → Slots s → K) (w : J → K)
    (he : ∑ j, C (w j) * poly (L j) = X)
    (ha : ∀ i : Fin s, ∑ j, w j * L j (side (s-i.val), i) = 0) (t : Slots s) :
    ∑ j, w j * L j t = if t = betaSlot hs then 4 else 0 := by
  obtain ⟨t,i⟩ := t
  have hp := critical_sum L w he i
  have h := ha i
  by_cases hi : s-i.val = 1
  · have h' : i = (⟨s-1, by omega⟩ : Fin s) := Fin.ext (by dsimp; omega)
    norm_num [hi, peak, side] at hp h
    fin_cases t
    · simpa [betaSlot, h'] using hp
    · simpa [betaSlot] using h
  · have hi' : i ≠ (⟨s-1, by omega⟩ : Fin s) := by
      intro hi'
      rw [hi'] at hi
      simp only at hi
      omega
    simp only [betaSlot, Prod.mk.injEq, hi', and_false, ite_false]
    rw [ite_eq_right hi] at hp
    by_cases he' : Even (s-i.val) <;> simp only [he', peak, side, ite_true, ite_false] at hp h
    all_goals fin_cases t <;> first | exact h | exact hp

omit [Fintype J] in
/-- In a minimal system, recovery forces every interior vector killed
by all observations to vanish. -/
theorem interior_rank (L : J → Slots s → K) (R : J → I → K)
    (h : Submodule.span K (Set.range (augment (fun j => affine (L j) (R j))
        (fun j => poly (L j)))) = ⊤) (v : I → ℂ) (hv : ∀ j, pair (R j) v = 0) :
    v = 0 := by
  have hw := kernel_zero h (Sum.elim (fun _ => (0 : ℂ)) v)
    (fun j => by simp [affine, Fintype.sum_sum_type]; exact hv j)
  exact funext fun i => congrFun hw (.inr i)

/-- A full recovery with no spare sample produces a single extraction
identity valid on all columns, not only at the values to be recovered. -/
theorem normalize [CharZero K] (hs : 1 < s) (L : J → Slots s → K) (R : J → I → K)
    (y : I → ℂ) (a : K) (d : J → K) (v : J → ℂ)
    (hv : ∀ j, v j = algebraMap K ℂ (d j) + (algebraMap K ℂ a * riemannZeta s +
      (pair (L j) (circleLimit s) + pair (R j) y)))
    (hn : Fintype.card J = Fintype.card (Fin s ⊕ I) + 1)
    {z : τ → ℂ} (hz : AlgebraicIndependent K z)
    (hc : Fintype.card τ = Fintype.card J)
    (hr : ∀ i, z i ∈ adjoin K (Set.range v)) (hx : (Real.pi : ℂ) ∈ adjoin K (Set.range v)) :
    (∀ u : I → ℂ, (∀ j, pair (R j) u = 0) → u = 0) ∧
    ∃ w : J → ℂ, ∃ c : ℂ,
      (∀ u : Slots s → ℂ, ∑ j, w j * pair (L j) u = u (betaSlot hs) + c * u (harmSlot hs)) ∧
      (∀ u : I → ℂ, ∑ j, w j * pair (R j) u = 0) := by
  let M := fun j => adjust hs a (L j)
  let A := fun j => affine (M j) (R j)
  let P := fun j => poly (M j)
  let o := observe A P (Real.pi : ℂ) (numbers s y)
  have hle : adjoin K (Set.range v) ≤ adjoin K (Set.range o) := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨j,rfl⟩
    have ho : v j = algebraMap K ℂ (d j) + o j := by
      dsimp only [o, A, P]
      rw [observe_eq, hv, show M j = adjust hs a (L j) from rfl, adjust_limit, add_assoc]
    rw [ho]
    exact add_mem ((adjoin K (Set.range o)).algebraMap_mem _) (subset_adjoin K _ ⟨j,rfl⟩)
  have hhr := fun i => hle (hr i)
  have hhx := hle hx
  refine ⟨interior_rank M R (basis_span A P _ _ hn hz hc hhr hhx), ?_⟩
  obtain ⟨w, hw, he⟩ := eliminate A P _ _ hn (fun j => coeff_zero_poly _) hz hc hhr hhx
  have hl := extract_slots hs M w he (fun i => hw (.inl i))
  let b := fun j => algebraMap K ℂ (w j)
  let t := algebraMap K ℂ (a * ((ratio s)⁻¹ : ℚ))
  refine ⟨fun j => b j / 4, -((∑ j, b j) * t) / 4, fun u => ?_, fun u => ?_⟩
  · have h : ∑ j, b j * pair (M j) u = 4 * u (betaSlot hs) := by
      rw [pair_sum w M u]
      simp [pair, hl, apply_ite (algebraMap K ℂ), ite_mul]
      exact Or.inl (map_ofNat (algebraMap K ℂ) 4)
    simp only [M, adjust_pair, mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul] at h
    simp only [div_mul_eq_mul_div, ← sum_div]
    change (∑ j, b j * pair (L j) u) + (∑ j, b j) * t * u (harmSlot hs) = _ at h
    rw [eq_sub_of_add_eq h]
    ring
  · have hh : ∀ i, ∑ j, w j * R j i = 0 := fun i => hw (.inr i)
    simp only [div_mul_eq_mul_div, ← sum_div]
    rw [pair_sum w R u]
    simp [pair, hh]

end OddZeta.V3.Quotient.EulerWindow

#lint+ docBlameThm
