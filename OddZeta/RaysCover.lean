module

import Batteries.Tactic.Lint
public import OddZeta.RaysHit
public import OddZeta.GraphSieveFaces
public import OddZeta.GraphSieveScale
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysCover · v0.3.1

Quantitative covering of the rectangular divisibility lattice.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Filter Finset Curve Topology


open Asym Real


variable {ι : Type} {α h : ι → ℝ} {D W L : ℕ} {P : ι → ℕ} {a X u : ℝ}

/-- Every translate of the linearized box contains a point on the
coordinatewise divisibility lattice. -/
def Covers (α : ι → ℝ) (D : ℕ) (P : ι → ℕ) (L : ℕ) (r : Option ι → ℝ) : Prop :=
  ∀ b : Option ι → ℝ, ∃ z : Option ι → ℤ, dividesRow D P z ∧
    ∀ l, |linear α z l - b l| ≤ r l / L

variable [Fintype ι]

/-- A uniform translate of the orbit controls every target in the
homothetic sublattice with common step W. -/
theorem FiniteType.common_step (hf : FiniteType α a) (ha : 0 ≤ a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ W : ℕ, 0 < W → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ b : Option ι → ℝ, ∃ z : Option ι → ℤ, (∀ l, (W:ℤ) ∣ z l) ∧
        |linear α z none - b none| ≤ C*W*(δ⁻¹)^a ∧
        ∀ i, |linear α z (some i) - b (some i)| ≤ W*δ := by
  obtain ⟨B,hB,h⟩ := hf.translated ha
  refine ⟨B+1,by linarith,fun W hW δ hδ hu b => ?_⟩
  let x := b none / W
  let v := round x
  let β := fun i => α i * v - b (some i) / W
  obtain ⟨t,ht,h₁⟩ := h δ hδ hu β
  let f := fun i => (t:ℝ)*α i + β i
  let z := fun l : Option ι => (W:ℤ) * l.elim (t+v) (fun i => round (f i))
  refine ⟨z,fun _ => dvd_mul_right _ _,?_,fun i => ?_⟩
  · have h₂ : |(v:ℝ)-x| ≤ 1/2 := by rw [abs_sub_comm]; exact abs_sub_round _
    have h₃ := Real.one_le_rpow ((one_le_inv₀ hδ).mpr hu) ha
    have he : linear α z none - b none = W * ((t:ℝ) + ((v:ℝ)-x)) := by
      simp only [linear,z,Option.elim_none,Int.cast_mul,Int.cast_natCast,Int.cast_add,x]
      field_simp
      ring
    rw [he,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) W)]
    calc
      _ ≤ W * (B*(δ⁻¹)^a+(δ⁻¹)^a) := mul_le_mul_of_nonneg_left
        ((abs_add_le _ _).trans (add_le_add ht (h₂.trans (by linarith)))) (Nat.cast_nonneg _)
      _ = _ := by ring
  · have he : linear α z (some i) - b (some i) = W * (f i - round (f i)) := by
      simp only [linear,z,Option.elim_some,Option.elim_none,Int.cast_mul,Int.cast_natCast,
        Int.cast_add,f,β]
      field_simp
      ring
    rw [he,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) W)]
    exact mul_le_mul_of_nonneg_left (h₁ i).le (Nat.cast_nonneg _)

/-- Covering by small shifts on every rectangular lattice with common
multiple W. The inequality on L is exactly the finite-type scale. -/
theorem FiniteType.cover (hf : FiniteType α a) (ha : 0 ≤ a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {W L D : ℕ} {P : ι → ℕ} {X u : ℝ} {h : ι → ℝ},
      0 < W → 0 < L → D ∣ W → (∀ i, P i ∣ W) → 0 < u → u ≤ 1 → (∀ i, u ≤ h i) →
      C*((W:ℝ)*L)^(a+1) ≤ X*u^a → Covers α D P L (widths X h) := by
  obtain ⟨C,hC,hstep⟩ := hf.common_step ha
  refine ⟨C,hC,?_⟩
  intro W L D P X u h hW hL hd hp hu hu' hh hx b
  let δ := u / ((W:ℝ)*L)
  have hg : δ ≤ 1 := (div_le_one (by positivity)).mpr
    (hu'.trans (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hW) (Nat.one_le_cast.mpr hL)))
  obtain ⟨z,hz,h₁,h₂⟩ := hstep W hW δ (by unfold δ; positivity) hg b
  refine ⟨z,fun l => dvd_trans ?_ (hz l),?_⟩
  · apply Int.natCast_dvd_natCast.mpr
    cases l with
    | none => exact hd
    | some i => exact hp i
  rintro (_|i)
  · apply h₁.trans
    change C*W*(δ⁻¹)^a ≤ X / (L:ℝ)
    rw [le_div_iff₀ (by positivity : 0 < (L:ℝ))]
    unfold δ
    rw [inv_div,Real.div_rpow (by positivity) hu.le]
    rw [Real.rpow_add_one (by positivity : (W:ℝ)*L ≠ 0)] at hx
    calc
      _ = C * (((W:ℝ)*L)^a * ((W:ℝ)*L)) / u^a := by ring
      _ ≤ X := (div_le_iff₀ (by positivity)).mpr hx
  · apply (h₂ i).trans
    change (W:ℝ) * δ ≤ h i / L
    rw [show (W:ℝ) * δ = u / L by unfold δ; field_simp]
    exact div_le_div_of_nonneg_right (hh i) (Nat.cast_nonneg _)

end OddZeta.GraphSieve
end

#lint+ docBlameThm
