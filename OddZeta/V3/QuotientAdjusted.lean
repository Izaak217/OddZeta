module

import Batteries.Tactic.Lint
public import OddZeta.V3.WindowRigidity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientAdjusted · v3.0.0

The exact harmonic coefficient is kept even in the finite origin
obstruction. Every joint kernel must annihilate the first beta slot.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window.Origins

open Polynomial Finset IntermediateField EulerWindow WindowField

variable {K I J ι : Type} [Field K] [CharZero K] [Algebra K ℂ]
variable {s b h : ℕ}

local notation "φ₀" => algebraMap K ℂ

/-- A joint kernel of the normalized circle and interior rows must kill
the first beta coordinate. The interior rows have no joint kernel. -/
theorem adjusted_kernel [Fintype J] [Fintype I] (hs : 1 < s)
    (L : J → Slots s → K) (R : J → I → K)
    (y : I → ℂ) (a : K) (d : J → K) (v : J → ℂ)
    (hv : ∀ j, v j = φ₀ (d j) + (φ₀ a * riemannZeta s +
      (pair (L j) (circleLimit s) + pair (R j) y)))
    (hn : Fintype.card J = Fintype.card (Fin s ⊕ I) + 1)
    {z : J → ℂ} (hz : AlgebraicIndependent K z)
    (hr : ∀ i, z i ∈ adjoin K (Set.range v)) (hx : (Real.pi : ℂ) ∈ adjoin K (Set.range v)) :
    (∀ u : I → ℂ, (∀ j, pair (R j) u = 0) → u = 0) ∧
    ∀ (u : Slots s → ℂ) (p : I → ℂ),
      (∀ j, pair (L j) u + φ₀ (a * ((ratio s)⁻¹ : ℚ)) * u (harmSlot hs) + pair (R j) p = 0) →
      u (betaSlot hs) = 0 := by
  let M := fun j => adjust hs a (L j)
  let A := fun j => affine (M j) (R j)
  let P := fun j => EulerWindow.poly (M j)
  let o := observe A P (Real.pi : ℂ) (numbers s y)
  have hle : adjoin K (Set.range v) ≤ adjoin K (Set.range o) := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨j,rfl⟩
    have ho : v j = φ₀ (d j) + o j := by
      dsimp only [o, A, P]
      rw [observe_eq, hv, show M j = adjust hs a (L j) from rfl, adjust_limit, add_assoc]
    rw [ho]
    exact add_mem ((adjoin K (Set.range o)).algebraMap_mem _) (subset_adjoin K _ ⟨j,rfl⟩)
  have hhr := fun i => hle (hr i)
  have hhx := hle hx
  refine ⟨interior_rank M R (basis_span A P _ _ hn hz rfl hhr hhx), ?_⟩
  obtain ⟨w, hw, he⟩ := eliminate A P _ _ hn (fun _ => coeff_zero_poly _) hz rfl hhr hhx
  have hl := extract_slots hs M w he (fun i => hw (.inl i))
  intro u p hu
  have hzero : ∑ j, φ₀ (w j) * (pair (M j) u + pair (R j) p) = 0 := by
    apply sum_eq_zero
    intro j _
    rw [show M j = adjust hs a (L j) from rfl, adjust_pair, hu j, mul_zero]
  have h₁ : ∑ j, φ₀ (w j) * pair (M j) u = 4 * u (betaSlot hs) := by
    rw [pair_sum w M u]
    simp [pair, hl, apply_ite (algebraMap K ℂ), ite_mul]
    exact Or.inl (map_ofNat (algebraMap K ℂ) 4)
  have h₂ : ∑ j, φ₀ (w j) * pair (R j) p = 0 := by
    have hi (i : I) : ∑ j, w j * R j i = 0 := hw (.inr i)
    rw [pair_sum w R p]
    simp [pair, hi]
  simp only [mul_add, sum_add_distrib, h₁, h₂, add_zero] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (by norm_num)

/-- A test at a single origin, retaining both the direct and interior terms. -/
def Required (H U T : ℂ[X]) (γ : ℂ) (s n b h : ℕ) : Prop :=
  (∀ Q : ℂ[X], (∀ j : Fin n, residual H (T*Q) (b + j.val*h) = 0) → H ∣ Q) ∧
  ∀ P Q : ℂ[X], (∀ j : Fin n,
    residual (circle ℂ s) (U*P) (b + j.val*h) + γ * moment 2 1 0 (-1) P +
    residual H (T*Q) (b + j.val*h) = 0) → moment 2 0 (s-1) (-1) P = 0

variable {S : Finset ι} {r d : ι → ℕ} {x : ι → K}

/-- Rational recovery at length R forces the adjusted kernel test. -/
theorem required_of_optimal (hr : ∀ i ∈ S, 0 < r i) (hx : ∀ i ∈ S, x i ≠ 0)
    (hsep : Separated S r x 1) (hd : ∀ i ∈ S, d i ≤ s)
    (hdisk : ∀ i ∈ S, ‖φ₀ (x i)‖ < 1) (hs : 1 < s)
    {B U T : K[X]} (he : B = grid S r d x * U + circle K s * T)
    {A : K[X]} (hopt : (b,h) ∈ optimal s S r d x A B) :
    Required (grid S r d (φ₀ ∘ x)) (U.map φ₀) (T.map φ₀)
      (φ₀ (A.eval 1 * ((ratio s)⁻¹ : ℚ))) s (Width s S r d) b h := by
  obtain ⟨_,v,z,hv,hz,hzv,hp⟩ := hopt
  have hx' (i) (hi : i ∈ S) : (φ₀ ∘ x) i ≠ 0 :=
    (map_ne_zero_iff φ₀ (algebraMap K ℂ).injective).mpr (hx i hi)
  let k := fun j : Fin (Width s S r d) => b + j.val * h
  choose L R hl hg ht using fun j => prefix_measure hr hx hsep hd hdisk hs he A (k j)
  have hm := fun j => tendsto_nhds_unique (hv j) (ht j)
  obtain ⟨h₁,h₂⟩ := adjusted_kernel hs L R (gridLimit S r d (φ₀ ∘ x) s)
    (A.eval 1) (fun j => knownPrefix (circle K s * grid S r d x) A B s (k j))
    v hm (by simp only [Width, Fintype.card_sum, Fintype.card_fin, interior_card]) hz hzv hp
  constructor
  · intro Q hQ
    apply (grid_vector_zero hr hx' (sep_embed hsep) d Q).mp
    apply h₁
    intro j
    rw [← hg j]
    exact hQ j
  intro P Q hu
  apply h₂ (orbitVector 2 s (-1) P) (gridVector S r d (φ₀ ∘ x) Q)
  intro j
  rw [← hl j, ← hg j]
  exact hu j


end OddZeta.V3.Quotient.Window.Origins

#lint+ docBlameThm
