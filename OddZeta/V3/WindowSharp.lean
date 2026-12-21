module

import Batteries.Tactic.Lint
public import OddZeta.V3.WindowMeasurement
public import OddZeta.V3.WindowExtraction
public import OddZeta.V3.QuotientLower

/-! # From rational recovery to two rigid finite tests · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.EulerWindow

open Polynomial Finset Filter Topology IntermediateField Obstruction

variable {K ι τ : Type} [Field K] [CharZero K] [Algebra K ℂ]
  {S : Finset ι} {r d : ι → ℕ} {x : ι → K} {s b h : ℕ}

local notation "φ₀" => algebraMap K ℂ

/-- Number of independent targets (one more than the last index). -/
abbrev Width (s : ℕ) (S : Finset ι) (r d : ι → ℕ) := s + (∑ i ∈ S, r i * d i) + 1

/-- The samples are the actual limits of the uncorrected quotient rows. -/
def Samples (s : ℕ) (S : Finset ι) (r d : ι → ℕ) (x : ι → K) (A B : K[X])
    (b h : ℕ) (v : Fin (Width s S r d) → ℂ) : Prop :=
  ∀ j, Tendsto (fun M => (samplePolynomial
    (circle ℂ s * grid S r d (φ₀ ∘ x)) (A.map φ₀) (B.map φ₀) s M).coeff
    (b + j.val * h)) atTop (𝓝 (v j))

omit [CharZero K] in
/-- Exterior injectivity preserves the orbit separation. -/
theorem sep_embed (hsep : Separated S r x 1) :
    Separated S r (φ₀ ∘ x) 1 := by
  intro i hi j hj hij he
  apply hsep i hi j hj hij
  apply (algebraMap K ℂ).injective
  simpa only [map_pow, Function.comp_apply] using he

/-- Smallest possible recovery implies detection and a pi-extracting row
identity. Both conclusions quantify over every complex polynomial. -/
theorem forces [Fintype τ] (hr : ∀ i ∈ S, 0 < r i) (hx : ∀ i ∈ S, x i ≠ 0)
    (hsep : Separated S r x 1) (hd : ∀ i ∈ S, d i ≤ s)
    (hdisk : ∀ i ∈ S, ‖φ₀ (x i)‖ < 1) (hs : 1 < s)
    {B U T : K[X]} (he : B = grid S r d x * U + circle K s * T)
    {A : K[X]} {v : Fin (Width s S r d) → ℂ} (hv : Samples s S r d x A B b h v)
    {z : τ → ℂ} (hz : AlgebraicIndependent K z)
    (hc : Fintype.card τ = Width s S r d)
    (hzv : ∀ i, z i ∈ adjoin K (Set.range v))
    (hp : (Real.pi : ℂ) ∈ adjoin K (Set.range v)) :
    let H := grid S r d (φ₀ ∘ x)
    Detects H (T.map φ₀) b h ∧
      Extracts H (U.map φ₀) (T.map φ₀) s (s + ∑ i ∈ S, r i * d i) b h := by
  intro H
  have hx' (i) (hi : i ∈ S) : (φ₀ ∘ x) i ≠ 0 :=
    (map_ne_zero_iff φ₀ (algebraMap K ℂ).injective).mpr (hx i hi)
  let k := fun j : Fin (Width s S r d) => b + j.val * h
  choose L R hl hg ht using fun j => prefix_measure hr hx hsep hd hdisk hs he A (k j)
  have hm := fun j => tendsto_nhds_unique (hv j) (ht j)
  obtain ⟨h1, w, c, hw, hw'⟩ := normalize hs L R (gridLimit S r d (φ₀ ∘ x) s)
    (A.eval 1) (fun j => knownPrefix (circle K s * grid S r d x) A B s (k j))
    v hm (by simp only [Width, Fintype.card_sum, Fintype.card_fin, interior_card]) hz (by rw [Fintype.card_fin]; exact hc) hzv hp
  constructor
  · intro P hP
    apply (grid_vector_zero hr hx' (sep_embed hsep) d P).mp
    apply h1
    intro j
    rw [← hg j]
    exact hP j.val
  · refine ⟨w,c, fun P => ?_, fun P => ?_⟩
    · refine Eq.trans (Finset.sum_congr rfl (fun j _ => congrArg (w j * ·) (hl j P))) ?_
      exact hw (orbitVector 2 s (-1) P)
    · refine Eq.trans (Finset.sum_congr rfl (fun j _ => congrArg (w j * ·) (hg j P))) ?_
      exact hw' (gridVector S r d (φ₀ ∘ x) P)

end OddZeta.V3.Quotient.EulerWindow

#lint+ docBlameThm
