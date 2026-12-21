module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticSlides
public import OddZeta.V3.CompactSeparation

/-! # Rational compact points and all similitude loci · v3.0.0

Use generation by transvections only after interpolation on the
rational directions and parameters. Scalar normalization then
extends the result to any chosen locus of similitudes.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open Compact (Sp slide Perfect)
open GeneralMotion (Regular PolynomialMap)

variable {K V V₀ : Type} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [AddCommGroup V₀] [Module ℚ V₀]
    {P₀ : Form ℚ V₀} {P : Form K V}

/-- Negating a symplectic endomorphism leaves its multiplier unchanged. -/
theorem sp_negative {F X : Type} [Field F] [AddCommGroup X] [Module F X]
    (B : Form F X) (m : End F X) (h : m ∈ Sp B) : -m ∈ Sp B := by
  intro x y
  rw [LinearMap.neg_apply,LinearMap.neg_apply,map_neg,map_neg,LinearMap.neg_apply,neg_neg,h]

namespace RationalMark

variable (M : RationalMark P₀ P)

/-- The polynomial closure of the marked rational symplectic points. -/
def Closure (m : End K V) : Prop :=
  ∀ f : End K V → K, Regular f → (∀ q ∈ Sp P₀, f (M.op q) = 0) → f m = 0

/-- The closure is stable under left multiplication by arbitrary slides. -/
theorem step [FiniteDimensional K V] (x : V) (a : K) (n : End K V) (hn : M.Closure n) :
    M.Closure (slide P x a * n) := by
  intro f hf hz
  let L := LinearMap.mul K (End K V) (slide P x a)
  apply hn _ ((PolynomialMap.linear L).pull hf)
  intro m hm
  let R := (LinearMap.mul K (End K V)).flip (M.op m)
  apply M.slide_dense ((PolynomialMap.linear R).pull hf) _ x a
  intro v b
  change f (M.op (slide P₀ v b) * M.op m) = 0
  rw [← M.mul]
  exact hz _ (Compact.sp_mul (Compact.slide_mem P₀ v b) hm)

/-- Every symplectic matrix is detected by the marked rational points. -/
theorem dense [FiniteDimensional K V] (nd : Perfect P) (m : End K V) (hm : m ∈ Sp P) :
    M.Closure m := by
  apply Compact.generated M.step nd _ hm
  intro f _ hz
  rw [← M.one]
  exact hz _ (fun _ _ => rfl)

variable {D : Type} [Fintype D] {degree : D → ℕ} {R : Words ℚ V₀ degree}
    {W : Words K V degree} {Ω : Set (End K V)}

omit [CharZero K] in
/-- The arithmetic compact group contains all pointed rational evaluations. -/
theorem contains (he : ∀ q ∈ Sp P₀, ∀ d, W.padded d (M.op q) = (R.padded d q : K)) :
    Contains R (Sp P₀) W (Sp P) :=
  fun q hq => ⟨M.op q,M.isometry hq,he q hq⟩

/-- Scalar multiples of the marked rational matrices test any chosen
locus of nondegenerate similitudes, including a fixed-multiplier big cell. -/
def spread [FiniteDimensional K V] [IsAlgClosed K] (nd : Perfect P)
    (he : ∀ q ∈ Sp P₀, ∀ d, W.padded d (M.op q) = (R.padded d q : K))
    (sim : ∀ m ∈ Ω, ∃ c : Kˣ, ∀ u v, P.ψ (m u) (m v) = (c : K) * P.ψ u v) :
    Spread R (Sp P₀) W Ω where
  negative := sp_negative P₀
  mark s := M.op s.val
  agrees s := he _ s.property
  dense f hf hz m hm := by
    obtain ⟨c,hc⟩ := sim m hm
    obtain ⟨a,ha,hs⟩ := Compact.normalized c hc
    let L := a⁻¹ • (LinearMap.id (R := K) (M := End K V))
    have ht := M.dense nd _ hs _ ((PolynomialMap.linear L).pull hf)
      (fun q hq => hz ⟨q,hq⟩ a⁻¹)
    change f (a⁻¹ • (a • m)) = 0 at ht
    rwa [inv_smul_smul₀ ha] at ht

end RationalMark
end OddZeta.V3.Symplectic

#lint+ docBlameThm
