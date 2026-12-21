module

import Batteries.Tactic.Lint
public import OddZeta.V3.PeriodBridge
public import OddZeta.V3.LegendrePrepared



/-! # The analytic Legendre family via the geometric row · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Period


open Legendre Elliptic

variable {I : Type} {J : I → Type} [∀ i, LinearOrder (J i)]

/-- The geometric labelling groups path columns by endpoint. The affine
polynomial labelling groups them by the kind of differential. -/
def pathOrder (J : I → Type) [∀ i, LinearOrder (J i)] : Slots J ≃ Affine J where
  toFun
    | ⟨i,j,.inl _⟩ => .inl ⟨i,j⟩
    | ⟨i,j,.inr (.inl _)⟩ => .inr (.inl ⟨i,j⟩)
    | ⟨i,j,.inr (.inr k)⟩ => .inr (.inr ⟨i,⟨(j,k.val),k.property⟩⟩)
  invFun
    | .inl ⟨i,j⟩ => ⟨i,j,.inl ()⟩
    | .inr (.inl ⟨i,j⟩) => ⟨i,j,.inr (.inl ())⟩
    | .inr (.inr ⟨i,⟨(j,k),h⟩⟩) => ⟨i,j,.inr (.inr ⟨k,h⟩)⟩
  left_inv := by
    rintro ⟨i,j, _|_|k⟩ <;> rfl
  right_inv := by
    rintro (⟨i,j⟩ | ⟨i,j⟩ | ⟨i,⟨⟨j,k⟩,h⟩⟩) <;> rfl

/-- The three retained compact coordinates are unchanged. -/
def fullOrder (J : I → Type) [∀ i, LinearOrder (J i)] : Label I (Slots J) ≃ Label I (Affine J) :=
  Equiv.sumCongr (.refl I) (Equiv.sumCongr (.refl I) (Equiv.sumCongr (.refl I) (pathOrder J)))

/-- The actual entries of the elliptic integrals in the affine order. -/
def pathValues (D : Samples J) : Affine J → ℂ := D.x ∘ (pathOrder J).symm

variable [Fintype I] [∀ i, Fintype (J i)] {B : IntermediateField ℚ ℂ}

/-- Relative algebraic independence for the analytic coordinates K, E,
K′, F, G and each retained third-kind integral. -/
theorem joint_legendre (D : Samples J) (hB : algebraicClosure ℚ ℂ ≤ B)
    (hT : 2*(Real.pi:ℂ)*Complex.I ∈ B)
    (data : ∀ N (d : Slice I (Affine J) N → B),
      Nonempty (GeometricTest D.M (pathValues D) N d)) :
    AlgebraicIndependent B D.numbers := by
  apply D.independent hB
  let : Infinite B := Infinite.of_injective (algebraMap ℚ B) (algebraMap ℚ B).injective
  let δ : B := ⟨_,Samples.delta_mem hT⟩
  have hi := independent D.M (pathValues D) (fun _ => δ) (fun i => D.det_M i)
    (joint_table D.M (pathValues D) data)
  have he : retained D.M D.x = retained D.M (pathValues D) ∘ fullOrder J := by
    funext a
    rcases a with i|i|i|j
    · rfl
    · rfl
    · rfl
    change D.x j = D.x ((pathOrder J).symm ((pathOrder J) j))
    rw [Equiv.symm_apply_apply]
  rw [he]
  exact hi.comp _ (fullOrder J).injective

end OddZeta.V3.Period

#lint+ docBlameThm
