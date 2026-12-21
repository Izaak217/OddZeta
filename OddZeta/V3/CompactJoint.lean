module

import Batteries.Tactic.Lint
public import OddZeta.V3.CompactTransvection

import Mathlib.Tactic.NormNum

/-! # Separating one compact factor on the Lie algebra · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Compact

open Module Symplectic
variable {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
variable {L : Type} [AddCommGroup L] [Module K L]

/-- The inverse image of the new symplectic Lie algebra in the joint
Lie algebra. Surjectivity is needed only on rank-one tangents. -/
structure Joint (P : Form K V) (L : Type) [AddCommGroup L] [Module K L] where
  /-- Commutator in the joint algebra. -/
  bracket : L → L → L
  /-- Compact projection. -/
  pr : L →ₗ[K] End K V
  /-- Compatibility with commutators. -/
  preserves : ∀ x y, pr (bracket x y) = comm (pr x) (pr y)
  /-- The projection is infinitesimally symplectic. -/
  symp : ∀ x, Infinitesimal P (pr x)
  /-- The open projection supplies every transvection tangent. -/
  onto : ∀ v : V, ∃ x, pr x = T P v

namespace Joint
variable {P : Form K V} (D : Joint P L)

/-- The subspace is an ideal. -/
def Stable (S : Submodule K L) : Prop := ∀ x y, y ∈ S → D.bracket x y ∈ S

/-- Every rank-one tangent lifts inside a specified subspace. -/
def Total (S : Submodule K L) : Prop := ∀ v, T P v ∈ S.map D.pr

omit [CharZero K] in
/-- All directions lift before killing any old factors. -/
theorem total_top : D.Total ⊤ :=
  fun v => let ⟨x,hx⟩ := D.onto v; ⟨x,by simp,hx⟩

variable {D} {S : Submodule K L}

/-- A single nonzero diagonal value forces a tangent into the image. -/
theorem isolate (hs : D.Stable S) {A : End K V} (ha : A ∈ S.map D.pr)
    {v : V} (hv : P.ψ v (A v) ≠ 0) : T P v ∈ S.map D.pr := by
  obtain ⟨y,hy,rfl⟩ := ha
  obtain ⟨x,hx⟩ := D.onto v
  have hz : -(2:K) * P.ψ v (D.pr y v) ≠ 0 := mul_ne_zero (by norm_num) hv
  apply ((S.map D.pr).smul_mem_iff hz).mp
  refine ⟨_,hs x _ (hs x y hy),?_⟩
  rw [D.preserves,D.preserves,hx,double]

omit [CharZero K] in
/-- An intermediate direction outside two orthogonal hyperplanes. -/
theorem intermediate (nd : Perfect P) {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ z, P.ψ x z ≠ 0 ∧ P.ψ z y ≠ 0 := by
  obtain ⟨u,hu⟩ := not_forall.mp (mt (nd x) hx)
  obtain ⟨v,hv⟩ := not_forall.mp (mt (nd y) hy)
  have hh : P.ψ x u ≠ 0 := by rw [P.skew]; exact neg_ne_zero.mpr hu
  by_cases h : P.ψ u y = 0
  · by_cases k : P.ψ x v = 0
    · refine ⟨u+v,?_,?_⟩
      · rwa [map_add,k,add_zero]
      · rwa [map_add,LinearMap.add_apply,h,zero_add]
    · exact ⟨v,k,hv⟩
  · exact ⟨u,hh,h⟩

/-- The ideal alternative used to separate a new compact projection. -/
theorem lift (hs : D.Stable S) (nd : Perfect P) {x : L}
    (hx : x ∈ S) (hn : D.pr x ≠ 0) : D.Total S := by
  obtain ⟨v,hv⟩ := witness nd (D.symp x) hn
  have h : T P v ∈ S.map D.pr := isolate hs ⟨x,hx,rfl⟩ hv
  have hnz : v ≠ 0 := by intro e; simp [e] at hv
  intro y
  by_cases e : y = 0
  · have t : T P 0 = 0 := by ext; simp [T_apply]
    rw [e,t]
    exact Submodule.zero_mem _
  obtain ⟨z,hz,hzy⟩ := intermediate nd hnz e
  exact isolate hs (isolate hs h (across hz)) (across hzy)

end Joint

end OddZeta.V3.Compact

#lint+ docBlameThm
