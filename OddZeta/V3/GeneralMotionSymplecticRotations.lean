module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticGrade
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # Commutativity of split rotation grades · v3.0.0

A deck transformation family with separated joint eigencharacters
has a commuting centralizer. We use this on each Fermat summand after
the rotations become defined. No assertion is made about the original
group before restriction.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open Compact (Tangent Joint Perfect)
open GeneralMotion (Regular PolynomialMap)

variable {K A G : Type} [Field K] [Ring A] [Algebra K A] [Group G]
    {σ : G →* A}

namespace Rotations

variable {I J V : Type} [AddCommGroup V] [Module K V]

/-- The ith coordinate of a diagonal operator. -/
theorem coordinate (b : Basis I K V) {D : End K V} {d : I → K}
    (hd : ∀ i, D (b i) = d i • b i) (i : I) (x : V) :
    b.coord i (D x) = d i * b.coord i x := by
  classical
  have he : (b.coord i).comp D = d i • b.coord i := by
    apply b.ext
    intro j
    rw [LinearMap.comp_apply,hd,map_smul,LinearMap.smul_apply]
    change d j * b.repr (b j) i = d i * b.repr (b j) i
    by_cases hj : j = i
    · rw [hj]
    · rw [b.repr_self,Finsupp.single_apply,ite_eq_right hj,mul_zero,mul_zero]
  exact DFunLike.congr_fun he x

/-- Commuting with each rotation forces preservation of every joint
eigenline, as long as the tuples of eigenvalues are distinct. -/
theorem diagonal (b : Basis I K V) {D : J → End K V} {d : I → J → K}
    (hd : ∀ j i, D j (b i) = d i j • b i) (sep : Function.Injective d)
    {L : End K V} (hL : ∀ j, Commute (D j) L) (i : I) :
    L (b i) = b.coord i (L (b i)) • b i := by
  classical
  apply b.repr.injective
  ext k
  rw [map_smul,b.repr_self,Finsupp.smul_apply,Finsupp.single_apply]
  by_cases hk : i = k
  · rw [ite_eq_left hk,← hk,smul_eq_mul,mul_one]
    rfl
  · rw [ite_eq_right hk,smul_zero]
    change b.coord k (L (b i)) = 0
    by_contra hn
    apply hk
    apply sep
    funext j
    have he : (D j) (L (b i)) = L (D j (b i)) :=
      DFunLike.congr_fun (hL j).eq (b i)
    have hc := congrArg (b.coord k) he
    rw [coordinate b (d := fun l => d l j) (hd j),hd,map_smul,map_smul,
      smul_eq_mul] at hc
    exact (mul_right_cancel₀ hn hc).symm

/-- Two actions centralizing the same separated family commute. -/
theorem commute (b : Basis I K V) {D : J → End K V} {d : I → J → K}
    (hd : ∀ j i, D j (b i) = d i j • b i) (sep : Function.Injective d)
    {L M : End K V} (hL : ∀ j, Commute (D j) L) (hM : ∀ j, Commute (D j) M) :
    Commute L M := by
  apply b.ext
  intro i
  obtain ⟨a,ha⟩ : ∃ a : K, L (b i) = a • b i := ⟨_,diagonal b hd sep hL i⟩
  obtain ⟨c,hc⟩ : ∃ c : K, M (b i) = c • b i := ⟨_,diagonal b hd sep hM i⟩
  rw [mul_apply_eq_comp,mul_apply_eq_comp,ha,hc,map_smul,map_smul,ha,hc,smul_comm]

/-- Distinct exponent tuples at a common level give distinct joint
eigencharacters. Two coordinates suffice for the Fermat rotations. -/
theorem exponents {q : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ q)
    {a : I → J → Fin q} (ha : Function.Injective a) :
    Function.Injective (fun i j => ζ ^ (a i j).val) := by
  intro i k h
  apply ha
  funext j
  exact Fin.ext (hζ.pow_inj (a i j).isLt (a k j).isLt (congrFun h j))

end Rotations
end OddZeta.V3.Symplectic

#lint+ docBlameThm
