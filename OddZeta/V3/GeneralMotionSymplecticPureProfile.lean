module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticTriangularFlag

/-! # Solvable profiles for triangular and commuting coefficients · v3.0.0

A triangular coefficient row needs only cyclicity. A commuting
coefficient representation need not split over the coefficient field.
Both provide profiles with no smaller compact factors.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open Compact (Perfect)
open GeneralMotion (Regular PolynomialMap)
open scoped Classical

variable {Γ K B : Type} [Group Γ] [Field K] {H : Subgroup Γ}
    {r : Γ → B → K} {h g : ℕ}

namespace Triangular

variable [Fintype B] [LinearOrder B] {d : B → Γ → K}

/-- The original triangular presentation gives an old profile at any genus. -/
def profile (T : CM.Flag r d) (cy : Period.Cyclic H r) (g : ℕ) : Profile g H r where
  A := End K (B → K)
  raw := action T cy
  read := read T cy
  L := Empty
  blocks := Empty.elim
  U := B → K
  act := AlgHom.id K _
  flag :=
    { faithful := fun _ _ h => h
      depth := Fintype.card B
      level := step K B
      first := first
      last := last
      down := down
      stable := fun s _ _ hx => stable T s.val hx
      grade := fun n => .inl (abelian T cy n) }

end Triangular

namespace Profile

variable {A : Type} [Ring A] [Algebra K A] [FiniteDimensional K A] {σ : H →* A}

/-- A commuting arithmetic algebra of matrices has one abelian
step even if the coefficient algebra is not itself commutative. -/
def commuting (hr : Read H σ r) (hc : ∀ s t, Commute (σ s) (σ t)) (g : ℕ) :
    Profile g H r where
  A := A
  raw := σ
  read := hr
  L := Empty
  blocks := Empty.elim
  U := A
  act := Algebra.lmul K A
  flag :=
    { faithful := by
        intro a b h
        have he : a*1 = b*1 := DFunLike.congr_fun h 1
        simpa only [mul_one] using he
      depth := 1
      level := fun n => if n = 0 then ⊤ else ⊥
      first := rfl
      last := rfl
      down := by
        intro i j h
        dsimp only
        by_cases hi : i = 0
        · rw [ite_eq_left hi]; exact le_top
        · rw [ite_eq_right (show j ≠ 0 by omega)]
          exact bot_le
      stable := by
        intro s n x hx
        cases n with
        | zero => exact Submodule.mem_top
        | succ n =>
          change x = 0 at hx
          rw [hx,map_zero]
          exact Submodule.zero_mem _
      grade := by
        intro j
        left
        intro s t x _
        rw [(hc s t).eq,sub_self,map_zero,LinearMap.zero_apply]
        exact Submodule.zero_mem _ }

variable {C : Type} {u : Γ → C → K}

/-- Products of regular coefficient rows retain the direct sum of
their original arithmetic realizations. -/
def tensor (X : Profile g H r) (Y : Profile g H u) :
    Profile g H (fun t (j : B × C) => r t j.1 * u t j.2) where
  A := X.A × Y.A
  raw := X.raw.prod Y.raw
  read j := by
    obtain ⟨f,hf,ef⟩ := X.read j.1
    obtain ⟨w,hw,ew⟩ := Y.read j.2
    exact ⟨_,((PolynomialMap.linear (LinearMap.fst K X.A Y.A)).pull hf).mul
      ((PolynomialMap.linear (LinearMap.snd K X.A Y.A)).pull hw),
      fun s => congrArg₂ (· * ·) (ef s) (ew s)⟩
  L := X.L ⊕ Y.L
  blocks := productBlocks X.blocks Y.blocks le_rfl
  U := X.U × Y.U
  act := productAction X.act Y.act
  flag := X.flag.productFlag le_rfl Y.flag

end Profile
end OddZeta.V3.Symplectic

#lint+ docBlameThm
