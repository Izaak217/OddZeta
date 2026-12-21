module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaToricShift
public import OddZeta.V3.CMCyclic



/-! # Frobenius valuation profiles for the synchronized Fermat row · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GammaToric


open Finset GammaWeight
open scoped Classical
variable {N : ℕ} [NeZero N] {I : Type}

open CM Period
variable {Γ K B : Type} [Group Γ] [Field K]
  {H : Subgroup Γ} {d : I → Num N → ℤ} {M : ℤ}
  {χ : I × (ZMod N)ˣ → Γ → K} {diag : B → Γ → K}

/-- The evaluation data at a split prime. The functions need only be
defined on the eigenvalues in the coefficient field. Each Tate shift
is constant across conjugate primes. -/
structure Profile (H : Subgroup Γ) (d : I → Num N → ℤ) (M : ℤ)
    (χ : I × (ZMod N)ˣ → Γ → K) (diag : B → Γ → K) where
  /-- A geometric Frobenius or a power of it. -/
  g : Γ
  /-- The witness is in the actual finite-index subgroup. -/
  mem : g ∈ H
  /-- Common multiplication of valuations on taking a power. -/
  power : ℤ
  /-- The power is nonzero. -/
  live : power ≠ 0
  /-- Auxiliary functions evaluating valuations on the algebraic spectrum. -/
  ord : (ZMod N)ˣ → K → ℤ
  /-- The old graded Tate weights. -/
  twists : B → ℤ
  /-- Componentwise valuations before odd projection. -/
  value : ∀ (x : I × (ZMod N)ˣ) b v, ord v (χ x g * diag b g) =
    power * (valuation (fun j => M + d x.1 j) (x.2 * v) + twists b)

omit [NeZero N] in
/-- Twists disappear after subtracting two conjugate valuations.
This does not require a conjugation automorphism of a local field. -/

theorem Profile.delta (P : Profile H d M χ diag) (x : I × (ZMod N)ˣ) (b : B)
    (v : (ZMod N)ˣ) :
    P.ord v (χ x P.g * diag b P.g) - P.ord (-v) (χ x P.g * diag b P.g) =
    P.power * symbol (fun j => M + d x.1 j) (x.2 * v) := by
  rw [P.value,P.value,mul_neg,symbol,← mul_sub,add_sub_add_right_eq_sub]

/-- The split-prime formulas certify separation of the entire family
of conjugate blocks, including twists of non-semisimple coefficients. -/
theorem Profile.separate (P : Profile H d M χ diag) (h : 2 ≤ N)
    (hi : Function.Injective (fun i => symbol (d i)))
    (hp : 0 < M) (hm : ∀ i u, |symbol (d i) u| < M) :
    Separate H χ diag := by
  intro x y hxy b k
  refine ⟨P.g,P.mem,fun eq => hxy ?_⟩
  apply synchronized h d hi hp hm
  funext v
  apply mul_left_cancel₀ P.live
  change P.power * symbol _ (x.2 * v) = P.power * symbol _ (y.2 * v)
  rw [← P.delta x b,← P.delta y k,eq]

/-- Cyclicity over the splitting field, for each finite extension
separately. -/
theorem Profile.cyclic [Fintype I] [Fintype B] [LinearOrder B]
    (P : Profile H d M χ diag) (h : 2 ≤ N)
    (hi : Function.Injective (fun i => symbol (d i)))
    (hp : 0 < M) (hm : ∀ i u, |symbol (d i) u| < M)
    {r : Γ → B → K} (flag : Flag r diag) (old : Cyclic H r)
    (mult : ∀ i g a, χ i (g*a) = χ i g * χ i a)
    (nz : ∀ i g, χ i g ≠ 0) :
    Cyclic H (CM.row r χ) :=
  CM.cyclic flag old mult nz (P.separate h hi hp hm)

end OddZeta.V3.GammaToric

#lint+ docBlameThm
