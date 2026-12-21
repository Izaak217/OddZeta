module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEndsBlocks
public import OddZeta.V3.BetaEulerComplete
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEndsFamily · v3.0.0

The sparse-prime arguments, their arithmetic and geometric block
tests, and their compatibility with the analytic table.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta.Ends

variable {p q l d : ℕ} {A : Type*}


variable {I : Type} {q : I → ℕ} {J : I → Type} {L : (Σ i, J i) → ℕ}

/-- The arguments of the actual mixed-level table. -/
def arguments (L : (Σ i, J i) → ℕ) (i : I) (j : J i) : ℝ := arg (L ⟨i,j⟩)

/-- Every finite specification of odd levels and multiplicities has a
simultaneous choice with the optional congruences. -/
theorem family [Finite I] [∀ i, Finite (J i)] (hq : ∀ i, Odd (q i)) :
    ∃ L : (Σ i, J i) → ℕ, Spaced (fun i => q i.1) L ∧
      ∀ i j, L ⟨i,j⟩ ≡ 1 [MOD q i] := by
  obtain ⟨L,H,hl⟩ := finite_primes (fun u : Σ i, J i => q u.1) (fun u => hq u.1)
  exact ⟨L,H,fun i j => hl ⟨i,j⟩⟩

/-- The chosen arguments are distinct even before restricting to a level. -/
theorem distinct (H : Spaced (fun u : Σ i, J i => q u.1) L) :
    Function.Injective (fun u : Σ i, J i => arguments L u.1 u.2) :=
  arg_injective.comp H.inj

/-- Pairwise distinctness at each level. -/
theorem distinct_at (H : Spaced (fun u : Σ i, J i => q u.1) L) (i : I) :
    Function.Injective (arguments L i) := by
  intro j k h
  exact eq_of_heq (Sigma.mk.inj (distinct H (a₁ := ⟨i,j⟩) (a₂ := ⟨i,k⟩) h)).2

/-- The data verify all the input conditions of the analytic
reconstruction in the full table. -/
theorem ground (H : Spaced (fun u : Σ i, J i => q u.1) L)
    (hq : ∀ i, 3 ≤ q i) {B : IntermediateField ℚ ℂ} (hB : algebraicClosure ℚ ℂ ≤ B)
    (hlog : ∀ z : ℂ, z ∈ algebraicClosure ℚ ℂ → z ≠ 0 → Complex.log z ∈ B) :
    LevelMotion.Ground B q (arguments L) :=
  ⟨hq,fun i j => H.arg_mem ⟨i,j⟩,fun _ _ => arg_alg _,hB,hlog⟩


end OddZeta.V3.Beta.Ends

#lint+ docBlameThm
