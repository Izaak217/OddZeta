module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticShift
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Automatic compact translation from separating entries · v3.0.0

Every linear coordinate after right translation is a linear
combination of the chosen entries. For a symplectic similitude
the normalized quadratic expression has the required product rule.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open scoped Classical
open Period (Powers moments)

variable {K U : Type} [Field K] [Fintype U] {N : ℕ}

variable {V : Type} [AddCommGroup V] [Module K V]

/-- Separating entries read every linear functional of the matrix. -/
theorem entry_span (entry : U → End K V →ₗ[K] K)
    (sep : ∀ m, (∀ i, entry i m = 0) → m = 0) (L : End K V →ₗ[K] K) :
    ∃ c : U → K, ∀ m, L m = ∑ i, c i * entry i m := by
  have h : L ∈ Submodule.span K (Set.range entry) := by
    apply mem_span_of_iInf_ker_le_ker
    intro m hm
    have he : m = 0 := sep m (fun i => ((Submodule.mem_iInf _).mp hm) i)
    rw [he]
    exact Submodule.zero_mem _
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp h
  refine ⟨c,fun m => ?_⟩
  rw [← hc]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

/-- Compact translations are linear substitutions whenever the chosen
matrix entries separate all matrices. -/
theorem right_entries (entry : U → End K V →ₗ[K] K)
    (sep : ∀ m, (∀ i, entry i m = 0) → m = 0) (g : End K V) :
    ∃ c : U → U → K, ∀ m i, entry i (m*g) = ∑ j, c i j * entry j m := by
  let L := (LinearMap.mul K (End K V)).flip g
  choose c hc using fun i => entry_span entry sep ((entry i).comp L)
  exact ⟨c,fun m i => hc i m⟩

/-- The multiplier of a right translate on a locus of similitudes. -/
theorem Form.multiplier_mul (P : Form K V) {x y : V} (h : P.ψ x y = 1)
    {m : End K V} {a : K} (hm : ∀ u v, P.ψ (m u) (m v) = a * P.ψ u v)
    (g : End K V) : P.multiplier x y (m * g) = P.multiplier x y m * P.multiplier x y g := by
  rw [P.multiplier_eq h hm]
  exact hm (g x) (g y)

/-- The full homogeneous marked row admits all required translations on
a similitude locus, using a single normalized pair in the multiplier. -/
theorem Form.words_shift [FiniteDimensional K V] (P : Form K V) {x y : V} (h : P.ψ x y = 1)
    (N : ℕ) (entry : U → End K V →ₗ[K] K)
    (sep : ∀ m, (∀ i, entry i m = 0) → m = 0) {Ω : Set (End K V)}
    (sim : ∀ m ∈ Ω, ∃ a : K, ∀ u v, P.ψ (m u) (m v) = a * P.ψ u v) (g : End K V) :
    (Words.monomials N entry (P.multiplier x y) (P.regular x y) (P.scale x y)).Shift Ω g := by
  obtain ⟨c,hc⟩ := right_entries entry sep g
  refine Words.monomials_shift N entry _ _ _ c (P.multiplier x y g) (fun m _ => hc m) ?_
  intro m hm
  obtain ⟨a,ha⟩ := sim m hm
  exact P.multiplier_mul h ha g
end OddZeta.V3.Symplectic

#lint+ docBlameThm
