module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreDescent
public import OddZeta.V3.LegendrePoles
public import OddZeta.V3.LegendreIntegral
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreExplicit · v3.0.0

An infinite supply of explicit points for every odd prime. The
finite-extension and rational-rank statements use no geometric
comparison hypotheses or external local torsion theorems.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre

variable {p q l : ℕ}


open scoped Classical
open TensorProduct

/-- A fixed infinite choice of the required congruence primes. -/
def sequence (hp : 1 < p) : ℕ → ℕ := (sparse_exists hp).choose

/-- Every chosen sequence has the full sparse prime conditions. -/
theorem sequence_sparse (hp : 1 < p) : Sparse p (sequence hp) :=
  (sparse_exists hp).choose_spec.1

/-- The extra congruence used in the unconditional doubling argument. -/
theorem sequence_mod (hp : 1 < p) (i : ℕ) : sequence hp i ≡ 1 [MOD p-1] :=
  (sparse_exists hp).choose_spec.2 i

/-- All selected argument denominators exceed one. -/
theorem sequence_gt_one (hp : 1 < p) (i : ℕ) : 1 < sequence hp i :=
  ((sequence_sparse hp).prime i).one_lt

/-- The complex displacement P−Q at the selected argument. -/
def family (hp : 1 < p) (i : ℕ) : Points ℂ p :=
  positivePath hp (sequence_gt_one hp i)

/-- A single prime supplies infinitely many independent positive-sheet
points and infinitely many independent marked path displacements. -/
theorem infinite_family (hp : p.Prime) (hp' : 2 < p) :
    IndependentModTorsion (fun i => positivePoint hp.one_lt (sequence_gt_one hp.one_lt i)) ∧
      IndependentModTorsion (family hp.one_lt) := by
  have ho := hp.odd_of_ne_two (by omega)
  have H := sequence_sparse hp.one_lt
  exact ⟨H.positive_points hp.one_lt ho (sequence_mod _),
    H.positive_paths hp.one_lt ho (sequence_mod _)⟩

/-- Each injectively indexed finite family of marked endpoints has the
asserted rational rank, computed inside the rationalized complex point group. -/
theorem family_rank (hp : p.Prime) (hp' : 2 < p)
    {J : Type} [Fintype J] (f : J → ℕ) (hf : Function.Injective f) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range
      (fun j => (1:ℚ) ⊗ₜ[ℤ] family hp.one_lt (f j)))) = Fintype.card J :=
  (infinite_family hp hp').2.finrank f hf

/-- On any finite collection of curves, choose any finite sublists of
each infinite sequence. A single finite field contains all required data.
On every larger field the marked points remain integrally independent,
exactly as required for the Mordell–Weil input of the Kummer argument. -/
theorem simultaneous {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    {p : I → ℕ} (hp : ∀ i, (p i).Prime) (hp' : ∀ i, 2 < p i)
    (f : ∀ i, J i → ℕ) (hf : ∀ i, Function.Injective (f i)) :
    ∃ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F ∧
      ∀ E : IntermediateField ℚ ℂ, F ≤ E →
      ∃ hv : ∀ i j, (ordinate (p i) (sequence (hp i).one_lt (f i j)):ℂ) ∈ E,
      ∀ i, LinearIndependent ℤ (fun j =>
        pathIn (hp i).one_lt (sequence_gt_one (hp i).one_lt (f i j)) (hv i j)) := by
  let l : ∀ i, J i → ℕ := fun i j => sequence (hp i).one_lt (f i j)
  refine ⟨fieldOf p l,fieldOf_finite (fun i => (hp i).one_lt)
    (fun i j => sequence_gt_one _ _),?_⟩
  intro E hE
  refine ⟨fieldOf_mem hE,?_⟩
  intro i
  exact (sequence_sparse (hp i).one_lt).independent_in (hp i).one_lt
    ((hp i).odd_of_ne_two (hp' i).ne') (sequence_mod _) (hf i) _


end OddZeta.V3.Legendre

#lint+ docBlameThm
