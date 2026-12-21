module

import Batteries.Tactic.Lint
public import OddZeta.V3.PeriodFibre
public import OddZeta.V3.BetaMotionNumerical
public import OddZeta.V3.BetaMotionDensity



/-! # Relative beta monomials on every old arithmetic fibre · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Period


open Beta Finset
open scoped Classical
variable {Γ K I S : Type} [Group Γ] [Field K] [Algebra ℚ_[2] K] [CommGroup S]
    {q : I → ℕ} {J : I → Type} [∀ i, LinearOrder (J i)]
    {π : Γ →* S} {τ : Γ →* Kˣ} {P : ∀ i, Polarization K (q i)}
    {p : Γ → First K q J} {d : Γ → Dual K q J}
    {D : Arithmetic π τ P p} [Fintype I] [∀ i, Fintype (J i)] [CharZero K]
    {n : ℕ} {σ : Γ →* Matrix (Fin n) (Fin n) K}

/-- Fixing the pure matrix leaves a linear function of the mixed
matrix on the earlier tensor row. This is the ordinary matrix
presentation before taking the coefficient quotient. -/
structure ReadOld {B : Type} (π : Γ →* S) (σ : Γ →* Matrix (Fin n) (Fin n) K)
    (r : Γ → B → K) where
  /-- Coordinate linear forms. -/
  form : S → B → (Matrix (Fin n) (Fin n) K →ₗ[K] K)
  /-- Evaluation on every translate of the row. -/
  eval : ∀ g b, form (π g) b (σ g) = r g b

/-- Specialize arithmetic density to every mixed coefficient and
every marked column of a fixed total degree. -/
theorem beta_fibre {B : Type} [Fintype B] {r : Γ → B → K}
    (D : Arithmetic π τ P p) (hA : ∀ a, (D.A a).Independent)
    (L : PoleMarkings D d) (R : Relative D d)
    (U : Triangular.Old σ τ) (ht : ∀ g ∈ π.ker, τ g = 1)
    (C : ReadOld π σ r) (H : Subgroup Γ) (hh : H.index ≠ 0) (N : ℕ) :
    Fibre H r (fun g => readAffine (p g) (R.raw g)) N := by
  intro c hc g hg y
  let f := fun (s : S) (a : Matrix (Fin n) (Fin n) K) (x : First K q J) (z : Centre K q J) =>
    ∑ j, c j * (C.form s j.1 a * moments N (readAffine x z) j.2)
  have hf (s) : Test (f s) := by
    apply Test.sum univ (fun j a x z =>
      c j * (C.form s j.1 a * moments N (readAffine x z) j.2))
    intro j _
    exact (Test.const _).mul ((Test.old _).mul (Test.monomial univ (fun i => (j.2.val i).val)))
  have hz (u) (hu : u ∈ H) : f (π u) (σ u) (p u) (R.raw u) = 0 := by
    simpa only [f,C.eval] using hc u hu
  obtain ⟨x,z,hx⟩ := read_surjective y
  simpa only [f,C.eval,hx] using arithmetic_density D hA L R U ht H hh hf hz g hg x z

end OddZeta.V3.Period

#lint+ docBlameThm
