module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticCast
public import OddZeta.V3.GeneralMotionSymplecticSeparation
public import OddZeta.V3.PeriodCyclic

/-! # The joint cyclicity of old and compact rows · v3.0.0

Apply the old-identity group test after a right translation.
Each coefficient over an old value is detected by the scaled
compact row. The old cyclicity test then finishes the argument.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open GeneralMotion (Regular PolynomialMap)
open Period (Cyclic)

variable {Γ K A B V : Type} [Group Γ] [Field K] [Ring A] [Algebra K A]
    [AddCommGroup V] [Module K V]
    {H : Subgroup Γ} {σ : H →* A} {ρ : H →* End K V} {r : Γ → B → K}

/-- The old row in regular coordinates of the specified representation,
on the indicated finite restriction. -/
def Read (H : Subgroup Γ) (σ : H →* A) (r : Γ → B → K) : Prop :=
  ∀ b, ∃ f : A → K, Regular f ∧ ∀ g : H, r g.val b = f (σ g)

variable {D V₀ C : Type} [Fintype D] [AddCommGroup V₀] [Module ℚ V₀]
    {degree : D → ℕ} {R : Words ℚ V₀ degree} {S₀ : Set (End ℚ V₀)}
    {S : Set (End K V)} {W : Words K V degree} {u : Γ → C → K}
    (E : Frame R S₀ C)

/-- A regular old coordinate and a reduced compact column form a
regular function of the original pair of matrices. -/
theorem Frame.regular_pair (W : Words K V degree) {f : A → K} (hf : Regular f) (i : C) :
    Regular (fun z : A × End K V => f z.1 * E.reduced W z.2 i) :=
  ((PolynomialMap.linear (LinearMap.fst K A (End K V))).pull hf).mul
    ((PolynomialMap.linear (LinearMap.snd K A (End K V))).pull (E.reduced_regular W i))

/-- The product of an old row and the compact quotient row is cyclic
on the same subgroup. No solvability condition is imposed on the old action. -/
theorem Frame.joint_cyclic [Fintype B] [Fintype C] [CharZero K]
    (sep : Separation σ ρ S) (inc : Contains R S₀ W S) (old : Cyclic H r)
    (hr : Read H σ r) (hu : ∀ g : H, u g.val = E.reduced W (ρ g)) :
    Cyclic H (fun g (j : B × C) => r g j.1 * u g j.2) := by
  choose f hf he using hr
  rw [Cyclic,Period.total_iff]
  intro d hd j
  let F (z : A × End K V) := ∑ i, d i * (f i.1 z.1 * E.reduced W z.2 i.2)
  have hF : Regular F := Regular.sum Finset.univ
    (fun i (z : A × End K V) => d i * (f i.1 z.1 * E.reduced W z.2 i.2))
    (fun i _ => (Regular.const _).mul (E.regular_pair W (hf i.1) i.2))
  have hz (g : H) : F (σ g,ρ g) = 0 := by
    simpa only [F,he,hu] using hd g
  apply (Period.total_iff _).mp old (fun b => d (b,j.2)) _ j.1
  intro g
  obtain ⟨a,ha,ht⟩ := sep.translate hF hz g
  apply (Period.total_iff _).mp (E.scaled_total W inc sep.negative ha)
    (fun i => ∑ b, d (b,i) * r g.val b) _ j.2
  intro s
  have h := ht s.val s.property
  dsimp only [F] at h
  rw [Fintype.sum_prod_type,Finset.sum_comm] at h
  simpa only [Finset.sum_mul,mul_assoc,he] using h
end OddZeta.V3.Symplectic

#lint+ docBlameThm
