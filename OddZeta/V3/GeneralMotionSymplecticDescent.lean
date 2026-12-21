module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticShift
public import OddZeta.V3.GeneralMotionSymplecticBaseChange

/-! # Descent of the matrix action to the reduced columns · v3.0.0

Each translated column is a combination of the original words.
The chosen representatives need not form a representation before
reduction. On the quotient they preserve the entire relation space.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open scoped Classical

variable {K D V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype D]
    {degree : D → ℕ} {W : Words K V degree} {Ω : Set (End K V)}
    {g : End K V}

namespace Words.Shift

variable (h : W.Shift Ω g)

/-- A choice of a linear transformation on the original columns. -/
def matrix : End K (D → K) :=
  ∑ d, (LinearMap.proj d : (D → K) →ₗ[K] K).smulRight (h d).choose

/-- Evaluation of a translated column agrees with the actual right translate. -/
theorem read (m : End K V) (hm : m ∈ Ω) (z : D → K) :
    W.value m (h.matrix z) = W.value (m * g) z := by
  rw [W.value_apply (m * g)]
  simp only [matrix,LinearMap.sum_apply,LinearMap.smulRight_apply,
    LinearMap.proj_apply,map_sum,map_smul,smul_eq_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [(h d).choose_spec m hm,mul_comm]

/-- The intersection of the evaluation kernels is stable under every
permitted right translation. -/
theorem stable (right : ∀ m ∈ Ω, m * g ∈ Ω) (z : D → K)
    (hz : z ∈ W.relations Ω) : h.matrix z ∈ W.relations Ω := by
  rw [W.mem_relations] at hz ⊢
  intro m hm
  rw [h.read m hm]
  exact hz _ (right m hm)

end Words.Shift

variable {V₀ C : Type} [AddCommGroup V₀] [Module ℚ V₀] [CharZero K] [Fintype C]
    {R : Words ℚ V₀ degree} {S₀ : Set (End ℚ V₀)} (E : Frame R S₀ C)

namespace Frame

/-- The projected transformation in the common rational quotient basis. -/
def action (h : W.Shift Ω g) : End K (C → K) :=
  (E.projectK K).comp (h.matrix.comp (E.liftK K))

/-- The reduced action intertwines the raw transformation and the
projection, including on arbitrary input columns. -/
theorem descend (ker : W.relations Ω = LinearMap.ker (E.projectK K))
    (h : W.Shift Ω g) (right : ∀ m ∈ Ω, m * g ∈ Ω) (z : D → K) :
    E.projectK K (h.matrix z) = E.action h (E.projectK K z) := by
  have hz := E.difference K z
  rw [← E.ker_projectK,← ker] at hz
  have he := h.stable right _ hz
  rw [ker,LinearMap.mem_ker,map_sub,map_sub,sub_eq_zero] at he
  exact he

omit [Fintype C] in
/-- Clear a comparison of two projected columns by testing them on the original
matrix group. The equality of kernels is supplied by the base change theorem. -/
theorem same (ker : W.relations Ω = LinearMap.ker (E.projectK K))
    {z y : D → K} (h : ∀ m ∈ Ω, W.value m z = W.value m y) :
    E.projectK K z = E.projectK K y := by
  rw [← sub_eq_zero,← map_sub,← LinearMap.mem_ker,← ker,W.mem_relations]
  exact fun m hm => by rw [map_sub,h m hm,sub_self]

/-- The action on the reduced column is defined independently of all
choices of representative of translated words. -/
theorem action_read (P : Spread R S₀ W Ω) (h : W.Shift Ω g)
    (m : End K V) (hm : m ∈ Ω) (z : C → K) :
    (∑ i, E.action h z i * E.reduced W m i) = ∑ i, z i * E.reduced W (m * g) i := by
  change (∑ i, E.projectK K (h.matrix (E.liftK K z)) i * E.reduced W m i) = _
  rw [← E.read_project P m hm,h.read m hm,E.liftK_apply,map_sum]
  simp only [map_smul,smul_eq_mul]
  rfl

end Frame
end OddZeta.V3.Symplectic

#lint+ docBlameThm
