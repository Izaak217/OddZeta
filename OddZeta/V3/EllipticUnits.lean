module

import Batteries.Tactic.Lint
public import OddZeta.V3.EllipticTranslations
public import Mathlib.Algebra.BigOperators.Pi

/-! # Elementary matrix units on the translated columns · v3.0.0

An independent upper transvection isolates the second coordinates of
a specified curve in its first coordinate slot. The lower transvection
reverses the transfer. Their compositions also isolate diagonal slots.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Elliptic

open scoped Classical

variable {Γ K I : Type} [Group Γ] [Field K] {ρ : Action Γ K I}

/-- Place a row in the first coordinates of curve `i`. -/
def horizontal (J : I → Type) (i : I) : (J i → K) →ₗ[K] Block K J :=
  (LinearMap.single K (fun k => J k → V K) i).comp
    (LinearMap.pi fun j => (LinearMap.inl K K K).comp (LinearMap.proj j))

/-- Place a row in the second coordinates of curve `i`. -/
def vertical (J : I → Type) (i : I) : (J i → K) →ₗ[K] Block K J :=
  (LinearMap.single K (fun k => J k → V K) i).comp
    (LinearMap.pi fun j => (LinearMap.inr K K K).comp (LinearMap.proj j))

variable {J : I → Type} {W : Submodule K (Block K J)}

/-- Evaluation on the designated factor. -/
@[simp] theorem horizontal_here (i : I) (x : J i → K) (j : J i) :
    horizontal J i x i j = (x j,0) := by
  simp [horizontal]

/-- Evaluation on the designated factor. -/
@[simp] theorem vertical_here (i : I) (x : J i → K) (j : J i) :
    vertical J i x i j = (0,x j) := by
  simp [vertical]

/-- All other curves have zero entries. -/
theorem horizontal_away {k i : I} (hk : k ≠ i) (x : J i → K) :
    horizontal J i x k = 0 := by
  simp [horizontal, Pi.single_eq_of_ne hk]

/-- All other curves have zero entries. -/
theorem vertical_away {k i : I} (hk : k ≠ i) (x : J i → K) :
    vertical J i x k = 0 := by
  simp [vertical, Pi.single_eq_of_ne hk]

namespace Stable

variable (hw : Stable ρ W) (ho : OpenImage ρ)

include hw ho in
/-- The upper matrix unit applied to a column in the submodule. -/
theorem upper (i : I) {x : Block K J} (hx : x ∈ W) :
    horizontal J i (fun j => (x i j).2) ∈ W := by
  obtain ⟨g,a,ha,hg⟩ := ho.upper i
  have he : horizontal J i (fun j => (x i j).2) = a⁻¹ • (act ρ g x - x) := by
    funext k j
    by_cases hk : k = i
    · subst k
      ext <;> simp [act, hg.1, inv_mul_cancel_left₀ ha]
    · simp [horizontal_away hk, act, hg.2 k hk]
  rw [he]
  exact W.smul_mem _ (W.sub_mem (hw g _ hx) hx)

include hw ho in
/-- The lower matrix unit applied to a column in the submodule. -/
theorem lower (i : I) {x : Block K J} (hx : x ∈ W) :
    vertical J i (fun j => (x i j).1) ∈ W := by
  obtain ⟨g,a,ha,hg⟩ := ho.lower i
  have he : vertical J i (fun j => (x i j).1) = a⁻¹ • (act ρ g x - x) := by
    funext k j
    by_cases hk : k = i
    · subst k
      ext <;> simp [act, hg.1, inv_mul_cancel_left₀ ha]
    · simp [vertical_away hk, act, hg.2 k hk]
  rw [he]
  exact W.smul_mem _ (W.sub_mem (hw g _ hx) hx)

include hw ho in
/-- The first diagonal matrix unit. -/
theorem first (i : I) {x : Block K J} (hx : x ∈ W) :
    horizontal J i (fun j => (x i j).1) ∈ W := by
  simpa only [vertical_here] using hw.upper ho i (hw.lower ho i hx)

include hw ho in
/-- The second diagonal matrix unit. -/
theorem second (i : I) {x : Block K J} (hx : x ∈ W) :
    vertical J i (fun j => (x i j).2) ∈ W := by
  simpa only [horizontal_here] using hw.lower ho i (hw.upper ho i hx)

include hw ho in
/-- Arbitrary first coordinate rows suffice for the full product. -/
theorem eq_top [Fintype I] (h : ∀ i x, horizontal J i x ∈ W) : W = ⊤ := by
  apply top_unique
  intro x _
  rw [← Finset.univ_sum_single x]
  apply Submodule.sum_mem
  intro i _
  have hv : vertical J i (fun j => (x i j).2) ∈ W := by
    simpa only [horizontal_here] using hw.lower ho i (h i (fun j => (x i j).2))
  have he : Pi.single i (x i) = horizontal J i (fun j => (x i j).1) +
      vertical J i (fun j => (x i j).2) := by
    funext k j
    by_cases hk : k = i
    · subst k
      ext <;> simp
    · simp [Pi.single_eq_of_ne hk, horizontal_away hk, vertical_away hk]
  rw [he]
  exact W.add_mem (h i _) hv

end Stable

end OddZeta.V3.Elliptic

#lint+ docBlameThm
