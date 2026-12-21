module

import Batteries.Tactic.Lint
public import OddZeta.V3.EllipticUnits
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Full Kummer rank on the simultaneous linear kernel · v3.0.0

A failure of fullness on a single horizontal block would give a
linear functional annihilating its projection. The matrix units
force the same functional to annihilate the two coordinates of the
Kummer map, contradicting Sah's argument and the point independence.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Elliptic

open scoped Classical

variable {Γ K I : Type} [Group Γ] [Field K] {J : I → Type}
  {ρ : Action Γ K I} {c : Γ → Block K J}

/-- A functional on a finite row is given by its entries on the standard basis. -/
theorem dual_row {A : Type} [Fintype A] (f : (A → K) →ₗ[K] K) (x : A → K) :
    f x = ∑ j, f (Pi.single j 1) * x j := by
  conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have he : (Pi.single j (x j) : A → K) = x j • Pi.single j 1 := by
    funext k
    by_cases h : k = j
    · subst k
      simp
    · simp [Pi.single_eq_of_ne h]
  rw [he, map_smul, smul_eq_mul, mul_comm]

variable [∀ i, Fintype (J i)]

/-- Every first-coordinate row belongs to the translation span on the full kernel. -/
theorem kernel_horizontal (hc : Crossed ρ c) (ho : OpenImage ρ)
    (hi : KummerIndependent ρ c) (i : I) (x : J i → K) :
    horizontal J i x ∈ translations ρ c ⊤ := by
  let A := (translations ρ c ⊤).comap (horizontal J i)
  change x ∈ A
  suffices ht : A = ⊤ by rw [ht]; exact Submodule.mem_top
  by_contra hn
  obtain ⟨f,hf,hz⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hn) inferInstance
  have hzA (y : J i → K) (hy : horizontal J i y ∈ translations ρ c ⊤) :
      ∑ j, f (Pi.single j 1) * y j = 0 := by
    rw [← dual_row]
    have hh : f y ∈ A.map f := ⟨y,hy,rfl⟩
    rwa [hz, Submodule.mem_bot] at hh
  have hb : (fun j : J i => f (Pi.single j 1)) = 0 := by
    apply kernel_separates ρ c hc ho.center hi i
    intro g hg
    have hx : c g ∈ translations ρ c ⊤ := mem_translations hg (Subgroup.mem_top _)
    have hw := stable_translations hc ⊤
    apply Prod.ext
    · rw [combination, Prod.fst_sum]
      exact hzA _ (hw.first ho i hx)
    · rw [combination, Prod.snd_sum]
      exact hzA _ (hw.upper ho i hx)
  apply hf
  apply LinearMap.ext
  intro y
  rw [dual_row]
  simp [congrFun hb]

/-- Full simultaneous rank, allowing independently many points on each curve. -/
theorem kernel_top [Fintype I] (hc : Crossed ρ c) (ho : OpenImage ρ)
    (hi : KummerIndependent ρ c) : translations ρ c ⊤ = ⊤ :=
  (stable_translations hc ⊤).eq_top ho (kernel_horizontal hc ho hi)

end OddZeta.V3.Elliptic

#lint+ docBlameThm
