module

import Batteries.Tactic.Lint
public import OddZeta.V3.EllipticCentre

/-! # Full span of the triangular centre on the arithmetic kernel · v3.0.0

First the actual commutators are included. Bilinearity then permits
both arguments of the bracket to range independently over the whole
first translation span. The diagonal and off-diagonal axis calculation
is applied to one curve at a time. This keeps one path vector per point
and exactly one central coordinate per unordered pair.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Elliptic

open scoped Classical commutatorElement

variable {Γ K I : Type} [Group Γ] [Field K] {J : I → Type} [∀ i, LinearOrder (J i)]
    {ρ : Action Γ K I} {c : Γ → Block K J} {z : Γ → Centre K J} {L : Subgroup Γ}

/-- Span of actual displacements fixing compact systems and all first path vectors. -/
def centralTranslations (ρ : Action Γ K I) (c : Γ → Block K J) (z : Γ → Centre K J)
    (L : Subgroup Γ) : Submodule K (Centre K J) :=
  Submodule.span K (Set.range fun g : {g : Γ // g ∈ kernel ρ ∧ g ∈ L ∧ c g = 0} => z g.val)

/-- Two arithmetic first translations give an actual central element. -/
theorem commutator_mem (hc : Crossed ρ c) (hz : Lifted ρ c z) {g h : Γ}
    (hg : g ∈ kernel ρ) (hh : h ∈ kernel ρ) (hl : g ∈ L) (hm : h ∈ L) :
    bracket (c g) (c h) ∈ centralTranslations ρ c z L := by
  have he : ⁅g,h⁆ ∈ L := L.commutator_le_self (Subgroup.commutator_mem_commutator hl hm)
  exact Submodule.subset_span
    ⟨⟨⁅g,h⁆,kernel_comm g hh,he,hc.comm_zero hg hh⟩,hz.comm hc hg hh⟩

/-- Extend both arguments of the bracket from actual translations to their span. -/
theorem bracket_mem (hc : Crossed ρ c) (hz : Lifted ρ c z)
    {x y : Block K J} (hx : x ∈ translations ρ c L) (hy : y ∈ translations ρ c L) :
    bracket x y ∈ centralTranslations ρ c z L := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨⟨g,hg,hl⟩,rfl⟩ := h
    change bracket (c g) y ∈ _
    induction hy using Submodule.span_induction with
    | mem y h =>
      obtain ⟨⟨k,hk,hm⟩,rfl⟩ := h
      exact commutator_mem hc hz hg hk hl hm
    | zero => rw [bracket_zero_right]; exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => rw [bracket_add_right]; exact Submodule.add_mem _ ha hb
    | smul _ _ _ ha => rw [bracket_smul_right]; exact Submodule.smul_mem _ _ ha
  | zero => rw [bracket_zero_left]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [bracket_add_left]; exact Submodule.add_mem _ ha hb
  | smul _ _ _ ha => rw [bracket_smul_left]; exact Submodule.smul_mem _ _ ha

variable [CharZero K] [Fintype I] [∀ i, Fintype (J i)]

/-- The full first span forces the full triangular central span. -/
theorem central_top (hc : Crossed ρ c) (hz : Lifted ρ c z) (ht : translations ρ c L = ⊤) :
    centralTranslations ρ c z L = ⊤ := by
  have hm (x : Block K J) : x ∈ translations ρ c L := by
    rw [ht]
    exact Submodule.mem_top
  apply top_unique
  intro u _
  rw [← Finset.univ_sum_single u]
  apply Submodule.sum_mem
  intro i _
  obtain ⟨x,y,hs⟩ := Period.all_shifts (u i)
  let X (a : Period.Triangle (J i)) : Block K J := Pi.single i (x a)
  let Y (a : Period.Triangle (J i)) : Block K J := Pi.single i (y a)
  have he : Pi.single i (u i) = ∑ a, bracket (X a) (Y a) := by
    funext k b
    rw [Finset.sum_apply, Finset.sum_apply]
    by_cases hk : k = i
    · subst k
      simpa only [bracket, X, Y, Pi.single_eq_same] using (hs b).symm
    · simp [X, Y, bracket, Pi.single_eq_of_ne hk, Period.sector, Period.shift,
        Period.cross, Period.area]
  rw [he]
  exact Submodule.sum_mem _ (fun a _ => bracket_mem hc hz (hm (X a)) (hm (Y a)))

/-- The actual pure central displacements suffice for every polynomial line test. -/
theorem central_density (hc : Crossed ρ c) (hz : Lifted ρ c z) (ht : translations ρ c L = ⊤)
    {f : Centre K J → K} (hf : LineTest K f)
    (h : ∀ g ∈ L, g ∈ kernel ρ → c g = 0 → f (z g) = 0) (v : Centre K J) : f v = 0 := by
  have hv : v ∈ centralTranslations ρ c z L := by
    rw [central_top hc hz ht]
    exact Submodule.mem_top
  apply LineTest.span _ _ hv hf
  · rintro _ ⟨⟨g,hg,hl,h0⟩,rfl⟩
    exact h _ hl hg h0
  · exact ⟨⟨1,(kernel ρ).one_mem,L.one_mem,hc.one⟩,hz.one hc⟩
  · rintro _ ⟨⟨g,hg,hl,h0⟩,rfl⟩ _ ⟨⟨k,hk,hm,h1⟩,rfl⟩
    have he : c (g*k) = 0 := by rw [hc.add hg, h0, h1, add_zero]
    exact ⟨⟨g*k,(kernel ρ).mul_mem hg hk,L.mul_mem hl hm,he⟩,hz.add hg h0 k⟩

end OddZeta.V3.Elliptic

#lint+ docBlameThm
