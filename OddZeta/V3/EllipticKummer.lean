module

import Batteries.Tactic.Lint
public import OddZeta.V3.EllipticRank
public import OddZeta.V3.EllipticDerived

/-! # Kummer translations over arbitrary solvable coefficients · v3.0.0

The argument takes place in actual subgroups at every derived depth.
A nonzero lower left entry transfers a first coordinate to a second
coordinate. Applying an upper matrix unit recovers an arbitrary first
coordinate inside the next commutator span. We may then kill a solvable
quotient and restrict to any finite-index subgroup.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Elliptic

open scoped commutatorElement

variable {Γ K I : Type} [Group Γ] [Field K] {J : I → Type}
  {ρ : Action Γ K I} {c : Γ → Block K J}

/-- Fullness passes to the commutator subgroup when each factor has
some element acting with nonzero lower left entry. -/
theorem derived_step [Fintype I] (hc : Crossed ρ c) (ho : OpenImage ρ)
    {L : Subgroup Γ} [L.Normal] (ht : translations ρ c L = ⊤)
    (ha : ∀ i, ∃ g ∈ L, lower (ρ i g) ≠ 0) : translations ρ c ⁅L,L⁆ = ⊤ := by
  have hw := stable_translations hc ⁅L,L⁆
  apply hw.eq_top ho
  intro i x
  obtain ⟨g,hg,hr⟩ := ha i
  have hx := hw.upper ho i (derived_difference hc ht hg (horizontal J i x))
  have he : (fun j => ((act ρ g (horizontal J i x) - horizontal J i x) i j).2) =
      lower (ρ i g) • x := by
    funext j
    change (ρ i g (horizontal J i x i j) - horizontal J i x i j).2 = _
    rw [horizontal_here, columns (ρ i g)]
    simp [lower, mul_comm]
  rw [he, map_smul] at hx
  simpa only [inv_smul_smul₀ hr] using
    (translations ρ c ⁅L,L⁆).smul_mem (lower (ρ i g))⁻¹ hx

/-- A subgroup inclusion induces an inclusion of translation spans. -/
theorem translations_mono {L M : Subgroup Γ} (h : L ≤ M) :
    translations ρ c L ≤ translations ρ c M := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨g,hg,hl⟩,rfl⟩
  exact mem_translations hg (h hl)

variable [CharZero K]

/-- Restricting the translations to a subgroup of finite index leaves
their span unchanged, by taking a nonzero power of each element. -/
theorem translations_finite (hc : Crossed ρ c) (L H : Subgroup Γ) (hh : H.index ≠ 0) :
    translations ρ c (L ⊓ H) = translations ρ c L := by
  refine le_antisymm (translations_mono inf_le_left) ?_
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨g,hg,hl⟩,rfl⟩
  obtain ⟨n,hn,_,hH⟩ := H.exists_pow_mem_of_index_ne_zero hh g
  have hmem : c (g^n) ∈ translations ρ c (L ⊓ H) :=
    mem_translations ((kernel ρ).pow_mem hg n) ⟨L.pow_mem hl n,hH⟩
  rw [hc.pow hg, ← Nat.cast_smul_eq_nsmul K] at hmem
  have hn' : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  change c g ∈ translations ρ c (L ⊓ H)
  simpa only [inv_smul_smul₀ hn'] using (translations ρ c (L ⊓ H)).smul_mem (n : K)⁻¹ hmem

variable {S : Type} [Group S] [Group.IsSolvable S]

/-- A solvable coefficient system is trivial on some derived term. -/
theorem kills_derived (σ : Γ →* S) : ∃ n, Subgroup.derivedSeries Γ n ≤ σ.ker := by
  obtain ⟨n,hn⟩ := Group.IsSolvable.solvable (G := S)
  refine ⟨n,?_⟩
  intro g hg
  have hh : σ g ∈ Subgroup.derivedSeries S n :=
    Subgroup.map_derivedSeries_le_derivedSeries σ n ⟨g,hg,rfl⟩
  rw [hn, Subgroup.mem_bot] at hh
  exact hh

variable [Fintype I] [∀ i, Fintype (J i)]

/-- All translation coordinates have full span at every derived depth. -/
theorem derived_top (hc : Crossed ρ c) (ho : OpenImage ρ) (hi : KummerIndependent ρ c)
    (n : ℕ) : translations ρ c (Subgroup.derivedSeries Γ n) = ⊤ := by
  induction n with
  | zero => exact kernel_top hc ho hi
  | succ n ih => exact derived_step hc ho ih (fun i => derived_active ho i n)

/-- Full span with the whole old solvable image fixed. -/
theorem solvable_top (hc : Crossed ρ c) (ho : OpenImage ρ) (hi : KummerIndependent ρ c)
    (σ : Γ →* S) : translations ρ c σ.ker = ⊤ := by
  obtain ⟨n,hn⟩ := kills_derived σ
  exact top_unique ((derived_top hc ho hi n).ge.trans (translations_mono hn))

/-- The same conclusion over every further finite extension. -/
theorem solvable_finite_top (hc : Crossed ρ c) (ho : OpenImage ρ)
    (hi : KummerIndependent ρ c) (σ : Γ →* S) (H : Subgroup Γ) (hh : H.index ≠ 0) :
    translations ρ c (σ.ker ⊓ H) = ⊤ :=
  (translations_finite hc _ H hh).trans (solvable_top hc ho hi σ)

/-- Full rank for the actual numerical vectors with both linear and
old coefficient actions trivial. -/
theorem simultaneous (hc : Crossed ρ c) (ho : OpenImage ρ) (hi : KummerIndependent ρ c)
    (σ : Γ →* S) :
    Submodule.span K (Set.range fun g : {g : Γ // (∀ i, ρ i g = 1) ∧ σ g = 1} =>
      c g.val) = ⊤ := by
  apply top_unique
  rw [← solvable_top hc ho hi σ]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨g,hg,hl⟩,rfl⟩
  exact Submodule.subset_span ⟨⟨g,(mem_kernel ρ).mp hg,hl⟩,rfl⟩

end OddZeta.V3.Elliptic

#lint+ docBlameThm
