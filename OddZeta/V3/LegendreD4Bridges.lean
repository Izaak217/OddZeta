module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreD4
public import OddZeta.V3.LerchCanonicalTests
public import OddZeta.V3.DepthIndependence
public import OddZeta.V3.IncompleteBetaCompactRank
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Bridges from Sections 4–7 branch theorems to the D4 logarithmic tower · v3.0.8

Replaces the opaque `Checks old0`, `Checks old1`, and `Checks old3` assumptions
in `LegendreD4.Presentations` with direct derivations of `Retains` from the
actual branch theorems of Sections 4, 5, 6, and 7:
1. Section 4 (`lerch_retains_of_section4`): extracts injectivity, weight `≥ 2`,
   absence of the cubic exception, and `AlgNumbers`-independence of `second S`
   from `baseField`-independence + `Lerch.Canonical.Geometry`, then invokes
   `Lerch.Canonical.Lower.free` and `actualRanks` to prove full higher-weight
   orbit surjectivity over `old0 ∪ Set.range principal`.
2. Section 5 (`double_retains_of_section5`): invokes `Binary.independent`
   (which executes `Binary.Paths.Selection.reach`) directly over `logs D1`.
3. Section 6 (`gamma_retains`): reuses `LegendreD4.gamma_retains` (invoking
   `GammaWeight.Arguments.degree` and `GammaWeight.Arguments.degree_le`).
4. Section 7 (`beta_retains_of_compact`): reuses
   `IncompleteBetaRank.beta_retains_of_compact` (invoking Theorem 7.1).
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.LogBridge

open Lerch Lerch.Primitive Lerch.Canonical Lerch.Abelian Symbols Beta IncompleteBetaRank
open scoped Classical

section Stage1Section4

/-- Helper: any finite `baseField`-independent Lerch list is injective, has every
weight `≥ 2`, avoids the cubic exception `ν₀ = (2, 3, 1, 1)`, and has linearly
independent weight-two matrix `Lerch.Canonical.second` (using only the upper
comparison `G : Lerch.Canonical.Geometry`). -/
theorem lerch_extract_section4_conditions (G : Lerch.Canonical.Geometry)
    {J : Type} [Fintype J] (b : J → Lerch.Index)
    (hb : AlgebraicIndependent baseField (Lerch.Index.value ∘ b)) :
    Function.Injective b ∧
      (∀ j : J, 2 ≤ (b j).k) ∧
      (∀ i ∈ Finset.univ.image b, ¬ i.Cubic) ∧
      LinearIndependent AlgNumbers (Lerch.Canonical.second (Finset.univ.image b)) := by
  have hinj : Function.Injective b := hb.injective.of_comp
  have hhigh : ∀ j : J, 2 ≤ (b j).k := by
    intro j
    by_contra hlt
    have hk1 : (b j).k = 1 := by have := (b j).hk; omega
    let d : Damped := ⟨b j, hk1⟩
    have hmem : (b j).value ∈ baseField :=
      IntermediateField.subset_adjoin AlgNumbers (Set.range baseValues) ⟨.inr d, rfl⟩
    exact hb.transcendental j (isAlgebraic_algebraMap (⟨(b j).value, hmem⟩ : baseField))
  have hnocubic : ∀ i ∈ Finset.univ.image b, ¬ i.Cubic := by
    intro i hi hc
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    have hmem : (b j).value ∈ baseField := comparison_le ((b j).cubic_mem hc)
    exact hb.transcendental j (isAlgebraic_algebraMap (⟨(b j).value, hmem⟩ : baseField))
  let S := Finset.univ.image b
  have hsec : LinearIndependent AlgNumbers (Lerch.Canonical.second S) := by
    have hker : Lerch.KernelLands (Lerch.Canonical.second S) (Lerch.entries (Lerch.lowPart S 2)) :=
      (Lerch.Canonical.kernels G S).2
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have hcomb_eq : Fintype.linearCombination AlgNumbers (Lerch.Canonical.second S) a = 0 := by
      simpa only [Fintype.linearCombination_apply] using ha
    have hland : Fintype.linearCombination AlgNumbers
        (Lerch.entries (Lerch.lowPart S 2)) a ∈ comparisonField :=
      hker a hcomb_eq
    have hmemB : Fintype.linearCombination AlgNumbers
        (Lerch.entries (Lerch.lowPart S 2)) a ∈ baseField := comparison_le hland
    let c₀ : baseField := ⟨_, hmemB⟩
    have hAlgB : AlgNumbers ≤ baseField :=
      Lerch.algebraics_le_comparison.trans comparison_le
    let pre (i : Lerch.lowPart S 2) : J :=
      (Finset.mem_image.mp (Finset.mem_filter.mp i.property).1).choose
    have hpre_eq : ∀ i : Lerch.lowPart S 2, b (pre i) = i.val := fun i =>
      (Finset.mem_image.mp (Finset.mem_filter.mp i.property).1).choose_spec.2
    have hpre_inj : Function.Injective pre := by
      intro i₁ i₂ heq
      apply Subtype.ext
      rw [← hpre_eq i₁, ← hpre_eq i₂, heq]
    let p : MvPolynomial J baseField :=
      (∑ i : Lerch.lowPart S 2,
        MvPolynomial.C (⟨(a i : ℂ), hAlgB (a i).property⟩ : baseField) *
          MvPolynomial.X (pre i)) - MvPolynomial.C c₀
    have hp : MvPolynomial.aeval (Lerch.Index.value ∘ b) p = 0 := by
      simp only [p, map_sub, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
      have hsum : ∑ i : Lerch.lowPart S 2,
          (algebraMap baseField ℂ ⟨(a i : ℂ), hAlgB (a i).property⟩) * (b (pre i)).value =
          algebraMap baseField ℂ c₀ := by
        change ∑ i : Lerch.lowPart S 2, (a i : ℂ) * (b (pre i)).value =
          Fintype.linearCombination AlgNumbers (Lerch.entries (Lerch.lowPart S 2)) a
        rw [Fintype.linearCombination_apply]
        apply Finset.sum_congr rfl
        intro i _
        rw [hpre_eq i]
        rfl
      simp only [Function.comp_apply]
      rw [hsum, sub_self]
    have hp0 : p = 0 := (algebraicIndependent_iff.mp hb) p hp
    have hc0 : c₀ = 0 := by
      have h0 := congrArg (MvPolynomial.eval (0 : J → baseField)) hp0
      simp only [p, map_sub, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_sub, map_zero, neg_eq_zero] at h0
      exact h0
    intro i
    have hi := congrArg (MvPolynomial.eval (Pi.single (pre i) (1 : baseField))) hp0
    simp only [p, hc0, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      map_zero, sub_zero] at hi
    rw [Finset.sum_eq_single i] at hi
    · simp only [Pi.single_eq_same, mul_one] at hi
      exact Subtype.ext (congrArg (fun x : baseField => (x : ℂ)) hi)
    · intro k _ hki
      have hne : pre k ≠ pre i := fun h => hki (hpre_inj h)
      simp only [Pi.single_eq_of_ne hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  exact ⟨hinj, hhigh, hnocubic, hsec⟩

/-- Section 4 higher-weight product comparison over `old0 ∪ Set.range principal`,
for any finite higher-weight Lerch list verified to satisfy the Section 4
arithmetic hypotheses (no cubic exception, linearly independent `second S`).
Full orbit surjectivity `act.full` is NOT assumed here — it is PROVED internally
by `Lerch.Canonical.Lower.free` inside `lerch_retains_of_section4`. -/
def LerchHigherTests : Prop :=
  ∀ (J : Type) [Fintype J] (b : J → Lerch.Index),
    Function.Injective b → (∀ j, 2 ≤ (b j).k) →
    (∀ i ∈ Finset.univ.image b, ¬ i.Cubic) →
    LinearIndependent AlgNumbers (Lerch.Canonical.second (Finset.univ.image b)) →
    ∀ (s : Finset (↥(old0 ∪ Set.range principal))) (n : ℕ),
      ∃ (other : J → ℂ)
        (prior : Prior (observedRows (Lerch.Rotation.restrict Lerch.Abelian.canonical).v b other))
        (act : Motion prior (Lerch.Index.value ∘ b)),
        (∀ r, OldVanishing (Lerch.Rotation.restrict Lerch.Abelian.canonical) r (prior.B r)) ∧
        Products.Checked
          (Products.joint Subtype.val s (Lerch.Index.value ∘ b))
          (Products.joint Subtype.val s ∘ (Subtype.val : act.orbit → _)) n

/-- **Stage 1 bridge (`Retains baseField Lerch.Index.value`)**:
Derived directly from Section 4's `Lerch.Canonical.Lower.free` and `actualRanks`
(proving full orbit surjectivity internally) together with the upper comparison
`G : Lerch.Canonical.Geometry` and the higher-weight product tests `LerchHigherTests`. -/
theorem lerch_retains_of_section4 (G : Lerch.Canonical.Geometry) (H : LerchHigherTests) :
    Retains baseField Lerch.Index.value := by
  intro J _ b hb
  obtain ⟨hinj, hhigh, hnocubic, hsec⟩ := lerch_extract_section4_conditions G b hb
  let S := Finset.univ.image b
  let R := actualRanks (D := Lerch.Abelian.canonical) bracketTensor_universal S
  let A := ↥(old0 ∪ Set.range principal)
  let K₀ := generated AlgNumbers ((↑) : A → ℂ)
  let K : IntermediateField ℚ ℂ := K₀.restrictScalars ℚ
  have hind_K : AlgebraicIndependent K (Lerch.Index.value ∘ b) := by
    apply Products.independent ((↑) : A → ℂ) (fun a => a.property) (Lerch.Index.value ∘ b)
    intro s n
    obtain ⟨other, prior, act, hold, hcheck⟩ := H J b hinj hhigh hnocubic hsec s n
    refine ⟨act.orbit, Subtype.val, ?_, hcheck⟩
    intro y
    refine ⟨⟨y, act.full ?_ y⟩, rfl⟩
    intro r
    exact Lower.free R bracketTensor_universal hsec b hinj
      (fun j => Finset.mem_image_of_mem b (Finset.mem_univ j))
      (fun j => hnocubic _ (Finset.mem_image_of_mem b (Finset.mem_univ j)))
      hhigh other r (prior.B r) (hold r)
  have hle : logs baseField ≤ K := by
    rw [logs_eq Tower.start]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro x (hx | hx)
    · have hbase : baseField ≤ (IntermediateField.adjoin AlgNumbers old0).restrictScalars ℚ := le_rfl
      have h0 : IntermediateField.adjoin AlgNumbers old0 ≤ K₀ := by
        apply IntermediateField.adjoin_le_iff.mpr
        intro y hy
        exact IntermediateField.subset_adjoin AlgNumbers _ ⟨⟨y, .inl hy⟩, rfl⟩
      exact h0 (hbase hx)
    · exact IntermediateField.subset_adjoin AlgNumbers _ ⟨⟨x, .inr hx⟩, rfl⟩
  let : Algebra (logs baseField) K := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower (logs baseField) K ℂ := .of_algebraMap_eq fun _ => rfl
  exact hind_K.restrictScalars (algebraMap (logs baseField) K).injective

end Stage1Section4

section Stage2Section5

/-- Section 5 binary path comparison data for any finite injective list of
odd-prime double sums `DoubleSlot` over `logs D1` (executing
`Binary.independent` and `Binary.Paths.Selection.reach`). -/
def Section5BinaryData : Prop :=
  ∀ (n : ℕ) (b : Fin n → DoubleSlot), Function.Injective b →
    ∃ (G K : Type) (_ : Group G) (_ : Field K)
      (R : MvPolynomial (Fin n) (logs D1) → RowTheory G K),
      (∀ p, (R p).FixedLine) ∧
      (∀ p, Nonempty (Binary.Test (R p) (doubleValue ∘ b) p))

/-- **Stage 2 bridge (`Retains D1 doubleValue`)**:
Derived directly from Section 5's `Binary.independent` (which invokes
`Binary.Paths.Selection.reach` on the Lyndon cuts and fixed-line quotient). -/
theorem double_retains_of_section5 (H : Section5BinaryData) :
    Retains D1 doubleValue := by
  intro J _ b hb
  have hinj : Function.Injective b := hb.injective.of_comp
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  have he_inj : Function.Injective (b ∘ e) := hinj.comp e.injective
  obtain ⟨G, K, _, _, R, htest, hdata⟩ := H (Fintype.card J) (b ∘ e) he_inj
  have hind : AlgebraicIndependent (logs D1) (doubleValue ∘ (b ∘ e)) :=
    Binary.independent R htest hdata
  have hcomp : (doubleValue ∘ b) = (doubleValue ∘ (b ∘ e)) ∘ e.symm := by
    funext j
    simp [Function.comp_apply]
  rw [hcomp]
  exact hind.comp e.symm e.symm.injective

end Stage2Section5

section FullTowerD4

/-- Unified branch-theorem inputs for reconstructing `Tower D4` directly from
Sections 4, 5, 6, and 7 (replacing Codex's opaque `Presentations` / `Checks`). -/
structure SectionInputs : Prop where
  /-- Section 4 upper marked comparison for primitive Lerch twists. -/
  lerchGeom : Lerch.Canonical.Geometry
  /-- Section 4 higher-weight product comparisons (orbit surjectivity proved internally). -/
  lerchHigher : LerchHigherTests
  /-- Section 5 binary path tests (`Binary.Test` + `FixedLine`) over `logs D1`. -/
  depthFive : Section5BinaryData
  /-- Section 6 Fermat toric lower comparison over `D_2^+ = extendBy D2 principal`. -/
  gammaSix : ∀ (N : ℕ) [NeZero N], 3 ≤ N → GammaToric.Available (extendBy D2 principal) N
  /-- Section 7 compact incomplete Beta rank data (Theorem 7.1) over `D_3` and `D_3^+`. -/
  betaSeven : ∀ (J : Type) [Fintype J] (b : J → BetaSlot),
    Nonempty (FiniteBetaTableOverLogs J b)

/-- **Constructed `Tower D4` from Sections 4–7**:
Assembles the full logarithmic tower `baseField ⊆ D1 ⊆ D2 ⊆ D3 ⊆ D4` by calling:
- Stage 1: `lerch_retains_of_section4` (Section 4 `Lower.free` + `actualRanks`)
- Stage 2: `double_retains_of_section5` (Section 5 `Binary.independent` + `Selection.reach`)
- Stage 3: `gamma_retains` (Section 6 `GammaWeight.Arguments.degree` + `degree_le`)
- Stage 4: `beta_retains_of_compact` (Section 7 Theorem 7.1 `CompactRankData`). -/
theorem towerD4_from_sections (h : SectionInputs) : Tower D4 := by
  have t1 : Tower D1 := by
    rw [d1_eq]
    exact Tower.start.extendByValues (lerch_retains_of_section4 h.lerchGeom h.lerchHigher)
  have t2 : Tower D2 :=
    t1.extendByValues (double_retains_of_section5 h.depthFive)
  have hp : (Real.pi : ℂ) ∈ D2 :=
    t2.le (comparison_le (values_mem_comparison none))
  have t3 : Tower D3 :=
    (t2.extendByValues (gamma_retains hp (by rw [logs_eq t2]; exact h.gammaSix))).close
  exact t3.extendByValues (beta_retains_of_compact h.betaSeven)

end FullTowerD4

end OddZeta.V3.Legendre.LogBridge

end

#lint+ docBlameThm
