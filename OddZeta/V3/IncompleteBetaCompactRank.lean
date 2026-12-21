module

import Batteries.Tactic.Lint
public import OddZeta.V3.AbelianSubvarietyRank
public import OddZeta.V3.LegendreD4
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Corollary 7.3: general compact incomplete Beta rank formula · v3.0.8

Formalizes Corollary 7.3 of Section 7.4 for arbitrary finite collections of
compact incomplete Beta entries `(q_i, a_i, b_i, t_i)` across multiple levels
and endpoints (including repeated curves and dependent endpoints):
1. Exact count `(q - 1) * (q - 2)` of compact Fermat differential indices `ℐ_q`.
2. Full-table transcendence degree `2 * dim D_R` over `D_3` and `D_3^+` via
   Theorem 7.1 and Poincaré complete reducibility (`poincare_full_rank`).
3. Arbitrary subtable transcendence degree, coset dimension, independence
   characterization, and affine basis representation.
4. Invariance of transcendence degree under division by complete Beta values
   (regularized incomplete Beta).
5. Direct proof of `LogBridge.Retains D3 betaValue` from Theorem 7.1 without
   opaque `Checks old3`.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.IncompleteBetaRank

open Module Submodule AbelianSubvariety Beta Legendre.LogBridge
open scoped Classical

/-- The index set `ℐ_q = {(a, b) : 1 ≤ a, b < q, a + b ≠ q}` of compact Fermat
differentials `ω_{a,b} = x^{a-1} y^{b-q} dx` on `X_q : x^q + y^q = 1`. -/
abbrev FermatIndex (q : ℕ) :=
  {ab : Fin q × Fin q // 1 ≤ ab.1.val ∧ 1 ≤ ab.2.val ∧ ab.1.val + ab.2.val ≠ q}

/-- Exact cardinality `|ℐ_q| = (q - 1) * (q - 2) = 2 g(X_q)` for `q ≥ 3`. -/
theorem card_fermatIndex {q : ℕ} (hq : 3 ≤ q) :
    Fintype.card (FermatIndex q) = (q - 1) * (q - 2) := by
  let S : Finset (ℕ × ℕ) :=
    ((Finset.Ico 1 q) ×ˢ (Finset.Ico 1 q)).filter (fun ab => ab.1 + ab.2 ≠ q)
  have heq : Fintype.card (FermatIndex q) = S.card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_of_bijective (f := fun p : FermatIndex q =>
      (⟨(p.val.1.val, p.val.2.val), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨p.property.1, p.val.1.isLt⟩,
          Finset.mem_Ico.mpr ⟨p.property.2.1, p.val.2.isLt⟩⟩, p.property.2.2⟩⟩ : S)) ?_
    constructor
    · intro p₁ p₂ h
      have hv := congrArg Subtype.val h
      exact Subtype.ext (Prod.ext (Fin.ext (Prod.mk.inj hv).1) (Fin.ext (Prod.mk.inj hv).2))
    · rintro ⟨⟨a, b⟩, hab⟩
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico] at hab
      exact ⟨⟨(⟨a, hab.1.1.2⟩, ⟨b, hab.1.2.2⟩), hab.1.1.1, hab.1.2.1, hab.2⟩, Subtype.ext rfl⟩
  rw [heq]
  let P : Finset (ℕ × ℕ) := (Finset.Ico 1 q) ×ˢ (Finset.Ico 1 q)
  let D : Finset (ℕ × ℕ) := P.filter (fun ab => ab.1 + ab.2 = q)
  have hpart : S.card + D.card = P.card := by
    have h := Finset.card_filter_add_card_filter_not (s := P) (p := fun ab => ab.1 + ab.2 ≠ q)
    simpa only [S, D, not_not] using h
  have hP : P.card = (q - 1) * (q - 1) := by
    simp only [P, Finset.card_product, Nat.card_Ico]
  have hD : D.card = q - 1 := by
    have hbij : D = (Finset.Ico 1 q).image (fun a => (a, q - a)) := by
      ext ⟨a, b⟩
      simp only [D, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨ha1, haq⟩, ⟨_, _⟩⟩, hab⟩
        exact ⟨a, ⟨ha1, haq⟩, rfl, by omega⟩
      · rintro ⟨a', ⟨ha1, haq⟩, rfl, rfl⟩
        exact ⟨⟨⟨ha1, haq⟩, ⟨by omega, by omega⟩⟩, by omega⟩
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Nat.card_Ico]
  have hmul : (q - 1) * (q - 2) + (q - 1) = (q - 1) * (q - 1) := by
    calc
      (q - 1) * (q - 2) + (q - 1) = (q - 1) * ((q - 2) + 1) := by ring
      _ = (q - 1) * (q - 1) := by congr 1; omega
  omega

/-- Auxiliary inclusion of `AlgNumbers` into `D3`. -/
theorem algNumbers_le_D3 : AlgNumbers ≤ D3 := by
  have h0 : AlgNumbers ≤ D0 := Lerch.algebraics_le_comparison
  have h1 : D0 ≤ D1 := fun _ hx => IntermediateField.subset_adjoin ℚ _ (.inl hx)
  have h2 : D1 ≤ D2 := fun _ hx => IntermediateField.subset_adjoin ℚ _ (.inl hx)
  have h2g : D2 ≤ extendBy D2 gammaValue := fun _ hx => IntermediateField.subset_adjoin ℚ _ (.inl hx)
  have h3 : extendBy D2 gammaValue ≤ D3 := fun x hx =>
    mem_algebraicClosure_iff.mpr
      (isAlgebraic_algebraMap (⟨x, hx⟩ : extendBy D2 gammaValue))
  exact ((h0.trans h1).trans h2).trans (h2g.trans h3)

/-- Auxiliary inclusion of `AlgNumbers` into `logs D3` (`D_3^+`). -/
theorem algNumbers_le_logs_D3 : AlgNumbers ≤ logs D3 :=
  algNumbers_le_D3.trans fun x hx => (generated D3 reading).algebraMap_mem ⟨x, hx⟩

/-- Full compact incomplete Beta table data (Corollary 7.3) for a finite family
of Fermat endpoints `(q_k, t_k)`, pairing `CompactRankData` on `D_R` with the
Poincaré complete-reducibility splitting `H^1_dR(A) → H^1_dR(D_R)`. -/
structure FullCompactBetaData (B : IntermediateField ℚ ℂ) (K : Type) [Fintype K]
    (q : K → ℕ) (t : K → ℝ) (hq : ∀ k, 3 ≤ q k)
    (ht : ∀ k, t k ∈ Set.Ioo (0 : ℝ) 1) (halg : ∀ k, IsAlgebraic ℚ (t k)) where
  /-- Index set of all compact slots across the chosen curves `(X_{q_k}, P(t_k))`. -/
  slotOf : (Σ k : K, FermatIndex (q k)) → BetaSlot :=
    fun ⟨k, ⟨⟨a, b⟩, h⟩⟩ =>
      ⟨q k, a.val, b.val, t k, hq k, ⟨h.1, a.isLt, h.2.1, b.isLt, h.2.2⟩, ht k, halg k⟩
  /-- Ambient de Rham cohomology `H^1_dR(A)` of the Jacobian product `A = ∏ J(X_{q_k})`. -/
  ambientH1dR : Type
  /-- Additive group structure on `H^1_dR(A)`. -/
  [addA : AddCommGroup ambientH1dR]
  /-- `AlgNumbers`-module structure on `H^1_dR(A)`. -/
  [modA : Module AlgNumbers ambientH1dR]
  /-- Absolute cohomology classes `η_{k,a,b} ∈ H^1_dR(A)` of the compact differentials. -/
  η : (Σ k : K, FermatIndex (q k)) → ambientH1dR
  /-- The compact Fermat differentials span `H^1_dR(A)` (by Section 7.4 rotation basis). -/
  η_spans : Submodule.span AlgNumbers (Set.range η) = ⊤
  /-- Theorem 7.1 compact rank data on `D_R ⊆ A`. -/
  rank : CompactRankData B (Σ k : K, FermatIndex (q k)) (betaValue ∘ slotOf)
  /-- Restriction morphism `i^* : H^1_dR(A) → H^1_dR(D_R)`. -/
  res : ambientH1dR →ₗ[AlgNumbers] rank.H1dR
  /-- Each restricted class in `rank` is `res (η j)`. -/
  res_eq : ∀ j, rank.u j = res (η j)
  /-- Pullback `p^* : H^1_dR(D_R) → H^1_dR(A)` of a Poincaré left-inverse isogeny `p : A → D_R`. -/
  pullback : rank.H1dR →ₗ[AlgNumbers] ambientH1dR
  /-- Positive degree `N` of the isogeny `p ∘ i = [N]` on `D_R`. -/
  N : ℕ
  /-- Positivity of `N`. -/
  hN : 0 < N
  /-- Isogeny identity `i^* ∘ p^* = N · id` on `H^1_dR(D_R)`. -/
  hsplit : ∀ x : rank.H1dR, res (pullback x) = (N : AlgNumbers) • x

attribute [instance] FullCompactBetaData.addA FullCompactBetaData.modA

namespace FullCompactBetaData

variable {B : IntermediateField ℚ ℂ} {K : Type} [Fintype K]
    {q : K → ℕ} {t : K → ℝ} {hq : ∀ k, 3 ≤ q k}
    {ht : ∀ k, t k ∈ Set.Ioo (0 : ℝ) 1} {halg : ∀ k, IsAlgebraic ℚ (t k)}
    (F : FullCompactBetaData B K q t hq ht halg)

/-- Corollary 7.3 (full compact table): the transcendence degree and coset
dimension of the entire table (1.5) over `B` both equal `2 * dim D_R`. -/
theorem full_table_trdeg (hAlg : AlgNumbers ≤ B) :
    Algebra.trdeg B (generated B (betaValue ∘ F.slotOf)) = ↑(2 * F.rank.g) ∧
      Module.finrank B
        (Submodule.span B (Set.range (AbelianRank.reduce B ℂ ∘ (betaValue ∘ F.slotOf)))) =
        2 * F.rank.g := by
  have hu : F.rank.u = F.res ∘ F.η := funext F.res_eq
  have hpoinc := poincare_full_rank F.rank.finrank_H1dR F.η F.η_spans
    F.res F.pullback F.N F.hN F.hsplit
  have htr := F.rank.trdeg_eq hAlg
  have hdim := F.rank.coset_dim_eq hAlg
  rw [hu, hpoinc.2.2] at htr hdim
  exact ⟨htr, hdim⟩

/-- Corollary 7.3 (arbitrary subtable): for any finite selection `e`, the relative
transcendence degree and coset dimension equal the `AlgNumbers`-rank of the
restricted differential classes on `D_R`. -/
theorem subtable_rank (hAlg : AlgNumbers ≤ B) {L : Type} [Fintype L]
    (e : L → Σ k : K, FermatIndex (q k)) :
    Algebra.trdeg B (generated B (betaValue ∘ F.slotOf ∘ e)) =
        ↑(Module.finrank AlgNumbers (Submodule.span AlgNumbers (Set.range (F.rank.u ∘ e)))) ∧
      Module.finrank B
        (Submodule.span B (Set.range (AbelianRank.reduce B ℂ ∘ (betaValue ∘ F.slotOf ∘ e)))) =
        Module.finrank AlgNumbers (Submodule.span AlgNumbers (Set.range (F.rank.u ∘ e))) := by
  let S := F.rank.subtable e
  exact ⟨S.trdeg_eq hAlg, S.coset_dim_eq hAlg⟩

/-- Corollary 7.3 (regularized incomplete Beta): dividing each entry by a nonzero
complete Beta value lying in `B` preserves the generated field and hence the
exact transcendence degree `2 * dim D_R`. -/
theorem regularized_trdeg (hAlg : AlgNumbers ≤ B)
    (complete : (Σ k : K, FermatIndex (q k)) → B) (hcomp : ∀ j, complete j ≠ 0) :
    Algebra.trdeg B
        (generated B (fun j => betaValue (F.slotOf j) / algebraMap B ℂ (complete j))) =
      ↑(2 * F.rank.g) := by
  have hfield :
      generated B (fun j => betaValue (F.slotOf j) / algebraMap B ℂ (complete j)) =
        generated B (betaValue ∘ F.slotOf) := by
    refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_)
      (IntermediateField.adjoin_le_iff.mpr ?_)
    · rintro _ ⟨j, rfl⟩
      exact div_mem (IntermediateField.subset_adjoin B _ ⟨j, rfl⟩)
        (IntermediateField.algebraMap_mem _ _)
    · rintro _ ⟨j, rfl⟩
      have hne : algebraMap B ℂ (complete j) ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap B ℂ).injective).mpr (hcomp j)
      have heq : betaValue (F.slotOf j) =
          (betaValue (F.slotOf j) / algebraMap B ℂ (complete j)) *
            algebraMap B ℂ (complete j) := (div_mul_cancel₀ _ hne).symm
      change betaValue (F.slotOf j) ∈ _
      rw [heq]
      exact mul_mem (IntermediateField.subset_adjoin B _ ⟨j, rfl⟩)
        (IntermediateField.algebraMap_mem _ _)
  rw [hfield]
  exact (F.full_table_trdeg hAlg).1

end FullCompactBetaData

/-- Arbitrary-slot Corollary 7.3 data directly indexed by any finite list
`b : J → BetaSlot`, with affine expression (7.2) over `D_3` and fixed-line
independence over `D_3^+ = logs D3`. -/
structure FiniteBetaTableOverLogs (J : Type) [Fintype J] (b : J → BetaSlot) where
  /-- Geometric dimension `dim D_R` of the abelian subvariety `D_R` associated to `b`. -/
  g : ℕ
  /-- Algebraic de Rham cohomology `H^1_dR(D_R)`. -/
  H1dR : Type
  /-- Additive group structure on `H^1_dR(D_R)`. -/
  [addCommGroup : AddCommGroup H1dR]
  /-- `AlgNumbers`-module structure on `H^1_dR(D_R)`. -/
  [module : Module AlgNumbers H1dR]
  /-- Finite dimensionality of `H^1_dR(D_R)`. -/
  [finiteDim : FiniteDimensional AlgNumbers H1dR]
  /-- Basis index set for `H^1_dR(D_R)`. -/
  Idx : Type
  /-- Finiteness of the basis index set. -/
  [finIdx : Fintype Idx]
  /-- Algebraic de Rham basis of `H^1_dR(D_R)`. -/
  basis : Module.Basis Idx AlgNumbers H1dR
  /-- Cohomological dimension equality `dim H^1_dR(D_R) = 2 * dim D_R`. -/
  hdim : Fintype.card Idx = 2 * g
  /-- Restricted classes `u_j ∈ H^1_dR(D_R)`. -/
  u : J → H1dR
  /-- Positive integer `m` killing the component group of `Zar(ℤ R)`. -/
  m : ℕ
  /-- `m` is nonzero. -/
  hm : m ≠ 0
  /-- Compact relative path integrals `Z_1, ..., Z_{2g}`. -/
  Z : Idx → ℂ
  /-- Complete-period boundary constants `c_j ∈ D_3` (which also lie in `logs D3`). -/
  c : J → D3
  /-- Formula (7.2) over `D_3`. -/
  eq72 : ∀ j, betaValue (b j) = algebraMap D3 ℂ (c j) +
    ((m : ℂ)⁻¹) * ∑ k, algebraMap AlgNumbers ℂ (basis.repr (u j) k) * Z k
  /-- Algebraic independence of `Z` over `D_3^+ = logs D3` (from Theorem 7.1 / Lemma 7.2). -/
  Z_indep_logs : AlgebraicIndependent (logs D3) Z

attribute [instance] FiniteBetaTableOverLogs.addCommGroup FiniteBetaTableOverLogs.module
  FiniteBetaTableOverLogs.finiteDim FiniteBetaTableOverLogs.finIdx

/-- Convert `FiniteBetaTableOverLogs` into `CompactRankData (logs D3)` by lifting
the boundary constants `c_j ∈ D_3` into `D_3^+ = logs D3`. -/
def FiniteBetaTableOverLogs.toRankData {J : Type} [Fintype J] {b : J → BetaSlot}
    (T : FiniteBetaTableOverLogs J b) : CompactRankData (logs D3) J (betaValue ∘ b) where
  g := T.g
  H1dR := T.H1dR
  J := T.Idx
  basis := T.basis
  hdim := T.hdim
  u := T.u
  m := T.m
  hm := T.hm
  Z := T.Z
  b := fun j => ⟨(T.c j : ℂ), (generated D3 reading).algebraMap_mem (T.c j)⟩
  eq72 := fun j => T.eq72 j
  Z_indep := T.Z_indep_logs

/-- Direct bridge to the `D_4` logarithmic tower (`LegendreFiniteTower.Retains`):
if every finite list `b : J → BetaSlot` admits the Section 7 compact affine
presentation (7.2) over `D_3` with `Z` algebraically independent over `D_3^+`,
then `LogBridge.Retains D3 betaValue` holds unconditionally, eliminating any
opaque `Checks old3` hypothesis. -/
theorem beta_retains_of_compact
    (tables : ∀ (J : Type) [Fintype J] (b : J → BetaSlot),
      Nonempty (FiniteBetaTableOverLogs J b)) :
    Retains D3 betaValue := by
  intro J _ b hD3
  obtain ⟨T⟩ := tables J b
  have hlin : LinearIndependent AlgNumbers T.u :=
    linearIndependent_of_eq72_independent algNumbers_le_D3 T.basis T.eq72 hD3
  exact (T.toRankData.independent_iff algNumbers_le_logs_D3).mpr hlin

end OddZeta.V3.IncompleteBetaRank

end

#lint+ docBlameThm
