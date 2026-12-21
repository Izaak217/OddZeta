module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreFiniteTower
public import OddZeta.V3.GammaWeightFamily
public import OddZeta.V3.GammaWeightRational
public import OddZeta.V3.OrdinaryMixDepthSeries
public import OddZeta.V3.IncompleteBetaStep

/-! # The numerical fields of Sections 1 and 8, v3.0.8

Use the primitive twists, actual double series, rational Gamma nonpoles
and the compact Fermat slots. Only D3 is algebraically closed.
-/

@[expose] public section
noncomputable section
namespace OddZeta.V3.Legendre.LogBridge

open Lerch Beta
open scoped Classical

/-- The boundary family (1.1). -/
abbrev D0 := comparisonField

/-- All damped observations, including reducible ones. -/
def D1 := extendBy D0 Lerch.Index.value

/-- A slot of the double sum in Section 5. -/
structure DoubleSlot where
  /-- Damping prime. -/
  p : Nat.Primes
  /-- Outer order. -/
  a : ℕ
  /-- Inner order. -/
  b : ℕ
  /-- The binary path theorem uses odd primes. -/
  odd : Odd p.val
  /-- Strict weight range. -/
  orders : 2 ≤ b ∧ b < a

/-- The actual double series. -/
def doubleValue (j : DoubleSlot) := Depth.B (1 / (j.p.val : ℂ)) j.a j.b

/-- Adjoin the whole depth-two family. -/
def D2 := extendBy D1 doubleValue

/-- The rational nonpoles include positive integral arguments. -/
abbrev RationalSlot := {x : ℚ // GammaWeight.Nonpole x}

/-- Actual Gamma evaluation. -/
def gammaValue (j : RationalSlot) := Complex.Gamma (j.val : ℂ)

/-- The relative algebraic closure is taken inside the complex numbers. -/
def D3 := (algebraicClosure (extendBy D2 gammaValue) ℂ).restrictScalars ℚ

/-- One entry of (1.5), including the endpoint and level. -/
structure BetaSlot where
  /-- Fermat level. -/
  q : ℕ
  /-- First numerator. -/
  a : ℕ
  /-- Second numerator. -/
  b : ℕ
  /-- Positive real branch. -/
  t : ℝ
  /-- Allowed levels. -/
  level : 3 ≤ q
  /-- Compact characters only. -/
  compact : 1 ≤ a ∧ a < q ∧ 1 ≤ b ∧ b < q ∧ a + b ≠ q
  /-- The path ends strictly inside the interval. -/
  inside : t ∈ Set.Ioo (0 : ℝ) 1
  /-- Endpoint arithmetic. -/
  alg : IsAlgebraic ℚ t

/-- Numerical incomplete Beta integrals, without a complete-period factor. -/
def betaValue (j : BetaSlot) :=
  IncompleteBeta.entry (j.a / (j.q : ℚ)) (j.b / (j.q : ℚ)) j.t

/-- The union of all finite tables in (1.5), adjoined to D3. -/
def D4 := extendBy D3 betaValue

/-- Weight one was already included in the starting logarithmic comparison. -/
theorem d1_eq : D1 = extendBy baseField Lerch.Index.value := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro z (hz | hz)
    · exact IntermediateField.subset_adjoin ℚ _ (.inl (comparison_le hz))
    exact IntermediateField.subset_adjoin ℚ _ (.inr hz)
  have hb : baseField ≤ D1 := by
    rw [baseField,IntermediateField.restrictScalars_adjoin]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro z (hz | ⟨i,rfl⟩)
    · exact IntermediateField.subset_adjoin ℚ _ (.inl (algebraics_le_comparison hz))
    rcases i with i | i
    · exact IntermediateField.subset_adjoin ℚ _ (.inl (values_mem_comparison i))
    exact IntermediateField.subset_adjoin ℚ _ (.inr ⟨i.val,rfl⟩)
  apply IntermediateField.adjoin_le_iff.mpr
  rintro z (hz | hz)
  · exact hb hz
  exact IntermediateField.subset_adjoin ℚ _ (.inr hz)

/-- The Gamma step needs only a lower comparison after adding logarithms.
The upper bound over the original field is unconditional once pi is old. -/
theorem gamma_retains {E : IntermediateField ℚ ℂ} (hp : (Real.pi : ℂ) ∈ E)
    (packets : ∀ (N : ℕ) [NeZero N], 3 ≤ N → GammaToric.Available (logs E) N) :
    Retains E gammaValue := by
  intro J _ b h
  let x : J → ℚ := fun j => (b j).val
  have hx : ∀ j, GammaWeight.Nonpole (x j) := fun j => (b j).property
  obtain ⟨N,hn,hd⟩ := GammaWeight.common_level x
  have : NeZero N := ⟨by omega⟩
  let e : J → J → ℤ := fun i j => if i = j then 1 else 0
  have he : GammaWeight.Arguments.value x ∘ e = gammaValue ∘ b := by
    funext i
    simp [GammaWeight.Arguments.value,e,x,gammaValue]
  rw [← he] at h ⊢
  have hl : (Real.pi : ℂ) ∈ logs E :=
    (generated E reading).algebraMap_mem (⟨_,hp⟩ : E)
  have ha := (independent_iff_trdeg E _).mp h
  apply (independent_iff_trdeg (logs E) _).mpr
  refine le_antisymm (GammaWeight.Dist.generated_le _ _) ?_
  have htwo : 2 ≤ N := by omega
  rw [GammaWeight.Arguments.degree htwo hl (packets N hn) x hx hd e,← ha]
  exact GammaWeight.Arguments.degree_le htwo hp x hx hd e

/-- Each stage tests only the named old observations and actual logarithms.
No basis of the old coefficient field has to be supplied. -/
def Checks (S : Set ℂ) {J : Type} [Fintype J] (z : J → ℂ) : Prop :=
  ∀ (s : Finset (↥(S ∪ Set.range principal))) (n : ℕ) (y : J → ℕ),
    Products.Checked (Products.joint Subtype.val s z)
      (fun _ : Unit => Products.joint Subtype.val s (fun j => (y j : ℂ))) n

/-- The original first-order and boundary observations. -/
def old0 := Set.range baseValues

/-- The first-order entries in old0 may be repeated in the new range. -/
def old1 := old0 ∪ Set.range Lerch.Index.value

/-- Actual generators before relative algebraic closure. -/
def old3 := (old1 ∪ Set.range doubleValue) ∪ Set.range gammaValue

/-- Earlier raw observations suffice even when the old field has been
algebraically closed. The proof also changes principal logs to tensor readings. -/
theorem Checks.rows {S : Set ℂ} {E : IntermediateField ℚ ℂ}
    {J : Type} [Fintype J] {z : J → ℂ} (tests : Checks S z) (ht : Tower E)
    (he : E ≤ (algebraicClosure (IntermediateField.adjoin AlgNumbers S) ℂ).restrictScalars ℚ) :
    RowTests E z := by
  let A := ↥(S ∪ Set.range principal)
  let K := generated AlgNumbers ((↑) : A → ℂ)
  let L := (algebraicClosure K ℂ).restrictScalars ℚ
  refine ⟨A,Subtype.val,?_,tests⟩
  have hk : IntermediateField.adjoin AlgNumbers S ≤ K := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    exact IntermediateField.subset_adjoin AlgNumbers _ ⟨⟨x,.inl hx⟩,rfl⟩
  have hl : logs E ≤ L := by
    rw [logs_eq ht]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro x (hx|hx)
    · let F := IntermediateField.adjoin AlgNumbers S
      let : Algebra F K := (IntermediateField.inclusion hk).toRingHom.toAlgebra
      have : IsScalarTower F K ℂ := .of_algebraMap_eq fun _ => rfl
      have ha : IsAlgebraic F x := mem_algebraicClosure_iff.mp (he hx)
      exact mem_algebraicClosure_iff.mpr (ha.tower_top K)
    have hm : x ∈ K := IntermediateField.subset_adjoin AlgNumbers _ ⟨⟨x,.inr hx⟩,rfl⟩
    exact mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap (⟨x,hm⟩ : K))
  exact fun _ hx => mem_algebraicClosure_iff.mp (hl hx)

/-- Adding a range to the raw generators matches the numerical field step. -/
theorem raw_step {E : IntermediateField ℚ ℂ} {S : Set ℂ}
    (he : E ≤ (IntermediateField.adjoin AlgNumbers S).restrictScalars ℚ)
    {I : Type} (v : I → ℂ) :
    extendBy E v ≤ (IntermediateField.adjoin AlgNumbers (S ∪ Set.range v)).restrictScalars ℚ := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro x (hx|hx)
  · exact IntermediateField.adjoin.mono AlgNumbers S _ Set.subset_union_left (he hx)
  exact IntermediateField.subset_adjoin AlgNumbers _ (.inr hx)

/-- D1 is generated without arbitrary coefficients from the ambient field. -/
theorem raw_one : D1 ≤ (IntermediateField.adjoin AlgNumbers old1).restrictScalars ℚ := by
  rw [d1_eq]
  exact raw_step (S := old0) le_rfl _

/-- D3 is algebraic over the named generators used for the compact tests. -/
theorem raw_three :
    D3 ≤ (algebraicClosure (IntermediateField.adjoin AlgNumbers old3) ℂ).restrictScalars ℚ := by
  let E := extendBy D2 gammaValue
  let K := IntermediateField.adjoin AlgNumbers old3
  have hle : E ≤ K.restrictScalars ℚ := raw_step (raw_step raw_one doubleValue) gammaValue
  let : Algebra E K := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower E K ℂ := .of_algebraMap_eq fun _ => rfl
  intro x hx
  have ha : IsAlgebraic E x := mem_algebraicClosure_iff.mp hx
  exact mem_algebraicClosure_iff.mpr (ha.tower_top K)

/-- Finite comparison data at the four stages. No tower, infinite basis,
or independence over a logarithmically enlarged field is an input. -/
structure Presentations : Prop where
  /-- Section 4. The list has already been selected before adjoining logs. -/
  lerch : ∀ (J : Type) [Fintype J] (b : J → Lerch.Index),
    AlgebraicIndependent baseField (Lerch.Index.value ∘ b) →
    Checks old0 (Lerch.Index.value ∘ b)
  /-- Section 5. Distinct pairs of orders at odd primes. -/
  binary : ∀ (J : Type) [Fintype J] (b : J → DoubleSlot),
    Function.Injective b → Checks old1 (doubleValue ∘ b)
  /-- Section 6. Only the enlarged field needs the lower comparison. -/
  fermat : ∀ (N : ℕ) [NeZero N], 3 ≤ N → GammaToric.Available (extendBy D2 principal) N
  /-- Section 7. Selected compact observations from any finite table. -/
  beta : ∀ (J : Type) [Fintype J] (b : J → BetaSlot),
    AlgebraicIndependent D3 (betaValue ∘ b) → Checks old3 (betaValue ∘ b)

/-- Reconstruct the actual numerical tower from finite row presentations. -/
theorem towerD4 (h : Presentations) : Tower D4 := by
  have lift {E : IntermediateField ℚ ℂ} {S : Set ℂ}
      (a : E ≤ (IntermediateField.adjoin AlgNumbers S).restrictScalars ℚ) :
      E ≤ (algebraicClosure (IntermediateField.adjoin AlgNumbers S) ℂ).restrictScalars ℚ :=
    fun x hx => mem_algebraicClosure_iff.mpr
      (isAlgebraic_algebraMap (⟨x,a hx⟩ : IntermediateField.adjoin AlgNumbers S))
  have t1 : Tower D1 := by
    rw [d1_eq]
    exact Tower.start.extendByValues fun J _ b hb => ((h.lerch J b hb).rows .start (lift le_rfl)).free
  have t2 : Tower D2 :=
    t1.extendByValues fun J _ b hb =>
      ((h.binary J b hb.injective.of_comp).rows t1 (lift raw_one)).free
  have hp : (Real.pi : ℂ) ∈ D2 :=
    t2.le (comparison_le (values_mem_comparison none))
  have t3 : Tower D3 := (t2.extendByValues (gamma_retains hp (by rw [logs_eq t2]; exact h.fermat))).close
  exact t3.extendByValues fun J _ b hb => ((h.beta J b hb).rows t3 raw_three).free

end OddZeta.V3.Legendre.LogBridge
end

#lint+ docBlameThm
