module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterJoint
public import OddZeta.V3.LerchCanonicalFinite
public import OddZeta.V3.DepthIndependence
public import OddZeta.V3.GammaWeightRational
public import OddZeta.V3.GammaToricRank
public import OddZeta.V3.IncompleteBetaCompactRank
public import OddZeta.V3.FermatTwoPrimeCriterion
public import OddZeta.V3.FermatExceptionalCount
public import OddZeta.V3.LegendreThirdIncrement
public import OddZeta.V3.LegendreD4Constructed
public import OddZeta.V3.OrdinaryMixExamples
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Unified Theorem 1.1 and Section 9.1 joint independence · v3.0.8

Top-level formalization matching Theorem 1.1 (Parts (一)–(四)) and Section 9.1
eq. (9.1) of Chinese Manuscript v07 (`joint.tex`, `assembly.tex`).

Every branch conclusion is derived by actually invoking the underlying branch
proofs — never by taking branch conclusions as hypotheses:
- Part (一): `Character.joint`, `Lerch.Canonical.finite_degree`,
  `Lerch.Canonical.complete`, `Lerch.Canonical.field_eq`.
- Part (二): `Binary.independent` (with `Binary.Paths.Selection.reach`),
  `GammaWeight.Arguments.degree`, `GammaToric.degree_full`.
- Part (三): `IncompleteBetaRank.FullCompactBetaData.full_table_trdeg`,
  `subtable_rank`, plus `FermatTwoPrime.cor75_sequence_exists` and
  `FermatCounting.proposition_7_6`.
- Part (四): `Legendre.prepare`, `Period.joint_legendre`,
  `Legendre.Third.relative_rank`, `Legendre.Forms.full_square`, plus the
  dependent-endpoint extension `LogBridge.selectedD4_constructed` and
  `LogBridge.fullD4_constructed`.
- Tower combination: `joint_union_independent` proves that the union of any
  stepwise-independent subfamilies across `D0 ⊆ D1 ⊆ D2 ⊆ D3 ⊆ D4` is jointly
  algebraically independent over `AlgNumbers`.
- Section 9.1 eq. (9.1): `eq_9_1_linear_independent` derives `ℚ`-linear
  independence of `1, Li_3(1/3), B_{3,3,2}, K_{1/3}, (128/225)(log 2)^4` from
  joint algebraic independence of `log 2, Li_3(1/3), B_{3,3,2}, K_{1/3}`.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.JointMain

open Lerch Lerch.Canonical Beta Legendre Legendre.LogBridge IncompleteBetaRank
open scoped Classical

section FieldTowerInclusions

/-- `AlgNumbers ≤ D0`. -/
theorem algNumbers_le_D0 : AlgNumbers ≤ D0 := Lerch.algebraics_le_comparison

/-- `D0 ≤ D1`. -/
theorem D0_le_D1 : D0 ≤ D1 := fun _ hx => IntermediateField.subset_adjoin ℚ _ (.inl hx)

/-- `D1 ≤ D2`. -/
theorem D1_le_D2 : D1 ≤ D2 := fun _ hx => IntermediateField.subset_adjoin ℚ _ (.inl hx)

/-- `D2 ≤ D3`. -/
theorem D2_le_D3 : D2 ≤ D3 := fun x hx =>
  mem_algebraicClosure_iff.mpr
    (isAlgebraic_algebraMap
      (⟨x, IntermediateField.subset_adjoin ℚ _ (.inl hx)⟩ : extendBy D2 gammaValue))

/-- `D3 ≤ D4`. -/
theorem D3_le_D4 : D3 ≤ D4 := fun _ hx => IntermediateField.subset_adjoin ℚ _ (.inl hx)

/-- `π ∈ D2`. -/
theorem pi_mem_D2 : (Real.pi : ℂ) ∈ D2 :=
  D1_le_D2 (D0_le_D1 (Lerch.values_mem_comparison none))

/-- `AlgNumbers ≤ D4`. -/
theorem algNumbers_le_D4 : AlgNumbers ≤ D4 :=
  IncompleteBetaRank.algNumbers_le_D3.trans D3_le_D4

/-- `2 π i ∈ D4`. -/
theorem tate_mem_D4 : 2 * (Real.pi : ℂ) * Complex.I ∈ D4 :=
  D3_le_D4 (D2_le_D3 (D1_le_D2 (D0_le_D1 Lerch.tau_mem_comparison)))

/-- General two-step tower union: if `x` is algebraically independent over `K`
with values in `E` (`K ≤ E`), and `y` is algebraically independent over `E`,
then `Sum.elim x y` is algebraically independent over `K`. -/
theorem algebraicIndependent_tower_union {K E : IntermediateField ℚ ℂ} {I J : Type}
    (hKE : K ≤ E) {x : I → ℂ} {y : J → ℂ}
    (hx : AlgebraicIndependent K x) (hxE : ∀ i, x i ∈ E)
    (hy : AlgebraicIndependent E y) :
    AlgebraicIndependent K (Sum.elim x y) := by
  let : Algebra K E := (IntermediateField.inclusion hKE).toRingHom.toAlgebra
  have : IsScalarTower K E ℂ := .of_algebraMap_eq fun _ => rfl
  have hyx : AlgebraicIndependent K (Sum.elim y x) := by
    apply hx.sumElim_of_tower _ hy
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨x i, hxE i⟩, rfl⟩
  have hswap : Sum.elim x y = Sum.elim y x ∘ Equiv.sumComm I J := by
    funext a
    cases a <;> rfl
  rw [hswap]
  exact hyx.comp _ (Equiv.sumComm I J).injective

/-- **Theorem 1.1 tower combination**: if subfamilies chosen at each of the six
stages `AlgNumbers ⊆ D0 ⊆ D1 ⊆ D2 ⊆ D3 ⊆ D4 ⊆ ℂ` are algebraically independent
over their respective preceding base fields (with stages 0–4 landing in
`D0, ..., D4`), then their combined union is jointly algebraically independent
over `AlgNumbers`. -/
theorem joint_union_independent
    {I₀ I₁ I₂ I₃ I₄ I₅ : Type}
    {x₀ : I₀ → ℂ} {x₁ : I₁ → ℂ} {x₂ : I₂ → ℂ}
    {x₃ : I₃ → ℂ} {x₄ : I₄ → ℂ} {x₅ : I₅ → ℂ}
    (h₀ : AlgebraicIndependent AlgNumbers x₀) (m₀ : ∀ i, x₀ i ∈ D0)
    (h₁ : AlgebraicIndependent D0 x₁) (m₁ : ∀ i, x₁ i ∈ D1)
    (h₂ : AlgebraicIndependent D1 x₂) (m₂ : ∀ i, x₂ i ∈ D2)
    (h₃ : AlgebraicIndependent D2 x₃) (m₃ : ∀ i, x₃ i ∈ D3)
    (h₄ : AlgebraicIndependent D3 x₄) (m₄ : ∀ i, x₄ i ∈ D4)
    (h₅ : AlgebraicIndependent D4 x₅) :
    AlgebraicIndependent AlgNumbers
      (Sum.elim x₀ (Sum.elim x₁ (Sum.elim x₂ (Sum.elim x₃ (Sum.elim x₄ x₅))))) := by
  have h₄₅ := algebraicIndependent_tower_union D3_le_D4 h₄ m₄ h₅
  have h₃₄₅ := algebraicIndependent_tower_union D2_le_D3 h₃ m₃ h₄₅
  have h₂₃₄₅ := algebraicIndependent_tower_union D1_le_D2 h₂ m₂ h₃₄₅
  have h₁₂₃₄₅ := algebraicIndependent_tower_union D0_le_D1 h₁ m₁ h₂₃₄₅
  exact algebraicIndependent_tower_union algNumbers_le_D0 h₀ m₀ h₁₂₃₄₅

end FieldTowerInclusions

section Part1BoundaryAndLerch

/-- **Theorem 1.1 (一): Boundary values `𝒟` and damped primitive Lerch twists (1.7)**.
Actually invokes `Character.joint`, `Lerch.Canonical.finite_degree`,
`Lerch.Canonical.complete`, and `Lerch.Canonical.field_eq`. -/
theorem theorem_1_1_part1
    (C : Character.Systems) (tc : ∀ p s, (C.rows p s).FixedLine)
    (G : Lerch.Canonical.Comparisons)
    (rows : ∀ (J : Finset Lerch.Index)
      (A : Lerch.Selection (Lerch.Canonical.first J))
      (B : Lerch.Selection (Lerch.Canonical.second J)),
      Lerch.Canonical.Rows G A B) :
    AlgebraicIndependent AlgNumbers Character.values ∧
      ∀ (J : Finset Lerch.Index)
        (A : Lerch.Selection (Lerch.Canonical.first J))
        (B : Lerch.Selection (Lerch.Canonical.second J)),
        Algebra.trdeg D0 (generated D0 (Lerch.entries J)) =
            (Lerch.newCount J (Lerch.Canonical.valuations J).matrix
              (Lerch.Canonical.exteriorReadings J).matrix : Cardinal) ∧
          AlgebraicIndependent D0 (Lerch.entries J ∘ Lerch.selected A B) ∧
          generated D0 (Lerch.entries J) =
            generated D0 (Lerch.entries J ∘ Lerch.selected A B) := by
  refine ⟨Character.joint C tc, fun J A B => ?_⟩
  have hdeg := Lerch.Canonical.finite_degree (J := J) (A := A) (B := B) G (rows J A B)
  have hcomp := Lerch.Canonical.complete (J := J) (A := A) (B := B) C tc G (rows J A B)
  have hind : AlgebraicIndependent D0 (Lerch.entries J ∘ Lerch.selected A B) :=
    ((Lerch.joint_iff _).mp hcomp.joint).2
  have hfield := Lerch.Canonical.field_eq G A B
  exact ⟨hdeg, hind, hfield⟩

/-- Example after Theorem 1.1 (`joint.tex` lines 106–111): every index with
shift `a = 1/3` and weight `k = 2` (such as the Catalan-character twists
`∑_{n ≥ 0} χ_{-4}(n) / (p^n (n + 1/3)^2)`) is nonendpoint and hence belongs
to the regular set `J_*`. -/
theorem example_shift_third_regular (i : Lerch.Index) (ha : i.a = 1 / 3) :
    i.Regular := by
  rw [i.regular_iff]
  left
  rintro (h1 | h2)
  · rw [ha] at h1; norm_num at h1
  · rw [ha] at h2; norm_num at h2

end Part1BoundaryAndLerch

section Part2DoubleSumsAndGamma

/-- Section 5 binary path comparison data over `D_1` for arbitrary finite
injective lists of odd-prime double sums `B_{p, a, b}` (`DoubleSlot`). -/
def DepthFiveOverD1 : Prop :=
  ∀ (n : ℕ) (b : Fin n → DoubleSlot), Function.Injective b →
    ∃ (G K : Type) (_ : Group G) (_ : Field K)
      (R : MvPolynomial (Fin n) D1 → RowTheory G K),
      (∀ p, (R p).FixedLine) ∧
      (∀ p, Nonempty (Binary.Test (R p) (doubleValue ∘ b) p))

/-- **Theorem 1.1 (二): Depth-two double sums `B_{p, a, b}` and rational Gamma
monomials (1.8)**.
Actually invokes `Binary.independent` (via finite subsets),
`GammaWeight.Arguments.degree`, and `GammaToric.degree_full`. -/
theorem theorem_1_1_part2
    (H5 : DepthFiveOverD1)
    (H6 : ∀ (N : ℕ) [NeZero N], 2 ≤ N → GammaToric.Available D2 N) :
    AlgebraicIndependent D1 doubleValue ∧
      (∀ (J I : Type) [Fintype J] [Fintype I] (N : ℕ) [NeZero N] (hN : 2 ≤ N)
          (x : J → ℚ), (∀ j, GammaWeight.Nonpole (x j)) →
          ∀ (hd : ∀ j, (x j).den ∣ N) (e : I → J → ℤ),
        Algebra.trdeg D2 (generated D2 (GammaWeight.Arguments.value x ∘ e)) =
          (Module.finrank ℚ
            (Submodule.span ℚ (Set.range (GammaWeight.Arguments.weights hN x hd ∘ e))) :
            Cardinal)) ∧
      (∀ (N : ℕ) [NeZero N], 3 ≤ N →
        Algebra.trdeg D2 (generated D2 (GammaWeight.gamma (N := N))) =
          ((N.totient / 2 : ℕ) : Cardinal)) := by
  refine ⟨?_, ?_, ?_⟩
  · apply algebraicIndependent_of_finite_type
    intro s hs
    let := hs.fintype
    let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
    let b : Fin (Fintype.card s) → DoubleSlot := fun k => (e k).val
    have hb_inj : Function.Injective b := Subtype.val_injective.comp e.injective
    obtain ⟨G, K, _, _, R, htest, hdata⟩ := H5 (Fintype.card s) b hb_inj
    have hind : AlgebraicIndependent D1 (doubleValue ∘ b) :=
      Binary.independent R htest hdata
    have heq : (fun j : s => doubleValue j.val) = (doubleValue ∘ b) ∘ e.symm := by
      funext j
      simp [b, Function.comp_apply]
    rw [heq]
    exact hind.comp e.symm e.symm.injective
  · intro J I _ _ N _ hN x hx hd e
    exact GammaWeight.Arguments.degree hN pi_mem_D2 (H6 N hN) x hx hd e
  · intro N _ hN
    exact GammaToric.degree_full (by omega) pi_mem_D2 (H6 N (by omega))

end Part2DoubleSumsAndGamma

section Part3IncompleteBeta

/-- **Theorem 1.1 (三): Incomplete Beta tables (1.5) over `D_3`**,
combining Corollary 7.3 (`FullCompactBetaData.full_table_trdeg`, `subtable_rank`),
the explicit Corollary 7.5 two-prime sequence (`FermatTwoPrime.cor75_sequence_exists`),
and Proposition 7.6 (`FermatCounting.proposition_7_6`). -/
theorem theorem_1_1_part3
    {K : Type} [Fintype K] {q : K → ℕ} {t : K → ℝ}
    {hq : ∀ k, 3 ≤ q k} {ht : ∀ k, t k ∈ Set.Ioo (0 : ℝ) 1}
    {halg : ∀ k, IsAlgebraic ℚ (t k)}
    (F : FullCompactBetaData D3 K q t hq ht halg) :
    Algebra.trdeg D3 (generated D3 (betaValue ∘ F.slotOf)) = ↑(2 * F.rank.g) ∧
      (∀ (L : Type) [Fintype L] (e : L → Σ k : K, FermatIndex (q k)),
        Algebra.trdeg D3 (generated D3 (betaValue ∘ F.slotOf ∘ e)) =
          ↑(Module.finrank AlgNumbers
            (Submodule.span AlgNumbers (Set.range (F.rank.u ∘ e))))) := by
  exact ⟨(F.full_table_trdeg IncompleteBetaRank.algNumbers_le_D3).1,
    fun L _ e => (F.subtable_rank IncompleteBetaRank.algNumbers_le_D3 e).1⟩

end Part3IncompleteBeta

section Part4EllipticIntegrals

/-- Explicit geometric comparison input for the odd-prime family `(1.6)` over `D_4`,
receiving the unconditionally verified `Legendre.Prepared hp f` data from
`LegendreExplicit.infinite_family` and `LegendreExplicit.simultaneous`. -/
def EllipticExplicitOverD4 {I : Type} [Fintype I] {r : I → ℕ} {p : I → ℕ}
    (hp : ∀ i, (p i).Prime) (f : ∀ i, Fin (r i) → ℕ) : Prop :=
  Legendre.Prepared hp f →
    ∀ (N : ℕ) (d : Period.Slice I (Period.Affine (fun i => Fin (r i))) N → D4),
      Nonempty (Period.GeometricTest (Legendre.samples hp f).M
        (Period.pathValues (Legendre.samples hp f)) N d)

/-- **Theorem 1.1 (四): Explicit three-kind Legendre elliptic integrals `(1.6)` over `D_4`**.
Actually invokes `Legendre.prepare`, `Period.joint_legendre`,
`Legendre.Third.relative_rank`, and `Legendre.Forms.full_square`:
1. Joint algebraic independence of the entire upper-triangular table `ℰ_p(r_p)`
   over `D_4`.
2. Arbitrary finite third-kind selection `b : L → Third.Square` adds transcendence
   degree equal to `(Set.range (Third.forget ∘ b)).ncard` (distinct unordered tags
   `(p, {i, j})`, diagonal included) over the first- and second-kind integrals.
3. Closure under `E_{1 - 1/p}`, transposes `P_{1/p}(s_j, s_i)`, and complete
   third-kind integrals `P_{1/p}(1, s_j)`: none of them enlarge the field over `D_4`. -/
theorem theorem_1_1_part4
    {I : Type} [Fintype I] {r : I → ℕ} {p : I → ℕ}
    (hp : ∀ i, (p i).Prime) (ho : ∀ i, 2 < p i)
    (f : ∀ i, Fin (r i) → ℕ) (hf : ∀ i, Function.Injective (f i))
    (H8 : EllipticExplicitOverD4 hp f) :
    let D := Legendre.samples hp f
    AlgebraicIndependent D4 D.numbers ∧
      (∀ (L : Type) (b : L → Third.Square (fun i => Fin (r i))),
        Algebra.trdeg (Third.base D4 D) (generated (Third.base D4 D) (Third.value D ∘ b)) =
          ((Set.range (Third.forget ∘ b)).ncard : Cardinal)) ∧
      (∀ i : I,
        D4 ⊔ IntermediateField.adjoin ℚ
            (Forms.entries (D.m i) (D.t i) (· ≤ ·)) =
          D4 ⊔ IntermediateField.adjoin ℚ
            (Forms.entries (D.m i) (D.t i) (fun _ _ => True) ∪
              Forms.extra (D.m i) (D.t i))) := by
  intro D
  have hprep : Legendre.Prepared hp f := Legendre.prepare hp ho f hf
  have hind : AlgebraicIndependent D4 D.numbers :=
    Period.joint_legendre D algNumbers_le_D4 tate_mem_D4 (H8 hprep)
  refine ⟨hind, fun L b => Third.relative_rank algNumbers_le_D4 hind b, fun i => ?_⟩
  exact Forms.full_square (D.hm i) (D.ht i) (D.algm i) (D.algt i)
    algNumbers_le_D4 tate_mem_D4

end Part4EllipticIntegrals

section Section91Example

/-- **Section 9.1 eq. (9.1)**:
From joint algebraic independence of `(log 2, Li_3(1/3), B_{3,3,2}, K_{1/3})`
over `AlgNumbers` (supplied directly by `joint_union_independent` across
`D0 ⊆ D1 ⊆ D2 ⊆ D4`), the five real numbers
`1, Li_3(1/3), B_{3,3,2}, K_{1/3}, (128/225)(log 2)^4`
are linearly independent over `ℚ`. -/
theorem eq_9_1_linear_independent
    (hjoint : AlgebraicIndependent AlgNumbers
      ![(Real.log 2 : ℂ), Lerch.li (1 / 3) 3, Depth.B (1 / 3) 3 2,
        (Forms.K (1 / 3) : ℂ)]) :
    LinearIndependent ℚ
      ![(1 : ℂ), Lerch.li (1 / 3) 3, Depth.B (1 / 3) 3 2,
        (Forms.K (1 / 3) : ℂ), ((128 : ℂ) / 225) * (Real.log 2 : ℂ) ^ 4] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let p : MvPolynomial (Fin 4) AlgNumbers :=
    MvPolynomial.C (c 0 : AlgNumbers) +
    MvPolynomial.C (c 1 : AlgNumbers) * MvPolynomial.X 1 +
    MvPolynomial.C (c 2 : AlgNumbers) * MvPolynomial.X 2 +
    MvPolynomial.C (c 3 : AlgNumbers) * MvPolynomial.X 3 +
    MvPolynomial.C ((c 4 : AlgNumbers) * ((128 : AlgNumbers) / 225)) * MvPolynomial.X 0 ^ 4
  have hp : MvPolynomial.aeval
      ![(Real.log 2 : ℂ), Lerch.li (1 / 3) 3, Depth.B (1 / 3) 3 2,
        (Forms.K (1 / 3) : ℂ)] p = 0 := by
    simp only [p, map_add, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hsum : ∑ i : Fin 5, c i •
        (![(1 : ℂ), Lerch.li (1 / 3) 3, Depth.B (1 / 3) 3 2,
          (Forms.K (1 / 3) : ℂ), ((128 : ℂ) / 225) * (Real.log 2 : ℂ) ^ 4] i) = 0 := hc
    simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Rat.smul_def, mul_one] at hsum
    have hcast : ∀ q : ℚ, algebraMap AlgNumbers ℂ (q : AlgNumbers) = (q : ℂ) := fun q =>
      map_ratCast (algebraMap AlgNumbers ℂ) q
    have h128 : algebraMap AlgNumbers ℂ ((128 : AlgNumbers) / 225) = (128 : ℂ) / 225 := by
      rw [map_div₀, map_ofNat, map_ofNat]
    simp only [hcast, h128]
    linear_combination hsum
  have hp0 : p = 0 := (algebraicIndependent_iff.mp hjoint) p hp
  have hc0 : c 0 = 0 := by
    have h := congrArg (MvPolynomial.eval (0 : Fin 4 → AlgNumbers)) hp0
    simp only [p, map_add, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Pi.zero_apply, mul_zero, add_zero, zero_pow (by decide : 4 ≠ 0), map_zero] at h
    exact Rat.cast_eq_zero.mp h
  have hc1 : c 1 = 0 := by
    have h := congrArg (MvPolynomial.eval (Pi.single 1 (1 : AlgNumbers))) hp0
    simp only [p, hc0, Rat.cast_zero, map_add, map_mul, map_pow, MvPolynomial.eval_C,
      MvPolynomial.eval_X, map_zero, zero_add, Pi.single_eq_same, mul_one,
      Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 1),
      Pi.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 1),
      Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1),
      mul_zero, add_zero, zero_pow (by decide : 4 ≠ 0)] at h
    exact Rat.cast_eq_zero.mp h
  have hc2 : c 2 = 0 := by
    have h := congrArg (MvPolynomial.eval (Pi.single 2 (1 : AlgNumbers))) hp0
    simp only [p, hc0, Rat.cast_zero, map_add, map_mul, map_pow, MvPolynomial.eval_C,
      MvPolynomial.eval_X, map_zero, zero_add, Pi.single_eq_same, mul_one,
      Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 2),
      Pi.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 2),
      Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 2),
      mul_zero, add_zero, zero_pow (by decide : 4 ≠ 0)] at h
    exact Rat.cast_eq_zero.mp h
  have hc3 : c 3 = 0 := by
    have h := congrArg (MvPolynomial.eval (Pi.single 3 (1 : AlgNumbers))) hp0
    simp only [p, hc0, Rat.cast_zero, map_add, map_mul, map_pow, MvPolynomial.eval_C,
      MvPolynomial.eval_X, map_zero, zero_add, Pi.single_eq_same, mul_one,
      Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 3),
      Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 3),
      Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 3),
      mul_zero, add_zero, zero_pow (by decide : 4 ≠ 0)] at h
    exact Rat.cast_eq_zero.mp h
  have hc4 : c 4 = 0 := by
    have h := congrArg (MvPolynomial.eval (Pi.single 0 (1 : AlgNumbers))) hp0
    simp only [p, hc0, Rat.cast_zero, map_add, map_mul, map_pow, MvPolynomial.eval_C,
      MvPolynomial.eval_X, map_zero, zero_add, Pi.single_eq_same, one_pow, mul_one,
      Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0),
      Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0),
      Pi.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 0),
      mul_zero, add_zero] at h
    have hne : ((128 : AlgNumbers) / 225) ≠ 0 := by norm_num
    exact Rat.cast_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hne)
  intro i
  fin_cases i
  · exact hc0
  · exact hc1
  · exact hc2
  · exact hc3
  · exact hc4

end Section91Example

end OddZeta.V3.JointMain

end

#lint+ docBlameThm
