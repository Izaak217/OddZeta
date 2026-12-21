module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionGood
public import OddZeta.V3.LevelMotionTests
public import OddZeta.V3.PeriodOldRow
public import OddZeta.V3.AbelianRankDimension
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # General rank formula on compact abelian subvarieties · v3.0.8

Internal formalization of Lemma 7.2 (compact specialization of the joint
Frobenius parity and Kummer translation theorem without central puncture
directions), the Zariski-density-to-evaluation-injectivity step (7.3),
the fixed-line lower bound for compact relative periods, Theorem 7.1
(formula (7.1), basis selection, affine-linear representation), and the
Poincaré complete-reducibility surjectivity step for Corollary 7.3.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.AbelianSubvariety

open Module Submodule GeneralMotion
open Frobenius (Scale Homogeneous Path band)
open Period (PairClosed OldRow Powers moments Fibre)
open Beta (generated independent_iff_trdeg)
open scoped Classical

section CompactLemma72

variable {Γ K X U M : Type} [Group Γ] [Field K]
    [AddCommGroup X] [Module K X]
    [AddCommGroup U] [Module K U]
    [AddCommGroup M] [Module K M]
    {ρ : Γ →* End K X} {x : Γ → X}
    {σ : Γ →* End K U} {μ : Γ →* End K M}

/-- Good-reduction Weil weight data at a single place for a compact
abelian variety (Lemma 7.2): no central puncture multiplier is required. -/
structure CompactGood (ρ : Γ →* End K X) (σ : Γ →* End K U) (μ : Γ →* End K M) where
  /-- The arithmetic Frobenius lift in the current subgroup. -/
  γ : Γ
  /-- Squared complex norm scale and residue field cardinality. -/
  W : Scale K
  /-- Weil weight 1 on the compact Tate module of the marked subvariety. -/
  marked : ∀ a, (ρ γ).HasEigenvalue a → W.size a = W.N
  /-- Weil weight 1 on every pure coefficient system. -/
  pure : ∀ a, (σ γ).HasEigenvalue a → W.size a = W.N
  /-- Even integral weights on the mixed Tate coefficient system. -/
  mixed : ∀ a, (μ γ).HasEigenvalue a → ∃ k : ℤ, W.size a = W.N ^ (2 * k)

namespace CompactGood

variable (G : CompactGood ρ σ μ)

/-- The compact marked summand has negative parity sign. -/
theorem compact : Homogeneous G.W (ρ G.γ) (-1) :=
  fun a ha => G.W.pure (G.marked a ha)

/-- The joint old pure and mixed coefficient action has central parity sign (-1, 1). -/
theorem old [IsAlgClosed K] [FiniteDimensional K U] [FiniteDimensional K M] :
    Path G.W (fun n => ((σ.prod μ) G.γ) ^ n) (-1, 1) := by
  have hσ : Homogeneous G.W (σ G.γ) (-1) := fun a ha => G.W.pure (G.pure a ha)
  have hμ : Homogeneous G.W (μ G.γ) 1 := by
    intro a ha
    obtain ⟨k, hk⟩ := G.mixed a ha
    exact G.W.tate k hk
  have h := (Frobenius.powers hσ).prod (Frobenius.powers hμ)
  rw [neg_one_smul, one_smul] at h
  exact h

end CompactGood

/-- A crossed compact cocycle defines a degenerate `Dynamics` with trivial
central space `PUnit`, zero pairing, and trivial multiplier. -/
theorem compact_dynamics (hcross : Crossed ρ x) :
    Dynamics ρ (1 : Γ →* Kˣ) x (fun _ => (PUnit.unit : PUnit))
      (0 : X →ₗ[K] X →ₗ[K] PUnit) where
  sim := fun _ _ _ => rfl
  first := hcross
  second := fun _ _ => rfl

/-- The zero pairing into `PUnit` trivially satisfies `FullBracket`. -/
theorem compact_fullBracket : FullBracket (0 : X →ₗ[K] X →ₗ[K] PUnit) := by
  intro V _
  apply Submodule.eq_top_iff'.mpr
  intro z
  have hz : z = 0 := Subsingleton.elim z 0
  rw [hz]
  exact V.zero_mem

/-- Lemma 7.2 (compact specialization): fixing both the pure representation `U`
and the mixed Tate representation `M`, the Zariski closure of the joint orbit
contains all translations of the compact affine space `X`. -/
theorem compact_density {R E : Type} [Fintype R] [Fintype E]
    [Algebra ℚ_[2] K] [CharZero K] [IsAlgClosed K]
    [FiniteDimensional K X] [FiniteDimensional K U] [FiniteDimensional K M]
    {P : Arithmetic Γ R E} (hcross : Crossed ρ x) (C : Marking P ρ x)
    (hi : LinearIndependent ℤ P.points) (G : CompactGood ρ σ μ)
    {f : (End K U × End K M) × X → K} (hf : Regular f)
    (hz : ∀ g, f ((σ g, μ g), x g) = 0) (g : Γ) (v : X) :
    f ((σ g, μ g), v) = 0 := by
  let proj : Point (End K U × End K M) X PUnit →ₗ[K] (End K U × End K M) × X :=
    LinearMap.prodMap (LinearMap.id (R := K) (M := End K U × End K M))
      (LinearMap.fst K X PUnit)
  have hf' : Regular (fun p : Point (End K U × End K M) X PUnit => f (p.1, p.2.1)) := by
    have h := hf.affine 0 proj
    simpa only [zero_add, proj, LinearMap.prodMap_apply, LinearMap.id_apply,
      LinearMap.fst_apply] using h
  have hcentral (h : Γ) : (-1, 1) * (σ.prod μ) h * (-1, 1) = (σ.prod μ) h :=
    Prod.ext (by simp) (by simp)
  have ht : (((1 : Γ →* Kˣ) G.γ : Kˣ) : K) ∈ band G.W 1 := by
    simpa only [MonoidHom.one_apply, Units.val_one] using G.W.unit
  exact joint_density (compact_dynamics hcross) C hi G.compact ht G.old hcentral
    compact_fullBracket hf' hz g v PUnit.unit

/-- Over any subgroup `H`, Lemma 7.2 produces the full affine fibre property
`Period.Fibre H r v N` for every total degree `N`. -/
theorem compact_fibre {H : Subgroup Γ} {B J R E : Type} [Fintype B] [Fintype J]
    [Fintype R] [Fintype E] [Algebra ℚ_[2] K] [CharZero K] [IsAlgClosed K]
    [FiniteDimensional K X] [FiniteDimensional K U] [FiniteDimensional K M]
    {ρH : H →* End K X} {xH : H → X} {σH : H →* End K U} {μH : H →* End K M}
    {P : Arithmetic H R E} {r : Γ → B → K} {v : Γ → J → K}
    (coord : X ≃ₗ[K] (J → K)) (hcross : Crossed ρH xH) (C : Marking P ρH xH)
    (hi : LinearIndependent ℤ P.points) (G : CompactGood ρH σH μH)
    (hr : ∀ b, ∃ f : End K U × End K M → K, Regular f ∧ ∀ g : H, r g.val b = f (σH g, μH g))
    (hv : ∀ g : H, v g.val = coord (xH g)) (N : ℕ) :
    Fibre H r v N := by
  choose f hf he using hr
  intro d hd g hg y
  let test : (End K U × End K M) × (J → K) → K :=
    fun p => ∑ j : B × Powers J N, d j * (f j.1 p.1 * moments N p.2 j.2)
  have htest : Regular test := LevelMotion.regular_test hf d
  let pull : (End K U × End K M) × X →ₗ[K] (End K U × End K M) × (J → K) :=
    LinearMap.prodMap (LinearMap.id (R := K) (M := End K U × End K M)) coord.toLinearMap
  have hreg : Regular (fun p : (End K U × End K M) × X => test (p.1, coord p.2)) := by
    have h := htest.affine 0 pull
    simpa only [zero_add, pull, LinearMap.prodMap_apply, LinearMap.id_apply,
      LinearEquiv.coe_toLinearMap] using h
  have hz (h : H) : test ((σH h, μH h), coord (xH h)) = 0 := by
    have hh := hd h.val h.property
    simp only [test, ← he, ← hv]
    exact hh
  have hres := compact_density hcross C hi G hreg hz ⟨g, hg⟩ (coord.symm y)
  simpa only [test, LinearEquiv.apply_symm_apply, ← he] using hres

end CompactLemma72

section ZariskiDensityEvaluation

/-- Section 7.3, eq. (7.3): if the cyclic subgroup generated by `P₀` is Zariski dense
in `D` in the sense that every integral endomorphism killing a positive multiple
`k • P₀` vanishes, then rationalized evaluation `End(D) ⊗ ℚ → D(ℚ̄) ⊗ ℚ` is injective. -/
theorem evaluation_injective_of_dense
    {A EndD E U : Type} [AddCommGroup A] [AddCommGroup EndD]
    [AddCommGroup E] [Module ℚ E] [AddCommGroup U] [Module ℚ U]
    (act : EndD →+ (A →+ A)) (emb : EndD →+ E)
    (clear : ∀ e : E, ∃ (n : ℕ) (u : EndD), 0 < n ∧ (n : ℚ) • e = emb u)
    (P₀ : A) (dense : ∀ (u : EndD) (k : ℕ), 0 < k → act u (k • P₀) = 0 → u = 0)
    (free : A →+ U) (eval : E →ₗ[ℚ] U)
    (compat : ∀ u : EndD, eval (emb u) = free (act u P₀))
    (ker_tors : ∀ a : A, free a = 0 → ∃ k : ℕ, 0 < k ∧ k • a = 0) :
    Function.Injective eval := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro e he
  rw [LinearMap.mem_ker] at he
  obtain ⟨n, u, hn, hnu⟩ := clear e
  have hfu : free (act u P₀) = 0 := by
    rw [← compat u, ← hnu, map_smul, he, smul_zero]
  obtain ⟨k, hk, hka⟩ := ker_tors (act u P₀) hfu
  have hact : act u (k • P₀) = 0 := by
    rw [map_nsmul]
    exact hka
  have hu : u = 0 := dense u k hk hact
  rw [hu, map_zero] at hnu
  exact (smul_eq_zero.mp hnu).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

/-- Combining `evaluation_injective_of_dense` with `GeneralMotion.Arithmetic.of_evaluation`
yields integral linear independence of the marked endomorphism translates `D.points`. -/
theorem points_linearIndependent_of_dense
    {Γ R I EndD E U : Type} [Group Γ] [Fintype R] [Fintype I]
    [AddCommGroup EndD] [AddCommGroup E] [Module ℚ E]
    [AddCommGroup U] [Module ℚ U]
    (D : Arithmetic Γ R I)
    (act : EndD →+ (Elliptic.rationalPoints D.T.τ →+ Elliptic.rationalPoints D.T.τ))
    (emb : EndD →+ E)
    (clear : ∀ e : E, ∃ (n : ℕ) (u : EndD), 0 < n ∧ (n : ℚ) • e = emb u)
    (dense : ∀ (u : EndD) (k : ℕ), 0 < k → act u (k • D.point) = 0 → u = 0)
    (free : Elliptic.rationalPoints D.T.τ →+ U) (eval : E →ₗ[ℚ] U)
    (compat : ∀ u : EndD, eval (emb u) = free (act u D.point))
    (ker_tors : ∀ a : Elliptic.rationalPoints D.T.τ, free a = 0 → ∃ k : ℕ, 0 < k ∧ k • a = 0)
    (basis : I → E) (hb : LinearIndependent ℚ basis)
    (he : ∀ i, free (D.points i) = eval (basis i)) :
    LinearIndependent ℤ D.points :=
  D.of_evaluation basis hb free eval he
    (evaluation_injective_of_dense act emb clear D.point dense free eval compat ker_tors)

end ZariskiDensityEvaluation

section FixedLineLowerBound

/-- Arithmetic and comparison hypotheses for the fixed-line lower bound on the
compact relative period coordinates `Z : J → ℂ` over a subfield `B ⊆ ℂ`.
The fibre condition on every finite-index subgroup `H` is supplied directly by
`compact_fibre` (Lemma 7.2) in applications. -/
structure CompactPeriodInput (Γ K : Type) [Group Γ] [Field K]
    (R : RowTheory Γ K) (B : IntermediateField ℚ ℂ) (J : Type) [Fintype J]
    (Z : J → ℂ) where
  /-- Arithmetic coordinates of the marked relative path. -/
  v : Γ → J → K
  /-- Fixed-line test (2.1) for the comparison theory `R`. -/
  test : R.FixedLine
  /-- Tensor closure of the comparison theory `R`. -/
  pair : PairClosed R
  /-- Cleared old row for every degree-`N` polynomial test over `B`. -/
  oldRow : ∀ (N : ℕ) (c : Powers J N → B), Nonempty (OldRow R c)
  /-- Comparison of the `N`-th symmetric power of the relative path (7.5). -/
  presented : ∀ N : ℕ, R.presented (Powers J N) (moments N ∘ v) (moments N Z)
  /-- Full affine fibre spanning on every finite-index subgroup (supplied by Lemma 7.2). -/
  fibre : ∀ (N : ℕ) (c : Powers J N → B) (p : OldRow R c) (H : Subgroup Γ),
    H.index ≠ 0 → Fibre H p.r v N

/-- Fixed-line lower bound (Section 7.3): the compact relative period basis
`Z : J → ℂ` is algebraically independent over `B`. -/
theorem compact_independent {Γ K : Type} [Group Γ] [Field K] [Infinite K]
    {R : RowTheory Γ K} {B : IntermediateField ℚ ℂ} {J : Type} [Fintype J]
    {Z : J → ℂ} (h : CompactPeriodInput Γ K R B J Z) :
    AlgebraicIndependent B Z := by
  apply Period.of_moments
  intro N
  rw [Fintype.linearIndependent_iff]
  intro c hc
  obtain ⟨p⟩ := h.oldRow N c
  exact p.affine h.test h.pair (h.presented N) (fun H hH => h.fibre N c p H hH) hc

/-- Package constructing `CompactPeriodInput.fibre` directly from Lemma 7.2
(`compact_fibre`) on every finite-index subgroup `H`. -/
structure CompactLemma72Data (Γ K : Type) [Group Γ] [Field K]
    [Algebra ℚ_[2] K] [CharZero K] [IsAlgClosed K]
    (R : RowTheory Γ K) (B : IntermediateField ℚ ℂ) (J : Type) [Fintype J]
    (Z : J → ℂ) where
  /-- Arithmetic coordinates of the marked relative path. -/
  v : Γ → J → K
  /-- Fixed-line test (2.1). -/
  test : R.FixedLine
  /-- Tensor closure. -/
  pair : PairClosed R
  /-- Cleared old rows. -/
  oldRow : ∀ (N : ℕ) (c : Powers J N → B), Nonempty (OldRow R c)
  /-- Symmetric power presentation (7.5). -/
  presented : ∀ N : ℕ, R.presented (Powers J N) (moments N ∘ v) (moments N Z)
  /-- On every finite-index subgroup `H`, Lemma 7.2 applies to the cleared old row
  and the marked compact system. -/
  lemma72 : ∀ (N : ℕ) (c : Powers J N → B) (p : OldRow R c) (H : Subgroup Γ),
    H.index ≠ 0 →
    ∃ (X U M Rd Ed : Type)
      (_ : AddCommGroup X) (_ : Module K X) (_ : FiniteDimensional K X)
      (_ : AddCommGroup U) (_ : Module K U) (_ : FiniteDimensional K U)
      (_ : AddCommGroup M) (_ : Module K M) (_ : FiniteDimensional K M)
      (_ : Fintype Rd) (_ : Fintype Ed)
      (ρH : H →* End K X) (xH : H → X) (σH : H →* End K U) (μH : H →* End K M)
      (P : Arithmetic H Rd Ed) (coord : X ≃ₗ[K] (J → K)),
      Crossed ρH xH ∧ Nonempty (Marking P ρH xH) ∧ LinearIndependent ℤ P.points ∧
      Nonempty (CompactGood ρH σH μH) ∧
      (∀ b, ∃ f : End K U × End K M → K, Regular f ∧ ∀ g : H, p.r g.val b = f (σH g, μH g)) ∧
      (∀ g : H, v g.val = coord (xH g))

/-- Build `CompactPeriodInput` and prove `AlgebraicIndependent B Z` directly
from Lemma 7.2 (`compact_fibre`) and the fixed-line test. -/
theorem compact_independent_of_lemma72 {Γ K : Type} [Group Γ] [Field K] [Infinite K]
    [Algebra ℚ_[2] K] [CharZero K] [IsAlgClosed K]
    {R : RowTheory Γ K} {B : IntermediateField ℚ ℂ} {J : Type} [Fintype J]
    {Z : J → ℂ} (h : CompactLemma72Data Γ K R B J Z) :
    AlgebraicIndependent B Z := by
  refine compact_independent ⟨h.v, h.test, h.pair, h.oldRow, h.presented, ?_⟩
  intro N c p H hH
  obtain ⟨X, U, M, Rd, Ed, _, _, _, _, _, _, _, _, _, _, _,
    ρH, xH, σH, μH, P, coord, hcross, ⟨hC⟩, hi, ⟨hG⟩, hr, hv⟩ := h.lemma72 N c p H hH
  exact compact_fibre coord hcross hC hi hG hr hv N

end FixedLineLowerBound

section Theorem71

variable {B : IntermediateField ℚ ℂ}

/-- Scaling an algebraically independent family by a nonzero algebraic scalar
preserves algebraic independence over `B`. -/
theorem algebraicIndependent_inv_nat_mul {J : Type} [Fintype J]
    (hAlg : AlgNumbers ≤ B) {Z : J → ℂ} (hZ : AlgebraicIndependent B Z)
    {m : ℕ} (hm : m ≠ 0) :
    AlgebraicIndependent B (fun k => ((m : ℂ)⁻¹) * Z k) := by
  let : Algebra AlgNumbers B := (IntermediateField.inclusion hAlg).toRingHom.toAlgebra
  have : IsScalarTower AlgNumbers B ℂ := .of_algebraMap_eq fun _ => rfl
  let M : J → J → AlgNumbers := fun j k => if j = k then ((m : AlgNumbers)⁻¹) else 0
  have hM : LinearIndependent AlgNumbers M := by
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    have hj := congrFun ha j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, M, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at hj
    have hm' : (m : AlgNumbers)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hm)
    exact (mul_eq_zero.mp hj).resolve_right hm'
  have hread : (fun k => ((m : ℂ)⁻¹) * Z k) = AbelianRank.read (0 : J → B) M Z := by
    funext j
    simp only [AbelianRank.read, AbelianRank.pair, Pi.zero_apply, map_zero, zero_add,
      M, Algebra.smul_def]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, map_inv₀, map_natCast]
    · intro k _ hkj
      simp only [ite_eq_right hkj.symm, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hread]
  exact AbelianRank.independent hZ 0 hM

/-- The `AlgNumbers`-rank of coordinate vectors under a basis equals the
`AlgNumbers`-rank of the abstract cohomology classes in `H1dR`. -/
theorem finrank_span_basis_repr {I J H1dR : Type} [AddCommGroup H1dR]
    [Module AlgNumbers H1dR]
    [Fintype J] (basis : Module.Basis J AlgNumbers H1dR) (u : I → H1dR) :
    Module.finrank AlgNumbers
        (Submodule.span AlgNumbers (Set.range (fun i => (basis.repr (u i) : J → AlgNumbers)))) =
      Module.finrank AlgNumbers (Submodule.span AlgNumbers (Set.range u)) := by
  let e : H1dR ≃ₗ[AlgNumbers] (J → AlgNumbers) :=
    basis.equivFun
  have hrange :
      Set.range (fun i => (basis.repr (u i) : J → AlgNumbers)) =
        e.toLinearMap '' Set.range u := by
    ext v
    simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
    rfl
  rw [hrange, ← Submodule.map_span]
  exact LinearEquiv.finrank_map_eq e _

/-- Linear independence of coordinate rows under `basis` is equivalent to
linear independence of the abstract classes `u : I → H1dR`. -/
theorem linearIndependent_basis_repr_iff {I J H1dR : Type} [AddCommGroup H1dR]
    [Module AlgNumbers H1dR] [Fintype J]
    (basis : Module.Basis J AlgNumbers H1dR) (u : I → H1dR) :
    LinearIndependent AlgNumbers (fun i => (basis.repr (u i) : J → AlgNumbers)) ↔
      LinearIndependent AlgNumbers u := by
  let e : H1dR ≃ₗ[AlgNumbers] (J → AlgNumbers) := basis.equivFun
  change LinearIndependent AlgNumbers (e ∘ u) ↔ LinearIndependent AlgNumbers u
  exact LinearMap.linearIndependent_iff e.toLinearMap e.ker

/-- Formula (7.2) in `AbelianRank.read` normal form with scaled periods
`Z' k = m⁻¹ * Z k`. -/
theorem eq72_as_read {I J H1dR : Type} [AddCommGroup H1dR]
    [Module AlgNumbers H1dR] [Fintype J]
    (hAlg : AlgNumbers ≤ B) (basis : Module.Basis J AlgNumbers H1dR)
    (m : ℕ) (Z : J → ℂ) (u : I → H1dR) (b : I → B) (I_val : I → ℂ)
    (h72 : ∀ j, I_val j = algebraMap B ℂ (b j) +
      ((m : ℂ)⁻¹) * ∑ k, algebraMap AlgNumbers ℂ (basis.repr (u j) k) * Z k) :
    letI : Algebra AlgNumbers B := (IntermediateField.inclusion hAlg).toRingHom.toAlgebra
    I_val = AbelianRank.read b (fun j => (basis.repr (u j) : J → AlgNumbers))
      (fun k => ((m : ℂ)⁻¹) * Z k) := by
  let : Algebra AlgNumbers B := (IntermediateField.inclusion hAlg).toRingHom.toAlgebra
  have : IsScalarTower AlgNumbers B ℂ := .of_algebraMap_eq fun _ => rfl
  funext j
  rw [h72 j]
  simp only [AbelianRank.read, AbelianRank.pair, Algebra.smul_def, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  change (m : ℂ)⁻¹ * (algebraMap AlgNumbers ℂ (basis.repr (u j) k) * Z k) =
    algebraMap AlgNumbers ℂ (basis.repr (u j) k) * ((m : ℂ)⁻¹ * Z k)
  ring

/-- Unconditional upper-bound direction of formula (7.2): if the integrals
`I_val` satisfy (7.2) with boundary constants `b j ∈ B` (with NO independence
assumption on `Z`), then algebraic independence of `I_val` over `B` forces
`AlgNumbers`-linear independence of the restricted classes `u : I → H1dR`. -/
theorem linearIndependent_of_eq72_independent {I J H1dR : Type}
    [Fintype I] [Fintype J] [AddCommGroup H1dR] [Module AlgNumbers H1dR]
    (hAlg : AlgNumbers ≤ B) (basis : Module.Basis J AlgNumbers H1dR)
    {m : ℕ} {Z : J → ℂ} {u : I → H1dR} {b : I → B} {I_val : I → ℂ}
    (h72 : ∀ j, I_val j = algebraMap B ℂ (b j) +
      ((m : ℂ)⁻¹) * ∑ k, algebraMap AlgNumbers ℂ (basis.repr (u j) k) * Z k)
    (hI : AlgebraicIndependent B I_val) :
    LinearIndependent AlgNumbers u := by
  let : Algebra AlgNumbers B := (IntermediateField.inclusion hAlg).toRingHom.toAlgebra
  have : IsScalarTower AlgNumbers B ℂ := .of_algebraMap_eq fun _ => rfl
  rw [Fintype.linearIndependent_iff]
  intro a ha
  let c : I → B := fun j => algebraMap AlgNumbers B (a j)
  let c₀ : B := ∑ j, c j * b j
  let p : MvPolynomial I B :=
    (∑ j, MvPolynomial.C (c j) * MvPolynomial.X j) - MvPolynomial.C c₀
  have hp : MvPolynomial.aeval I_val p = 0 := by
    simp only [p, map_sub, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    have hsum : ∑ j, algebraMap B ℂ (c j) * I_val j = algebraMap B ℂ c₀ := by
      have h1 : ∀ j, algebraMap B ℂ (c j) * I_val j =
          algebraMap B ℂ (c j * b j) +
            ((m : ℂ)⁻¹) * ∑ k,
              algebraMap AlgNumbers ℂ (a j * basis.repr (u j) k) * Z k := by
        intro j
        rw [h72 j, mul_add, map_mul, Finset.mul_sum, Finset.mul_sum]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        have hcj : algebraMap B ℂ (c j) = algebraMap AlgNumbers ℂ (a j) := rfl
        rw [hcj, map_mul]
        ring
      simp_rw [h1, Finset.sum_add_distrib, ← map_sum, ← Finset.mul_sum]
      have hzero :
          ∑ j, ∑ k, algebraMap AlgNumbers ℂ (a j * basis.repr (u j) k) * Z k = 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro k _
        rw [← Finset.sum_mul]
        have hk : (∑ j, a j * basis.repr (u j) k) = 0 := by
          have hrepr := congrFun (congrArg basis.equivFun ha) k
          simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            map_zero, Pi.zero_apply, Module.Basis.equivFun_apply] using hrepr
        rw [← map_sum, hk, map_zero, zero_mul]
      rw [hzero, mul_zero, add_zero]
    rw [hsum, sub_self]
  have hp0 : p = 0 := (algebraicIndependent_iff.mp hI) p hp
  have hc0 : c₀ = 0 := by
    have h0 := congrArg (MvPolynomial.eval (0 : I → B)) hp0
    simp only [p, map_sub, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_sub, map_zero, neg_eq_zero] at h0
    exact h0
  intro j
  have hj := congrArg (MvPolynomial.eval (Pi.single j (1 : B))) hp0
  simp only [p, hc0, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    map_zero, sub_zero] at hj
  rw [Finset.sum_eq_single j] at hj
  · simp only [Pi.single_eq_same, mul_one] at hj
    exact (algebraMap AlgNumbers B).injective (hj.trans (map_zero _).symm)
  · intro i _ hij
    simp only [Pi.single_eq_of_ne hij, mul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Theorem 7.1 data for a compact abelian subvariety `D` of geometric dimension `g`,
whose de Rham cohomology `H1dR` has a basis `basis` of cardinality `2 * g`
(verified independently via `hdim : Fintype.card J = 2 * g`, never by redefining `g`). -/
structure CompactRankData (B : IntermediateField ℚ ℂ) (I : Type) [Fintype I]
    (I_val : I → ℂ) where
  /-- Geometric dimension `dim D_R` of the compact abelian subvariety `D_R`. -/
  g : ℕ
  /-- Algebraic de Rham cohomology `H^1_dR(D_R)` over `AlgNumbers`. -/
  H1dR : Type
  /-- Additive group structure on `H^1_dR(D_R)`. -/
  [addCommGroup : AddCommGroup H1dR]
  /-- `AlgNumbers`-vector space structure on `H^1_dR(D_R)`. -/
  [module : Module AlgNumbers H1dR]
  /-- Finite dimensionality of `H^1_dR(D_R)`. -/
  [finiteDim : FiniteDimensional AlgNumbers H1dR]
  /-- Index set of a basis of `H^1_dR(D_R)` (dual to the 2-adic Tate basis). -/
  J : Type
  /-- Finiteness of the basis index set. -/
  [finJ : Fintype J]
  /-- Algebraic de Rham basis of `H^1_dR(D_R)`. -/
  basis : Module.Basis J AlgNumbers H1dR
  /-- Cohomological dimension equality `dim H^1_dR(D_R) = 2 * dim D_R`. -/
  hdim : Fintype.card J = 2 * g
  /-- Restricted cohomology classes `u_j ∈ H^1_dR(D_R)`. -/
  u : I → H1dR
  /-- Positive integer `m` killing the component group of `Zar(ℤ R)`. -/
  m : ℕ
  /-- `m` is nonzero. -/
  hm : m ≠ 0
  /-- Relative path integrals `Z_1, ..., Z_{2g}` along a path in `D_R` from `0` to `mR`. -/
  Z : J → ℂ
  /-- Boundary constants `b_j ∈ B` (complete periods plus algebraic endpoint terms). -/
  b : I → B
  /-- Formula (7.2): affine expression of each integral `I_j` in terms of `Z_k`. -/
  eq72 : ∀ j, I_val j = algebraMap B ℂ (b j) +
    ((m : ℂ)⁻¹) * ∑ k, algebraMap AlgNumbers ℂ (basis.repr (u j) k) * Z k
  /-- Algebraic independence of `Z_1, ..., Z_{2g}` over `B` (proved via
  `compact_independent_of_lemma72` when `D_R ≠ 0`, and trivial when `D_R = 0`). -/
  Z_indep : AlgebraicIndependent B Z

attribute [instance] CompactRankData.addCommGroup CompactRankData.module
  CompactRankData.finiteDim CompactRankData.finJ

namespace CompactRankData

variable {I : Type} [Fintype I] {I_val : I → ℂ} (D : CompactRankData B I I_val)

/-- Verification that `finrank AlgNumbers H^1_dR(D_R) = 2 * dim D_R`. -/
theorem finrank_H1dR : Module.finrank AlgNumbers D.H1dR = 2 * D.g := by
  rw [Module.finrank_eq_card_basis D.basis, D.hdim]

/-- Theorem 7.1 (first equality of (7.1)): the relative transcendence degree
`trdeg_B B(I_j : j)` equals `dim_{AlgNumbers} ⟨u_j : j⟩` inside `H^1_dR(D_R)`. -/
theorem trdeg_eq (hAlg : AlgNumbers ≤ B) :
    Algebra.trdeg B (generated B I_val) =
      ↑(Module.finrank AlgNumbers (Submodule.span AlgNumbers (Set.range D.u))) := by
  let : Algebra AlgNumbers B := (IntermediateField.inclusion hAlg).toRingHom.toAlgebra
  have : IsScalarTower AlgNumbers B ℂ := .of_algebraMap_eq fun _ => rfl
  have hread := eq72_as_read hAlg D.basis D.m D.Z D.u D.b I_val D.eq72
  have hZ' := algebraicIndependent_inv_nat_mul hAlg D.Z_indep D.hm
  have hdeg := AbelianRank.degree hZ' D.b (fun j => (D.basis.repr (D.u j) : D.J → AlgNumbers))
  rw [← hread] at hdeg
  rw [hdeg, finrank_span_basis_repr D.basis D.u]

/-- Theorem 7.1 (second equality of (7.1)): the `B`-dimension of the cosets
`⟨I_j + B⟩` in `ℂ / B` equals `dim_{AlgNumbers} ⟨u_j : j⟩`. -/
theorem coset_dim_eq (hAlg : AlgNumbers ≤ B) :
    Module.finrank B (Submodule.span B (Set.range (AbelianRank.reduce B ℂ ∘ I_val))) =
      Module.finrank AlgNumbers (Submodule.span AlgNumbers (Set.range D.u)) := by
  let : Algebra AlgNumbers B := (IntermediateField.inclusion hAlg).toRingHom.toAlgebra
  have : IsScalarTower AlgNumbers B ℂ := .of_algebraMap_eq fun _ => rfl
  have hread := eq72_as_read hAlg D.basis D.m D.Z D.u D.b I_val D.eq72
  have hZ' := algebraicIndependent_inv_nat_mul hAlg D.Z_indep D.hm
  have hdim := AbelianRank.dimension hZ' D.b (fun j => (D.basis.repr (D.u j) : D.J → AlgNumbers))
  rw [← hread] at hdim
  rw [hdim, finrank_span_basis_repr D.basis D.u]

/-- Theorem 7.1 (combined form (7.1)): equality of all three invariants. -/
theorem eq71 (hAlg : AlgNumbers ≤ B) :
    Algebra.trdeg B (generated B I_val) =
        ↑(Module.finrank B (Submodule.span B (Set.range (AbelianRank.reduce B ℂ ∘ I_val)))) ∧
      Module.finrank B (Submodule.span B (Set.range (AbelianRank.reduce B ℂ ∘ I_val))) =
        Module.finrank AlgNumbers (Submodule.span AlgNumbers (Set.range D.u)) :=
  ⟨by rw [D.trdeg_eq hAlg, D.coset_dim_eq hAlg], D.coset_dim_eq hAlg⟩

/-- Theorem 7.1 (independence characterization): a table of integrals is
algebraically independent over `B` iff its restricted de Rham classes are
`AlgNumbers`-linearly independent in `H^1_dR(D_R)`. -/
theorem independent_iff (hAlg : AlgNumbers ≤ B) :
    AlgebraicIndependent B I_val ↔ LinearIndependent AlgNumbers D.u := by
  let : Algebra AlgNumbers B := (IntermediateField.inclusion hAlg).toRingHom.toAlgebra
  have : IsScalarTower AlgNumbers B ℂ := .of_algebraMap_eq fun _ => rfl
  have hread := eq72_as_read hAlg D.basis D.m D.Z D.u D.b I_val D.eq72
  have hZ' := algebraicIndependent_inv_nat_mul hAlg D.Z_indep D.hm
  have hind := AbelianRank.independent_iff
    (M := fun j => (D.basis.repr (D.u j) : D.J → AlgNumbers)) hZ' D.b
  rw [← hread] at hind
  rw [hind, linearIndependent_basis_repr_iff D.basis D.u]

/-- Restriction of `CompactRankData` to any finite subtable `e : L → I`. -/
def subtable {L : Type} [Fintype L] (e : L → I) : CompactRankData B L (I_val ∘ e) where
  g := D.g
  H1dR := D.H1dR
  J := D.J
  basis := D.basis
  hdim := D.hdim
  u := D.u ∘ e
  m := D.m
  hm := D.hm
  Z := D.Z
  b := D.b ∘ e
  eq72 := fun l => D.eq72 (e l)
  Z_indep := D.Z_indep

/-- Theorem 7.1 (basis selection and affine representation): for any basis
`u ∘ e` of `span(range u)`, the selected integrals `I_val ∘ e` are algebraically
independent over `B`, and every remaining integral `I_val j` equals a constant
in `B` plus an `AlgNumbers`-linear combination of `I_val ∘ e`. -/
theorem basis_and_affine (hAlg : AlgNumbers ≤ B) {L : Type} [Fintype L]
    (e : L → I) (hli : LinearIndependent AlgNumbers (D.u ∘ e))
    (hspan : Submodule.span AlgNumbers (Set.range (D.u ∘ e)) =
      Submodule.span AlgNumbers (Set.range D.u)) :
    AlgebraicIndependent B (I_val ∘ e) ∧
      ∀ j : I, ∃ (c₀ : B) (a : L → AlgNumbers),
        I_val j = algebraMap B ℂ c₀ +
          ∑ l, algebraMap AlgNumbers ℂ (a l) * I_val (e l) := by
  let : Algebra AlgNumbers B := (IntermediateField.inclusion hAlg).toRingHom.toAlgebra
  have : IsScalarTower AlgNumbers B ℂ := .of_algebraMap_eq fun _ => rfl
  constructor
  · exact ((D.subtable e).independent_iff hAlg).mpr hli
  · intro j
    have hmem : D.u j ∈ Submodule.span AlgNumbers (Set.range (D.u ∘ e)) := by
      rw [hspan]
      exact Submodule.subset_span ⟨j, rfl⟩
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun AlgNumbers).mp hmem
    have hrepr : ∑ l, a l • (fun i => (D.basis.repr (D.u i) : D.J → AlgNumbers)) (e l) =
        (fun i => (D.basis.repr (D.u i) : D.J → AlgNumbers)) j := by
      funext k
      have hk := congrFun (congrArg D.basis.equivFun ha) k
      simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Function.comp_apply, Module.Basis.equivFun_apply] using hk
    have hread := eq72_as_read hAlg D.basis D.m D.Z D.u D.b I_val D.eq72
    have hcomb := AbelianRank.combine (B := B)
      (M := fun i => (D.basis.repr (D.u i) : D.J → AlgNumbers))
      D.b (fun k => ((D.m : ℂ)⁻¹) * D.Z k) e j a hrepr
    refine ⟨D.b j - ∑ l, algebraMap AlgNumbers B (a l) * D.b (e l), a, ?_⟩
    have h1 := congrFun hread j
    rw [h1, hcomb]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [← congrFun hread (e l), Algebra.smul_def]
    rfl

end CompactRankData

/-- Poincaré complete reducibility step (Corollary 7.3): if the restriction
`res : H^1_dR(A) → H^1_dR(D_R)` admits an isogeny section `p_pull` with
`res (p_pull x) = N • x` (`N > 0`), then `res` is surjective, so the image of
any generating family of `H^1_dR(A)` spans `H^1_dR(D_R)` and has `AlgNumbers`-rank
strictly equal to `2 * dim D_R`. -/
theorem poincare_full_rank {I H1dR_A H1dR_D : Type}
    [AddCommGroup H1dR_A] [Module AlgNumbers H1dR_A]
    [AddCommGroup H1dR_D] [Module AlgNumbers H1dR_D]
    {g : ℕ} (hfin : Module.finrank AlgNumbers H1dR_D = 2 * g)
    (η : I → H1dR_A) (hη : Submodule.span AlgNumbers (Set.range η) = ⊤)
    (res : H1dR_A →ₗ[AlgNumbers] H1dR_D)
    (p_pull : H1dR_D →ₗ[AlgNumbers] H1dR_A) (N : ℕ) (hN : 0 < N)
    (hsplit : ∀ x : H1dR_D, res (p_pull x) = (N : AlgNumbers) • x) :
    Function.Surjective res ∧
      Submodule.span AlgNumbers (Set.range (res ∘ η)) = ⊤ ∧
      Module.finrank AlgNumbers (Submodule.span AlgNumbers (Set.range (res ∘ η))) = 2 * g := by
  have hsurj : Function.Surjective res := by
    intro x
    refine ⟨((N : AlgNumbers)⁻¹) • p_pull x, ?_⟩
    rw [map_smul, hsplit, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_smul]
  have hspan : Submodule.span AlgNumbers (Set.range (res ∘ η)) = ⊤ := by
    rw [Set.range_comp, ← Submodule.map_span, hη, Submodule.map_top,
      LinearMap.range_eq_top.mpr hsurj]
  refine ⟨hsurj, hspan, ?_⟩
  rw [hspan, finrank_top, hfin]

end Theorem71

end OddZeta.V3.AbelianSubvariety

end

#lint+ docBlameThm
