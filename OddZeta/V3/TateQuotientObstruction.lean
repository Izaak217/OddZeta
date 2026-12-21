module

import Batteries.Tactic.Lint
public import OddZeta.V3.RowDescent
public import OddZeta.V3.DyadicExtensionInjection
import Mathlib.Tactic.Ring

/-! # Descending obstruction induction for Lemma 3.4 · v3.0.9

Formalizes the proof of Lemma 3.4 (finite tensor quotient) in §3.4:
1. Flat base-change kernel equality from an injective comparison map `(3.4)`
   (`ker_baseChange_eq_span_of_injective`).
2. Explicit weight-filtration quotients `U^[s] = W_{2j} U / W_{2s-2} U`,
   weight separation (`eigen_support_le`), uniqueness of equivariant lifts
   (`trunc_lift_unique`), and the exact arithmetic obstruction quotient
   (`lift_iff_obstruction_zero`) inside any `FilteredAction`.
3. Descending induction from `s = j` down to `s = 0` constructing an actual
   `FilteredAction.TateComparison` (discharging `TateComparison.compare`) and
   connecting directly to `FilteredAction.span` and `ReducedRow`.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.TateObstruction

open scoped TensorProduct
open Finset

/-! ## Flat base-change kernel equality from an injective comparison map -/

/-- Every element in the `K`-span of `Set.range α` is a finite `K`-linear
combination of images of `α`. -/
theorem exists_fin_sum_of_mem_span_range {K V W : Type} [Semiring K]
    [AddCommMonoid W] [Module K W] (α : V → W) {w : W}
    (hw : w ∈ Submodule.span K (Set.range α)) :
    ∃ (n : ℕ) (c : Fin n → K) (v : Fin n → V), w = ∑ i, c i • α (v i) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨v, rfl⟩
    exact ⟨1, fun _ => 1, fun _ => v, by simp⟩
  · exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  · rintro _ _ _ _ ⟨n₁, c₁, v₁, rfl⟩ ⟨n₂, c₂, v₂, rfl⟩
    refine ⟨n₁ + n₂, Fin.append c₁ c₂, Fin.append v₁ v₂, ?_⟩
    rw [Fin.sum_univ_add]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> simp [Fin.append_left, Fin.append_right]
  · rintro a _ _ ⟨n, c, v, rfl⟩
    refine ⟨n, fun i => a * c i, v, ?_⟩
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_smul]

/-- If `α : VQ →ₗ[ℚ] WK` has `K`-spanning image and `Φ : K ⊗[ℚ] EQ →ₗ[K] HK`
is injective and intertwines `δQ : VQ →ₗ[ℚ] EQ` with `δK : WK →ₗ[K] HK`, then
every element of `ker δK` lies in the `K`-span of `α '' ker δQ`. -/
theorem ker_baseChange_eq_span_of_injective
    {K VQ EQ WK HK : Type} [Field K] [Algebra ℚ K]
    [AddCommGroup VQ] [Module ℚ VQ]
    [AddCommGroup EQ] [Module ℚ EQ]
    [AddCommGroup WK] [Module K WK] [Module ℚ WK] [IsScalarTower ℚ K WK]
    [AddCommGroup HK] [Module K HK]
    (δQ : VQ →ₗ[ℚ] EQ) (δK : WK →ₗ[K] HK)
    (α : VQ →ₗ[ℚ] WK) (hspan : Submodule.span K (Set.range α) = ⊤)
    (Φ : K ⊗[ℚ] EQ →ₗ[K] HK) (hΦ : Function.Injective Φ)
    (hcomm : ∀ v : VQ, δK (α v) = Φ ((1 : K) ⊗ₜ[ℚ] δQ v)) :
    ∀ w : WK, δK w = 0 → w ∈ Submodule.span K (α '' (LinearMap.ker δQ : Set VQ)) := by
  classical
  intro w hw
  have hmem : w ∈ Submodule.span K (Set.range α) := hspan.symm ▸ Submodule.mem_top
  obtain ⟨n, c, v, hcw⟩ := exists_fin_sum_of_mem_span_range α hmem
  -- Expand the finitely many coefficients `c i ∈ K` in a `ℚ`-basis of their `ℚ`-span.
  let I : Finset K := Finset.univ.image c
  let S : Submodule ℚ K := Submodule.span ℚ (I : Set K)
  have : Module.Finite ℚ S := Module.Finite.span_of_finite ℚ I.finite_toSet
  let b := Module.finBasis ℚ S
  let coeff (i : Fin n) : S :=
    ⟨c i, Submodule.subset_span (Finset.mem_image_of_mem c (Finset.mem_univ i))⟩
  let u : Fin (Module.finrank ℚ S) → VQ := fun r =>
    ∑ i : Fin n, (b.repr (coeff i) r) • v i
  have hw_eq : w = ∑ r, ((b r : S) : K) • α (u r) := by
    have h1 : ∀ i : Fin n, c i • α (v i) =
        ∑ r, ((b r : S) : K) • ((b.repr (coeff i) r) • α (v i)) := by
      intro i
      have hci : c i = ∑ r, algebraMap ℚ K (b.repr (coeff i) r) * ((b r : S) : K) := by
        have hrepr := congrArg (fun x : S => (x : K)) (b.sum_repr (coeff i))
        simpa only [Submodule.coe_sum, SetLike.val_smul, Algebra.smul_def] using hrepr.symm
      rw [hci, Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro r _
      rw [mul_comm, mul_smul, algebraMap_smul K]
    calc
      w = ∑ i : Fin n, c i • α (v i) := hcw
      _ = ∑ i : Fin n, ∑ r, ((b r : S) : K) • ((b.repr (coeff i) r) • α (v i)) := by
            apply Finset.sum_congr rfl
            intro i _
            exact h1 i
      _ = ∑ r, ∑ i : Fin n, ((b r : S) : K) • ((b.repr (coeff i) r) • α (v i)) :=
            Finset.sum_comm
      _ = ∑ r, ((b r : S) : K) • α (u r) := by
            apply Finset.sum_congr rfl
            intro r _
            rw [← Finset.smul_sum, map_sum]
            congr 1
            apply Finset.sum_congr rfl
            intro i _
            rw [map_smul]
  -- Apply `δK` and pull back through the injective comparison map `Φ`.
  have hten : ∑ r, ((b r : S) : K) ⊗ₜ[ℚ] δQ (u r) = 0 := by
    apply hΦ
    rw [map_zero, map_sum]
    have hterm : ∀ r, Φ (((b r : S) : K) ⊗ₜ[ℚ] δQ (u r)) =
        ((b r : S) : K) • δK (α (u r)) := fun r => by
      rw [hcomm, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    simp_rw [hterm]
    have hlin : ∑ r, ((b r : S) : K) • δK (α (u r)) = δK (∑ r, ((b r : S) : K) • α (u r)) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [map_smul]
    rw [hlin, ← hw_eq, hw]
  -- Extract `δQ (u r₀) = 0` for each `r₀` via a `ℚ`-linear functional dual to `b`.
  have hlinB : LinearIndependent ℚ (fun r => ((b r : S) : K)) :=
    b.linearIndependent.map' S.subtype S.ker_subtype
  have hu_ker : ∀ r₀, δQ (u r₀) = 0 := by
    intro r₀
    obtain ⟨f, hf⟩ := Character.extend_coordinate (fun r => ((b r : S) : K))
      (fun r => if r = r₀ then (1 : ℚ) else 0) (fun q hq => by
        have hq0 : ∀ r, q r = 0 := Fintype.linearIndependent_iff.mp hlinB q hq
        apply Finset.sum_eq_zero
        intro r _
        rw [hq0 r, zero_mul])
    let proj : K ⊗[ℚ] EQ →ₗ[ℚ] EQ :=
      TensorProduct.lift
        { toFun := fun k => (f k) • (LinearMap.id : EQ →ₗ[ℚ] EQ)
          map_add' := fun k₁ k₂ => by ext e; simp only [map_add, LinearMap.smul_apply,
            LinearMap.id_apply, LinearMap.add_apply, add_smul]
          map_smul' := fun q k => by ext e; simp only [map_smul, LinearMap.smul_apply,
            LinearMap.id_apply, smul_eq_mul, mul_smul, RingHom.id_apply] }
    have hp := congrArg proj hten
    rw [map_zero, map_sum] at hp
    have hsum : ∑ r, proj (((b r : S) : K) ⊗ₜ[ℚ] δQ (u r)) = δQ (u r₀) := by
      rw [Finset.sum_eq_single r₀]
      · change f ((b r₀ : S) : K) • δQ (u r₀) = δQ (u r₀)
        rw [hf r₀]
        simp
      · intro r _ hrr
        change f ((b r : S) : K) • δQ (u r) = 0
        rw [hf r]
        simp [hrr]
      · intro hn
        exact (hn (Finset.mem_univ r₀)).elim
    rw [hsum] at hp
    exact hp
  -- Conclude `w ∈ Submodule.span K (α '' ker δQ)`.
  rw [hw_eq]
  apply Submodule.sum_mem
  intro r _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨u r, hu_ker r, rfl⟩

/-! ## Weight-filtration quotients and obstruction exactness on `FilteredAction` -/

section Filtered

variable {ι G K : Type} [Group G] [Field K]

/-- Weight-bounded subspace invariance: `A.act g` preserves vectors supported in
weights `≤ m`. -/
theorem act_preserves_le (A : FilteredAction ι G K) (m : ℕ) (x : ι → K)
    (hx : ∀ i, m < A.w i → x i = 0) (g : G) :
    ∀ i, m < A.w i → A.act g x i = 0 := by
  intro i hi
  rw [A.graded m x hx g i hi.le, hx i hi, mul_zero]

/-- Weight separation: any `H`-eigenvector of Tate weight `j` is supported in
weights `≤ j`, provided `t(g)^j ≠ t(g)^m` on `H` for every higher weight `m`. -/
theorem eigen_support_le (A : FilteredAction ι G K) (H : Subgroup G) (j : ℕ)
    (hsep : ∀ m, j < m → m ≤ A.height → ∃ g ∈ H, A.t g ^ j ≠ A.t g ^ m)
    (v : ι → K) (hv : A.eigen H j v) :
    ∀ i, j < A.w i → v i = 0 := by
  suffices ∀ d : ℕ, ∀ i, A.height - d < A.w i → j < A.w i → v i = 0 by
    intro i hi
    exact this A.height i (by omega) hi
  intro d
  induction d with
  | zero =>
    intro i hi _
    exact (Nat.not_lt.mpr (A.bound i) (by simpa using hi)).elim
  | succ d ih =>
    intro i hi hji
    by_cases hgt : A.height - d < A.w i
    · exact ih i hgt hji
    have heq : A.w i = A.height - d := by omega
    have hsup : ∀ k, A.w i < A.w k → v k = 0 := fun k hk =>
      ih k (by omega) (by omega)
    obtain ⟨g, hg, hne⟩ := hsep (A.w i) hji (A.bound i)
    have h1 := congrFun (hv g hg) i
    have h2 := A.graded (A.w i) v hsup g i le_rfl
    rw [h2] at h1
    change A.t g ^ A.w i * v i = A.t g ^ j * v i at h1
    have hfac : (A.t g ^ j - A.t g ^ A.w i) * v i = 0 := by linear_combination -h1
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)

/-- Coordinates of the weight-filtration subquotient `U^[s] = W_{2j} U / W_{2s-2} U`. -/
abbrev Layer (A : FilteredAction ι G K) (j s : ℕ) :=
  {i : ι // s ≤ A.w i ∧ A.w i ≤ j}

/-- Coordinates of the pure graded layer `T_s^{m_s}` of weight `s`. -/
abbrev Fiber (A : FilteredAction ι G K) (s : ℕ) :=
  {i : ι // A.w i = s}

/-- Zero-extension of a vector on `U^[s]` to the ambient space `ι → K`. -/
def extLayer (A : FilteredAction ι G K) (j s : ℕ) : (Layer A j s → K) →ₗ[K] (ι → K) where
  toFun v i := if h : s ≤ A.w i ∧ A.w i ≤ j then v ⟨i, h⟩ else 0
  map_add' u v := by
    funext i
    by_cases h : s ≤ A.w i ∧ A.w i ≤ j <;> simp [h]
  map_smul' c v := by
    funext i
    by_cases h : s ≤ A.w i ∧ A.w i ≤ j <;> simp [h]

/-- Restriction from the ambient space `ι → K` to `U^[s]`. -/
def resLayer (A : FilteredAction ι G K) (j s : ℕ) : (ι → K) →ₗ[K] (Layer A j s → K) where
  toFun v i := v i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Canonical quotient projection `U^[s] → U^[s + 1]`. -/
def stepRes (A : FilteredAction ι G K) (j s : ℕ) :
    (Layer A j s → K) →ₗ[K] (Layer A j (s + 1) → K) where
  toFun v i := v ⟨i.val, Nat.le_of_succ_le i.property.1, i.property.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Inclusion of the pure fiber `T_s^{m_s}` into `U^[s]`. -/
def fiberEmbed (A : FilteredAction ι G K) (j s : ℕ) :
    (Fiber A s → K) →ₗ[K] (Layer A j s → K) where
  toFun c i := if h : A.w i.val = s then c ⟨i.val, h⟩ else 0
  map_add' u v := by
    funext i
    by_cases h : A.w i.val = s <;> simp [h]
  map_smul' a c := by
    funext i
    by_cases h : A.w i.val = s <;> simp [h]

/-- Zero-padding section `U^[s + 1] → U^[s]` setting weight-`s` coordinates to zero. -/
def stepPad (A : FilteredAction ι G K) (j s : ℕ) :
    (Layer A j (s + 1) → K) →ₗ[K] (Layer A j s → K) where
  toFun v i := if h : s < A.w i.val then v ⟨i.val, h, i.property.2⟩ else 0
  map_add' u v := by
    funext i
    by_cases h : s < A.w i.val <;> simp [h]
  map_smul' a v := by
    funext i
    by_cases h : s < A.w i.val <;> simp [h]

/-- Truncated Galois action on `U^[s]`. -/
def truncAct (A : FilteredAction ι G K) (j s : ℕ) (g : G) :
    (Layer A j s → K) →ₗ[K] (Layer A j s → K) :=
  (resLayer A j s).comp ((A.act g).comp (extLayer A j s))

/-- Every vector in `extLayer A j s v` is supported in weights `≤ j`. -/
theorem extLayer_support_le (A : FilteredAction ι G K) (j s : ℕ) (v : Layer A j s → K) :
    ∀ i, j < A.w i → extLayer A j s v i = 0 := by
  intro i hi
  simp only [extLayer, LinearMap.coe_mk, AddHom.coe_mk]
  rw [dite_eq_right_iff]
  intro h
  omega

/-- Action on `U^[s]` agrees with the ambient action on any vector supported in `w ≤ j`. -/
theorem truncAct_resLayer_eq (A : FilteredAction ι G K) (j s : ℕ) (g : G)
    (v : ι → K) (hv : ∀ i, j < A.w i → v i = 0) :
    truncAct A j s g (resLayer A j s v) = resLayer A j s (A.act g v) := by
  funext i
  change A.act g (extLayer A j s (resLayer A j s v)) i.val = A.act g v i.val
  have hdiff : ∀ k, s ≤ A.w k → (v - extLayer A j s (resLayer A j s v)) k = 0 := by
    intro k hk
    by_cases hle : A.w k ≤ j
    · simp [extLayer, resLayer, hk, hle]
    · have hgt : j < A.w k := Nat.lt_of_not_le hle
      simp [extLayer, hv k hgt, hle]
  rcases Nat.eq_zero_or_pos s with rfl | hspos
  · have heq : extLayer A j 0 (resLayer A j 0 v) = v := by
      funext k
      have h0 := hdiff k (Nat.zero_le _)
      exact (sub_eq_zero.mp h0).symm
    rw [heq]
  · have hsup : ∀ k, s - 1 < A.w k → (v - extLayer A j s (resLayer A j s v)) k = 0 :=
      fun k hk => hdiff k (by omega)
    have hzero := act_preserves_le A (s - 1) _ hsup g i.val (by have := i.property.1; omega)
    rw [map_sub] at hzero
    exact (sub_eq_zero.mp hzero).symm

/-- The quotient projection `stepRes : U^[s] → U^[s + 1]` is `G`-equivariant. -/
theorem stepRes_truncAct (A : FilteredAction ι G K) (j s : ℕ) (g : G)
    (v : Layer A j s → K) :
    stepRes A j s (truncAct A j s g v) = truncAct A j (s + 1) g (stepRes A j s v) := by
  have h1 := truncAct_resLayer_eq A j (s + 1) g (extLayer A j s v) (extLayer_support_le A j s v)
  have hres : resLayer A j (s + 1) (extLayer A j s v) = stepRes A j s v := by
    funext i
    simp [resLayer, extLayer, stepRes, Nat.le_of_succ_le i.property.1, i.property.2]
  rw [hres] at h1
  exact h1.symm

/-- Predicate that a vector in `U^[s]` is an `H`-equivariant map from `T_{j,K}`. -/
def truncEigen (A : FilteredAction ι G K) (H : Subgroup G) (j s : ℕ)
    (v : Layer A j s → K) : Prop :=
  ∀ g ∈ H, truncAct A j s g v = (A.t g ^ j) • v

/-- `K`-submodule of `H`-equivariant maps from `T_{j,K}` into `U^[s]`. -/
def truncEigenSub (A : FilteredAction ι G K) (H : Subgroup G) (j s : ℕ) :
    Submodule K (Layer A j s → K) where
  carrier := {v | truncEigen A H j s v}
  zero_mem' g _ := by simp [truncAct]
  add_mem' {u v} hu hv g hg := by
    rw [map_add, hu g hg, hv g hg, smul_add]
  smul_mem' c {v} hv g hg := by
    rw [map_smul, hv g hg, smul_comm]

/-- Equivariant quotient projection on `H`-eigenvectors `truncEigenSub s → truncEigenSub (s + 1)`. -/
def stepResEigen (A : FilteredAction ι G K) (H : Subgroup G) (j s : ℕ) :
    truncEigenSub A H j s →ₗ[K] truncEigenSub A H j (s + 1) where
  toFun v := ⟨stepRes A j s v.val, fun g hg => by
    rw [← stepRes_truncAct, v.property g hg, map_smul]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- At the top pure layer `s = j`, every vector in `U^[j]` is automatically
an `H`-eigenvector of weight `j`. -/
theorem truncEigen_top (A : FilteredAction ι G K) (H : Subgroup G) (j : ℕ)
    (v : Layer A j j → K) : truncEigen A H j j v := by
  intro g _
  funext i
  change A.act g (extLayer A j j v) i.val = A.t g ^ j * v i
  rw [A.graded j (extLayer A j j v) (extLayer_support_le A j j v) g i.val i.property.1]
  simp [extLayer, i.property.1, i.property.2]

/-- At `s = 0`, for vectors supported in `w ≤ j`, ambient `A.eigen H j` agrees
with `truncEigen A H j 0`. -/
theorem eigen_iff_truncEigen_zero (A : FilteredAction ι G K) (H : Subgroup G) (j : ℕ)
    (v : ι → K) (hv : ∀ i, j < A.w i → v i = 0) :
    A.eigen H j v ↔ truncEigen A H j 0 (resLayer A j 0 v) := by
  constructor
  · intro he g hg
    rw [truncAct_resLayer_eq A j 0 g v hv, he g hg, map_smul]
  · intro ht g hg
    funext i
    by_cases hle : A.w i ≤ j
    · have h := congrFun (ht g hg) ⟨i, Nat.zero_le _, hle⟩
      rw [truncAct_resLayer_eq A j 0 g v hv] at h
      exact h
    · have hgt : j < A.w i := Nat.lt_of_not_le hle
      rw [act_preserves_le A j v hv g i hgt, Pi.smul_apply, hv i hgt, smul_zero]

/-- Uniqueness of equivariant lifts: if `s < j` and `t(g)^j ≠ t(g)^s` on `H`,
then `stepResEigen` is injective (two lifts with the same quotient coincide). -/
theorem trunc_lift_unique (A : FilteredAction ι G K) (H : Subgroup G) {j s : ℕ}
    (hsep : ∃ g ∈ H, A.t g ^ j ≠ A.t g ^ s) :
    Function.Injective (stepResEigen A H j s) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  apply Subtype.ext
  funext i
  have hgt : ∀ k : Layer A j s, s < A.w k.val → v.val k = 0 := by
    intro k hk
    have h0 := congrFun (congrArg Subtype.val hv) ⟨k.val, hk, k.property.2⟩
    exact h0
  by_cases hwis : A.w i.val = s
  · have hsup : ∀ k, s < A.w k → extLayer A j s v.val k = 0 := by
      intro k hk
      by_cases hle : A.w k ≤ j
      · simp only [extLayer, LinearMap.coe_mk, AddHom.coe_mk, hk.le, hle, and_self, ↓reduceDIte]
        exact hgt ⟨k, hk.le, hle⟩ hk
      · simp [extLayer, hle]
    obtain ⟨g, hg, hne⟩ := hsep
    have h1 := congrFun (v.property g hg) i
    change A.act g (extLayer A j s v.val) i.val = A.t g ^ j * v.val i at h1
    rw [A.graded s (extLayer A j s v.val) hsup g i.val i.property.1] at h1
    have hi_ext : extLayer A j s v.val i.val = v.val i := by
      simp [extLayer, i.property.1, i.property.2]
    rw [hi_ext] at h1
    have hfac : (A.t g ^ j - A.t g ^ s) * v.val i = 0 := by linear_combination -h1
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
  · exact hgt i (Nat.lt_of_le_of_ne i.property.1 (Ne.symm hwis))

/-- Arithmetic coboundary map `(Fiber A s → K) → (H → Fiber A s → K)` for weight step `s → j`. -/
def coboundary (A : FilteredAction ι G K) (H : Subgroup G) (j s : ℕ) :
    (Fiber A s → K) →ₗ[K] (H → Fiber A s → K) where
  toFun c g i := (A.t g.val ^ j - A.t g.val ^ s) * c i
  map_add' c₁ c₂ := by funext g i; simp only [Pi.add_apply, mul_add]
  map_smul' a c := by funext g i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Explicit arithmetic obstruction cohomology quotient `H¹_arith(H, K(j - s))^{m_s}`. -/
abbrev ObstructionSpace (A : FilteredAction ι G K) (H : Subgroup G) (j s : ℕ) :=
  (H → Fiber A s → K) ⧸ LinearMap.range (coboundary A H j s)

/-- Explicit arithmetic obstruction map on `truncEigenSub A H j (s + 1)` landing in
`ObstructionSpace A H j s`. -/
def arithObstruction (A : FilteredAction ι G K) (H : Subgroup G) (j s : ℕ) :
    truncEigenSub A H j (s + 1) →ₗ[K] ObstructionSpace A H j s where
  toFun v' := (LinearMap.range (coboundary A H j s)).mkQ
    (fun g i => A.act g.val (extLayer A j (s + 1) v'.val) i.val)
  map_add' u v := by
    rw [← map_add]
    congr 1
    funext g i
    simp [map_add]
  map_smul' a v := by
    rw [← map_smul]
    congr 1
    funext g i
    simp [map_smul]

/-- Exact lift criterion: for `s < j`, an `H`-equivariant vector in `U^[s + 1]`
lifts to `U^[s]` if and only if its class in `ObstructionSpace A H j s` vanishes. -/
theorem lift_iff_obstruction_zero (A : FilteredAction ι G K) (H : Subgroup G) {j s : ℕ}
    (hs : s < j) (v' : truncEigenSub A H j (s + 1)) :
    (∃ v : truncEigenSub A H j s, stepResEigen A H j s v = v') ↔
      arithObstruction A H j s v' = 0 := by
  have hfiber_act : ∀ (c : Fiber A s → K) (g : G) (i : ι), s ≤ A.w i →
      A.act g (extLayer A j s (fiberEmbed A j s c)) i =
        A.t g ^ s * extLayer A j s (fiberEmbed A j s c) i := by
    intro c g i hi
    apply A.graded s _ _ g i hi
    intro k hk
    by_cases hle : A.w k ≤ j
    · simp [extLayer, fiberEmbed, hk.le, hle, hk.ne']
    · simp [extLayer, hle]
  have hpad_ext : extLayer A j s (stepPad A j s v'.val) = extLayer A j (s + 1) v'.val := by
    funext i
    simp only [extLayer, stepPad, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs <;> first | rfl | omega
  constructor
  · rintro ⟨v, hv⟩
    change Submodule.Quotient.mk _ = 0
    rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
    refine ⟨fun i => v.val ⟨i.val, i.property.ge, i.property.le.trans hs.le⟩, ?_⟩
    funext g i
    let c : Fiber A s → K := fun k => v.val ⟨k.val, k.property.ge, k.property.le.trans hs.le⟩
    have hsplit : v.val = stepPad A j s v'.val + fiberEmbed A j s c := by
      funext k
      by_cases h1 : s < A.w k.val
      · have h0 := congrFun (congrArg Subtype.val hv) ⟨k.val, h1, k.property.2⟩
        have hne : A.w k.val ≠ s := by omega
        change v.val k = stepPad A j s v'.val k + fiberEmbed A j s c k
        simp only [stepPad, fiberEmbed, LinearMap.coe_mk, AddHom.coe_mk, h1, hne, ↓reduceDIte,
          add_zero, ← h0]
        rfl
      · have hws : A.w k.val = s := by have := k.property.1; omega
        change v.val k = stepPad A j s v'.val k + fiberEmbed A j s c k
        simp only [stepPad, fiberEmbed, LinearMap.coe_mk, AddHom.coe_mk, hws, lt_irrefl,
          ↓reduceDIte, zero_add, c]
    have hg := congrFun (v.property g.val g.property) ⟨i.val, i.property.ge, i.property.le.trans hs.le⟩
    change A.act g.val (extLayer A j s v.val) i.val = A.t g.val ^ j * c i at hg
    rw [hsplit, map_add, map_add, hpad_ext, Pi.add_apply,
      hfiber_act c g.val i.val i.property.ge] at hg
    have hi_fib : extLayer A j s (fiberEmbed A j s c) i.val = c i := by
      simp only [extLayer, fiberEmbed, LinearMap.coe_mk, AddHom.coe_mk,
        i.property, le_rfl, hs.le, and_self, ↓reduceDIte]
    rw [hi_fib] at hg
    change (A.t g.val ^ j - A.t g.val ^ s) * c i =
      A.act g.val (extLayer A j (s + 1) v'.val) i.val
    linear_combination -hg
  · intro hzero
    change Submodule.Quotient.mk _ = 0 at hzero
    rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range] at hzero
    obtain ⟨c, hc⟩ := hzero
    let v0 : Layer A j s → K := stepPad A j s v'.val + fiberEmbed A j s c
    have hv0_res : stepRes A j s v0 = v'.val := by
      funext k
      have hk1 : s < A.w k.val := k.property.1
      have hne : A.w k.val ≠ s := by omega
      change stepPad A j s v'.val ⟨k.val, Nat.le_of_succ_le k.property.1, k.property.2⟩ +
        fiberEmbed A j s c ⟨k.val, Nat.le_of_succ_le k.property.1, k.property.2⟩ = v'.val k
      simp only [stepPad, fiberEmbed, LinearMap.coe_mk, AddHom.coe_mk, hk1, hne, ↓reduceDIte,
        add_zero]
    have hv0_eig : truncEigen A H j s v0 := by
      intro g hg
      funext k
      by_cases h1 : s < A.w k.val
      · have hq := congrFun (stepRes_truncAct A j s g v0) ⟨k.val, h1, k.property.2⟩
        rw [hv0_res, v'.property g hg] at hq
        have hne : A.w k.val ≠ s := by omega
        have hv0k : v0 k = v'.val ⟨k.val, h1, k.property.2⟩ := by
          change stepPad A j s v'.val k + fiberEmbed A j s c k = _
          simp only [stepPad, fiberEmbed, LinearMap.coe_mk, AddHom.coe_mk, h1, hne, ↓reduceDIte,
            add_zero]
        change truncAct A j s g v0 k = A.t g ^ j * v0 k
        rw [hv0k]
        exact hq
      · have hws : A.w k.val = s := by have := k.property.1; omega
        change A.act g (extLayer A j s v0) k.val = A.t g ^ j * v0 k
        rw [show extLayer A j s v0 =
              extLayer A j (s + 1) v'.val + extLayer A j s (fiberEmbed A j s c) by
            simp only [v0, map_add, hpad_ext],
          map_add, Pi.add_apply, hfiber_act c g k.val k.property.1]
        have hcg := congrFun (congrFun hc ⟨g, hg⟩) ⟨k.val, hws⟩
        change (A.t g ^ j - A.t g ^ s) * c ⟨k.val, hws⟩ =
          A.act g (extLayer A j (s + 1) v'.val) k.val at hcg
        have hk_fib : extLayer A j s (fiberEmbed A j s c) k.val = c ⟨k.val, hws⟩ := by
          simp only [extLayer, fiberEmbed, LinearMap.coe_mk, AddHom.coe_mk,
            hws, le_rfl, hs.le, and_self, ↓reduceDIte]
        have hk_v0 : v0 k = c ⟨k.val, hws⟩ := by
          change stepPad A j s v'.val k + fiberEmbed A j s c k = _
          simp only [stepPad, fiberEmbed, LinearMap.coe_mk, AddHom.coe_mk, hws, lt_irrefl,
            ↓reduceDIte, zero_add]
        rw [hk_fib, hk_v0]
        linear_combination -hcg
    exact ⟨⟨v0, hv0_eig⟩, Subtype.ext hv0_res⟩

/-! ## Descending induction constructing `FilteredAction.TateComparison` -/

/-- Pullback-obstruction comparison data for a fixed Tate weight `j` on `H`,
replacing the direct `TateComparison.compare` assumption in `TateQuotient.lean`. -/
structure ObstructionData (A : FilteredAction ι G K) (e : (ι → K) →ₗ[K] K)
    (H : Subgroup G) (j : ℕ) [Algebra ℚ K] where
  /-- Distinct Tate characters on `H` separate weight `j` from all other occurring weights. -/
  distinct : ∀ s, s ≤ A.height → s ≠ j → ∃ g ∈ H, A.t g ^ j ≠ A.t g ^ s
  /-- Space of rational maps `Hom(T_j, U^[s])` for `0 ≤ s ≤ j`. -/
  ratMap : ∀ s, s ≤ j → Type
  /-- Additive group structure on rational maps. -/
  [ratGroup : ∀ s (hs : s ≤ j), AddCommGroup (ratMap s hs)]
  /-- `ℚ`-vector space structure on rational maps. -/
  [ratModule : ∀ s (hs : s ≤ j), Module ℚ (ratMap s hs)]
  /-- Realization of rational maps into `H`-equivariant maps on `U^[s]`. -/
  realize : ∀ s (hs : s ≤ j), ratMap s hs →ₗ[ℚ] truncEigenSub A H j s
  /-- Marked pure generators identify the top layer `s = j` after extending scalars. -/
  top_span : Submodule.span K (Set.range (realize j le_rfl)) = ⊤
  /-- Rational quotient restriction `Hom(T_j, U^[s]) → Hom(T_j, U^[s + 1])`. -/
  stepRes : ∀ s (hs : s < j), ratMap s hs.le →ₗ[ℚ] ratMap (s + 1) hs
  /-- Compatibility of `stepRes` with `stepResEigen`. -/
  step_comm : ∀ s (hs : s < j) (x : ratMap s hs.le),
    stepResEigen A H j s (realize s hs.le x) = realize (s + 1) hs (stepRes s hs x)
  /-- Rational extension group `Ext¹_{MT(K)}(1, ℚ(j - s))^{m_s}` for `s < j`. -/
  extGroup : ∀ s, s < j → Type
  /-- Additive group structure on the rational extension group. -/
  [extGroupAdd : ∀ s (hs : s < j), AddCommGroup (extGroup s hs)]
  /-- `ℚ`-vector space structure on the rational extension group. -/
  [extGroupMod : ∀ s (hs : s < j), Module ℚ (extGroup s hs)]
  /-- Rational pullback obstruction map `Hom(T_j, U^[s + 1]) → Ext¹`. -/
  ratObs : ∀ s (hs : s < j), ratMap (s + 1) hs →ₗ[ℚ] extGroup s hs
  /-- Exactness of the rational lift sequence: vanishing obstruction gives a rational lift. -/
  rat_lift : ∀ s (hs : s < j) (x : ratMap (s + 1) hs),
    ratObs s hs x = 0 → ∃ y : ratMap s hs.le, stepRes s hs y = x
  /-- Comparison map `K ⊗[ℚ] Ext¹ → ObstructionSpace` (eq. (3.4) for `K = ℚ₂`). -/
  comp : ∀ s (hs : s < j), K ⊗[ℚ] extGroup s hs →ₗ[K] ObstructionSpace A H j s
  /-- Injectivity of the comparison map (supplied by `DyadicExtensionInjection`). -/
  comp_inj : ∀ s (hs : s < j), Function.Injective (comp s hs)
  /-- Naturality identifying the arithmetic pullback obstruction with the realized class. -/
  comp_comm : ∀ s (hs : s < j) (x : ratMap (s + 1) hs),
    arithObstruction A H j s (realize (s + 1) hs x) =
      comp s hs ((1 : K) ⊗ₜ[ℚ] ratObs s hs x)
  /-- Closure of the rational lift images under `e u • v - e v • u`. -/
  closed : ∀ u v : ratMap 0 (Nat.zero_le j),
    e (extLayer A j 0 (realize 0 (Nat.zero_le j) u).val) •
        extLayer A j 0 (realize 0 (Nat.zero_le j) v).val -
      e (extLayer A j 0 (realize 0 (Nat.zero_le j) v).val) •
        extLayer A j 0 (realize 0 (Nat.zero_le j) u).val ∈
      Set.range (fun x : ratMap 0 (Nat.zero_le j) =>
        extLayer A j 0 (realize 0 (Nat.zero_le j) x).val)
  /-- Maximality of `K₀`: no nonzero rational Tate line is annihilated by `e`. -/
  detects : ∀ x : ratMap 0 (Nat.zero_le j),
    e (extLayer A j 0 (realize 0 (Nat.zero_le j) x).val) = 0 →
      extLayer A j 0 (realize 0 (Nat.zero_le j) x).val = 0

attribute [instance] ObstructionData.ratGroup ObstructionData.ratModule
  ObstructionData.extGroupAdd ObstructionData.extGroupMod

/-- Descending induction from `s = j` down to `s = 0`: at every weight step
`s ≤ j`, the `H`-equivariant maps `T_{j,K} → U^[s]` are spanned over `K` by the
realizations of rational maps. -/
theorem descending_lifts_span [Algebra ℚ K]
    {A : FilteredAction ι G K} {e : (ι → K) →ₗ[K] K} {H : Subgroup G} {j : ℕ}
    (hj : j ≤ A.height) (D : ObstructionData A e H j) :
    ∀ s (hs : s ≤ j), Submodule.span K (Set.range (D.realize s hs)) = ⊤ := by
  suffices ∀ d : ℕ, ∀ s (hs : s ≤ j), j - s = d →
      Submodule.span K (Set.range (D.realize s hs)) = ⊤ by
    intro s hs
    exact this (j - s) s hs rfl
  intro d
  induction d with
  | zero =>
    intro s hs hdiff
    have hsj : s = j := by omega
    subst hsj
    exact D.top_span
  | succ d ih =>
    intro s hs hdiff
    have hs_lt : s < j := by omega
    have hih : Submodule.span K (Set.range (D.realize (s + 1) hs_lt)) = ⊤ :=
      ih (s + 1) hs_lt (by omega)
    rw [eq_top_iff]
    intro v _
    let v' : truncEigenSub A H j (s + 1) := stepResEigen A H j s v
    have hobs0 : arithObstruction A H j s v' = 0 :=
      (lift_iff_obstruction_zero A H hs_lt v').mp ⟨v, rfl⟩
    have hv'_span : v' ∈ Submodule.span K
        (D.realize (s + 1) hs_lt '' (LinearMap.ker (D.ratObs s hs_lt) : Set _)) :=
      ker_baseChange_eq_span_of_injective
        (D.ratObs s hs_lt) (arithObstruction A H j s)
        (D.realize (s + 1) hs_lt) hih
        (D.comp s hs_lt) (D.comp_inj s hs_lt) (D.comp_comm s hs_lt)
        v' hobs0
    have hinj := trunc_lift_unique A H (D.distinct s (by omega) hs_lt.ne)
    have hmem_image : v' ∈ Submodule.map (stepResEigen A H j s)
        (Submodule.span K (Set.range (D.realize s hs))) := by
      rw [Submodule.map_span]
      refine Submodule.span_mono ?_ hv'_span
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy⟩ := D.rat_lift s hs_lt x hx
      refine ⟨D.realize s hs y, ⟨y, rfl⟩, ?_⟩
      rw [D.step_comm s hs_lt y, hy]
    obtain ⟨w, hw_mem, hw_eq⟩ := Submodule.mem_map.mp hmem_image
    have hvw : w = v := hinj hw_eq
    exact hvw ▸ hw_mem

/-- Construction of `FilteredAction.TateComparison` from `ObstructionData`,
discharging the `compare` axiom of `TateQuotient.lean`. -/
def tateComparisonOfObstructions [Algebra ℚ K]
    (A : FilteredAction ι G K) (e : (ι → K) →ₗ[K] K) (H : Subgroup G) (j : ℕ)
    (hj : j ≤ A.height) (D : ObstructionData A e H j) :
    A.TateComparison e H j where
  lifts := Set.range (fun x : D.ratMap 0 (Nat.zero_le j) =>
    extLayer A j 0 (D.realize 0 (Nat.zero_le j) x).val)
  closed := by
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    exact D.closed u v
  detects := by
    rintro _ ⟨x, rfl⟩ hx
    exact D.detects x hx
  compare v hv := by
    have hsup : ∀ i, j < A.w i → v i = 0 :=
      eigen_support_le A H j (fun m hm1 hm2 => D.distinct m hm2 hm1.ne') v hv
    have htrunc : truncEigen A H j 0 (resLayer A j 0 v) :=
      (eigen_iff_truncEigen_zero A H j v hsup).mp hv
    have hspan0 : (⟨resLayer A j 0 v, htrunc⟩ : truncEigenSub A H j 0) ∈
        Submodule.span K (Set.range (D.realize 0 (Nat.zero_le j))) :=
      (descending_lifts_span hj D 0 (Nat.zero_le j)).symm ▸ Submodule.mem_top
    let emb : truncEigenSub A H j 0 →ₗ[K] (ι → K) :=
      (extLayer A j 0).comp (truncEigenSub A H j 0).subtype
    have hemb_v : emb ⟨resLayer A j 0 v, htrunc⟩ = v := by
      funext i
      by_cases hle : A.w i ≤ j
      · simp [emb, extLayer, resLayer, hle]
      · have hgt : j < A.w i := Nat.lt_of_not_le hle
        simp [emb, extLayer, hle, hsup i hgt]
    have hmap : emb ⟨resLayer A j 0 v, htrunc⟩ ∈
        Submodule.map emb (Submodule.span K (Set.range (D.realize 0 (Nat.zero_le j)))) :=
      Submodule.mem_map_of_mem hspan0
    rw [hemb_v, Submodule.map_span, ← Set.range_comp] at hmap
    exact hmap

/-- Full arithmetic dual span on `U = W / K₀` deduced directly from
`ObstructionData` at every weight `j ≤ A.height`. -/
theorem span_of_obstructions [Algebra ℚ K] [Fintype ι]
    (A : FilteredAction ι G K) (e : (ι → K) →ₗ[K] K) (H : Subgroup G)
    (obs : ∀ j, j ≤ A.height → ObstructionData A e H j)
    (u : G → ι → K) (hu : ∀ x : ι → K, ∀ g, ∑ i, x i * u g i = e (A.act g x)) :
    Submodule.span K (Set.range fun g : H => u g.val) = ⊤ :=
  A.span e H (fun j hj => tateComparisonOfObstructions A e H j hj (obs j hj)) u hu

/-- Construct a `ReducedRow R` (from `RowDescent.lean`) directly from
`ObstructionData` over all finite-index subgroups, without postulating
`TateComparison.compare`. -/
def reducedRowOfObstructions [Algebra ℚ K] {R : RowTheory G K}
    (ι : Type) [Fintype ι] (A : FilteredAction ι G K)
    (e : (ι → K) →ₗ[K] K) (u : G → ι → K) (v : ι → ℂ)
    (pairing : ∀ x : ι → K, ∀ g, ∑ i, x i * u g i = e (A.act g x))
    (adm : R.presented ι u v)
    (obs : ∀ H : Subgroup G, H.index ≠ 0 → ∀ j, j ≤ A.height → ObstructionData A e H j) :
    ReducedRow R where
  ι := ι
  finite := inferInstance
  A := A
  e := e
  u := u
  v := v
  pairing := pairing
  adm := adm
  cmp H hH j hj := tateComparisonOfObstructions A e H j hj (obs H hH j hj)

/-! ## End-to-end bridge from mod-`2^a` integral towers to `TateComparison` over `ℚ_[2]` -/

/-- Integral mod-`2^a` pullback-obstruction data over `ℚ_[2]`, supplying the
injectivity hypothesis `comp_inj` directly from `DyadicInjection.directed_dyadic_rational_injective`. -/
structure DyadicObstructionData (A : FilteredAction ι G ℚ_[2]) (e : (ι → ℚ_[2]) →ₗ[ℚ_[2]] ℚ_[2])
    (H : Subgroup G) (j : ℕ) where
  /-- Distinct dyadic Tate characters on `H` separate weight `j` from all other occurring weights. -/
  distinct : ∀ s, s ≤ A.height → s ≠ j → ∃ g ∈ H, A.t g ^ j ≠ A.t g ^ s
  /-- Space of rational maps `Hom(T_j, U^[s])` for `0 ≤ s ≤ j`. -/
  ratMap : ∀ s, s ≤ j → Type
  /-- Additive group structure on rational maps. -/
  [ratGroup : ∀ s (hs : s ≤ j), AddCommGroup (ratMap s hs)]
  /-- `ℚ`-vector space structure on rational maps. -/
  [ratModule : ∀ s (hs : s ≤ j), Module ℚ (ratMap s hs)]
  /-- Realization of rational maps into `H`-equivariant maps on `U^[s]`. -/
  realize : ∀ s (hs : s ≤ j), ratMap s hs →ₗ[ℚ] truncEigenSub A H j s
  /-- Marked pure generators identify the top layer `s = j` after extending scalars. -/
  top_span : Submodule.span ℚ_[2] (Set.range (realize j le_rfl)) = ⊤
  /-- Rational quotient restriction `Hom(T_j, U^[s]) → Hom(T_j, U^[s + 1])`. -/
  stepRes : ∀ s (hs : s < j), ratMap s hs.le →ₗ[ℚ] ratMap (s + 1) hs
  /-- Compatibility of `stepRes` with `stepResEigen`. -/
  step_comm : ∀ s (hs : s < j) (x : ratMap s hs.le),
    stepResEigen A H j s (realize s hs.le x) = realize (s + 1) hs (stepRes s hs x)
  /-- Integral motivic extension source `M_s` (e.g. `H¹_mot(K, ℤ(j - s))^{m_s}`). -/
  intSource : ∀ s, s < j → Type
  /-- Additive group structure on `intSource`. -/
  [intGroup : ∀ s (hs : s < j), AddCommGroup (intSource s hs)]
  /-- Finite subsets of `intSource` lie in finitely generated `2`-saturated subgroups. -/
  intCover : ∀ s (hs : s < j) (S : Finset (intSource s hs)),
    ∃ L : AddSubgroup (intSource s hs),
      Module.Finite ℤ L ∧ DyadicInjection.TwoSaturated L ∧ ∀ m ∈ S, m ∈ L
  /-- Projective `2`-power torsion tower (e.g. `H¹(G_K, μ_{2^a}^{⊗(j - s)})^{m_s}`). -/
  tower : ∀ s, s < j → DyadicInjection.TorsionTower
  /-- Compatible finite-coefficient comparison maps `red_a : M_s →+ H_a`. -/
  red : ∀ s (hs : s < j) (a : ℕ), intSource s hs →+ (tower s hs).H a
  /-- Transition compatibility of `red`. -/
  red_compat : ∀ s (hs : s < j) (a : ℕ) (x : intSource s hs),
    (tower s hs).step a (red s hs (a + 1) x) = red s hs a x
  /-- Mod-`2^a` kernel injectivity (`L / 2^a L ↪ H_a`). -/
  red_inj : ∀ s (hs : s < j) (a : ℕ), 0 < a → ∀ x : intSource s hs,
    red s hs a x = 0 → ∃ y : intSource s hs, x = ((2 : ℤ) ^ a) • y
  /-- Integral-to-rational comparison map `InvLimit (tower s hs) → ObstructionSpace`
  with `2`-power torsion kernel (from bounded continuous cochain denominators). -/
  intMap : ∀ s (hs : s < j),
    DyadicInjection.InvLimit (tower s hs) →ₗ[ℤ_[2]] ObstructionSpace A H j s
  /-- Kernel of `intMap` is `2`-power torsion. -/
  intMap_ker : ∀ s (hs : s < j) (x : DyadicInjection.InvLimit (tower s hs)),
    intMap s hs x = 0 → ∃ k : ℕ, ((2 : ℤ_[2]) ^ k) • x = 0
  /-- Rational pullback obstruction map landing in `ℚ ⊗[ℤ] intSource`. -/
  ratObs : ∀ s (hs : s < j), ratMap (s + 1) hs →ₗ[ℚ] (ℚ ⊗[ℤ] intSource s hs)
  /-- Exactness of the rational lift sequence. -/
  rat_lift : ∀ s (hs : s < j) (x : ratMap (s + 1) hs),
    ratObs s hs x = 0 → ∃ y : ratMap s hs.le, stepRes s hs y = x
  /-- Naturality identifying the arithmetic obstruction with the global dyadic realization. -/
  obs_comm : ∀ s (hs : s < j) (x : ratMap (s + 1) hs),
    arithObstruction A H j s (realize (s + 1) hs x) =
      DyadicInjection.globalRealization (red s hs) (red_compat s hs) (intMap s hs)
        ((1 : ℚ_[2]) ⊗ₜ[ℚ] ratObs s hs x)
  /-- Closure of the rational lift images under `e u • v - e v • u`. -/
  closed : ∀ u v : ratMap 0 (Nat.zero_le j),
    e (extLayer A j 0 (realize 0 (Nat.zero_le j) u).val) •
        extLayer A j 0 (realize 0 (Nat.zero_le j) v).val -
      e (extLayer A j 0 (realize 0 (Nat.zero_le j) v).val) •
        extLayer A j 0 (realize 0 (Nat.zero_le j) u).val ∈
      Set.range (fun x : ratMap 0 (Nat.zero_le j) =>
        extLayer A j 0 (realize 0 (Nat.zero_le j) x).val)
  /-- Maximality of `K₀`: no nonzero rational Tate line is annihilated by `e`. -/
  detects : ∀ x : ratMap 0 (Nat.zero_le j),
    e (extLayer A j 0 (realize 0 (Nat.zero_le j) x).val) = 0 →
      extLayer A j 0 (realize 0 (Nat.zero_le j) x).val = 0

attribute [instance] DyadicObstructionData.ratGroup DyadicObstructionData.ratModule
  DyadicObstructionData.intGroup

/-- Convert `DyadicObstructionData` into `ObstructionData`, discharging
`comp_inj` directly via `DyadicInjection.directed_dyadic_rational_injective`. -/
def DyadicObstructionData.toObstructionData
    {A : FilteredAction ι G ℚ_[2]} {e : (ι → ℚ_[2]) →ₗ[ℚ_[2]] ℚ_[2]}
    {H : Subgroup G} {j : ℕ} (D : DyadicObstructionData A e H j) :
    ObstructionData A e H j where
  distinct := D.distinct
  ratMap := D.ratMap
  realize := D.realize
  top_span := D.top_span
  stepRes := D.stepRes
  step_comm := D.step_comm
  extGroup s hs := ℚ ⊗[ℤ] D.intSource s hs
  ratObs := D.ratObs
  rat_lift := D.rat_lift
  comp s hs := DyadicInjection.globalRealization (D.red s hs) (D.red_compat s hs) (D.intMap s hs)
  comp_inj s hs := DyadicInjection.directed_dyadic_rational_injective
    (D.red s hs) (D.red_compat s hs) (D.red_inj s hs) (D.intCover s hs)
    (D.intMap s hs) (D.intMap_ker s hs)
  comp_comm := D.obs_comm
  closed := D.closed
  detects := D.detects

/-- End-to-end construction of `FilteredAction.TateComparison` over `ℚ_[2]`
directly from mod-`2^a` integral comparison towers. -/
def tateComparisonOfDyadicTowers
    (A : FilteredAction ι G ℚ_[2]) (e : (ι → ℚ_[2]) →ₗ[ℚ_[2]] ℚ_[2])
    (H : Subgroup G) (j : ℕ) (hj : j ≤ A.height)
    (D : DyadicObstructionData A e H j) :
    A.TateComparison e H j :=
  tateComparisonOfObstructions A e H j hj D.toObstructionData

/-- End-to-end full arithmetic dual span on `U = W / K₀` over `ℚ_[2]` deduced
directly from mod-`2^a` integral comparison towers at every weight `j ≤ A.height`. -/
theorem span_of_dyadic_towers [Fintype ι]
    (A : FilteredAction ι G ℚ_[2]) (e : (ι → ℚ_[2]) →ₗ[ℚ_[2]] ℚ_[2]) (H : Subgroup G)
    (obs : ∀ j, j ≤ A.height → DyadicObstructionData A e H j)
    (u : G → ι → ℚ_[2]) (hu : ∀ x : ι → ℚ_[2], ∀ g, ∑ i, x i * u g i = e (A.act g x)) :
    Submodule.span ℚ_[2] (Set.range fun g : H => u g.val) = ⊤ :=
  span_of_obstructions A e H (fun j hj => (obs j hj).toObstructionData) u hu

end Filtered

end OddZeta.V3.TateObstruction

#lint+ docBlameThm
