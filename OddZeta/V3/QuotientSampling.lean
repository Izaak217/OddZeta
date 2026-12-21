module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientGrid
public import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientSampling · v3.0.0

Linear recovery from the first d entries in an arithmetic progression. The proof
uses the exact ideal of universal weights instead of a confluent determinant.
Conversely, a shorter recurrence with nonzero last coefficient yields a nonzero
class invisible along the entire infinite progression.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient

open Polynomial Finset

variable {F : Type*} [Field F] {D : F[X]}

/-- The power substitution on polynomials of degree below d, followed by reduction. -/
def substitute (hD : D.Monic) (h : ℕ) :
    degreeLT F D.natDegree →ₗ[F] degreeLT F D.natDegree where
  toFun W := ⟨(W.val.comp (X ^ h)) %ₘ D,
    mem_degreeLT.mpr ((degree_modByMonic_lt _ hD).trans_le degree_le_natDegree)⟩
  map_add' W V := by
    apply Subtype.ext
    change ((W.val + V.val).comp (X ^ h)) %ₘ D = _
    rw [add_comp, add_modByMonic]
    rfl
  map_smul' a W := by
    apply Subtype.ext
    change ((a • W.val).comp (X ^ h)) %ₘ D = _
    rw [smul_comp, smul_modByMonic]
    rfl

/-- No relation below the dimension gives a polynomial basis after the step map. -/
theorem power_basis (hD : D.Monic) (hd : 0 < D.natDegree) {h : ℕ}
    (hfree : ∀ W : F[X], W ≠ 0 → D ∣ W.comp (X ^ h) → D.natDegree ≤ W.natDegree)
    (Q : F[X]) : ∃ W : F[X], W.natDegree < D.natDegree ∧ D ∣ W.comp (X ^ h) - Q := by
  let : FiniteDimensional F (degreeLT F D.natDegree) :=
    Module.Finite.equiv (degreeLTEquiv F D.natDegree).symm
  have hinj : Function.Injective (substitute hD h) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro W hW
    apply Subtype.ext
    change W.val = 0
    by_contra hw
    have hw' : W.val.natDegree < D.natDegree :=
      (natDegree_lt_iff_degree_lt hw).mpr (mem_degreeLT.mp W.property)
    apply hw'.not_ge
    apply hfree W.val hw
    apply (modByMonic_eq_zero_iff_dvd hD).mp
    exact congrArg Subtype.val hW
  obtain ⟨W, hw⟩ := LinearMap.surjective_of_injective hinj
    ⟨Q %ₘ D, mem_degreeLT.mpr ((degree_modByMonic_lt _ hD).trans_le degree_le_natDegree)⟩
  refine ⟨W.val, ?_, ?_⟩
  · by_cases hn : W.val = 0
    · rwa [hn, natDegree_zero]
    exact (natDegree_lt_iff_degree_lt hn).mpr (mem_degreeLT.mp W.property)
  · apply (modByMonic_eq_zero_iff_dvd hD).mp
    rw [sub_modByMonic, sub_eq_zero]
    exact congrArg Subtype.val hw

/-- At any origin the first d observations separate all classes if the step
substitution admits no short annihilator. -/
theorem progression_zero (hD : D.Monic) (h0 : D.coeff 0 ≠ 0) (hd : 0 < D.natDegree)
    {h : ℕ} (hfree : ∀ W : F[X], W ≠ 0 → D ∣ W.comp (X ^ h) → D.natDegree ≤ W.natDegree)
    (b : ℕ) (P : F[X]) :
    (∀ j < D.natDegree, residual D P (b + j * h) = 0) ↔ D ∣ P := by
  constructor
  · intro hp
    apply (residual_separates hD h0 hd P (b + (D.natDegree - 1) * h)).mp
    intro Q
    obtain ⟨W, hw, hwQ⟩ := power_basis hD hd hfree Q
    let a := D.natDegree - 1 - W.natDegree
    have ha : a + W.natDegree = D.natDegree - 1 := by unfold a; omega
    have he : window W (residual D P) (b + a * h) h = 0 := by
      apply sum_eq_zero
      intro i _
      rw [Nat.add_assoc, ← Nat.add_mul, hp _ (by omega), mul_zero]
    rw [window_residual hD h0 hd, Nat.add_assoc, ← Nat.add_mul, ha] at he
    rw [mul_comm P Q]
    have hdr : D ∣ W.comp (X ^ h) * P - Q * P := by
      rw [← sub_mul]
      exact dvd_mul_of_dvd_left hwQ P
    rw [← residual_congr hD hdr]
    exact he
  · exact fun hp j _ => residual_zero hD hp _

/-- Linear map from a reduced numerator to the finite vector of d observations. -/
def sampleMap (D : F[X]) (b h : ℕ) :
    degreeLT F D.natDegree →ₗ[F] (Fin D.natDegree → F) :=
  LinearMap.pi fun j => (residualLinear D (b + j.val * h)).comp (degreeLT F D.natDegree).subtype

/-- For a square observation map the zero criterion suffices for linear inversion. -/
theorem sample_bijective (hD : D.Monic) (b h : ℕ)
    (hdet : ∀ P : F[X], (∀ j < D.natDegree, residual D P (b + j * h) = 0) → D ∣ P) :
    Function.Bijective (sampleMap D b h) := by
  let e := degreeLTEquiv F D.natDegree
  have hinj : Function.Injective (sampleMap D b h) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro W hw
    have he := (modByMonic_eq_zero_iff_dvd hD).mpr (hdet W.val
      (fun j hj => congrFun hw ⟨j, hj⟩))
    rw [(modByMonic_eq_self_iff hD).mpr (by
      rw [degree_eq_natDegree hD.ne_zero]
      exact mem_degreeLT.mp W.property)] at he
    exact Subtype.ext he
  refine ⟨hinj, fun y => ?_⟩
  have hsur : Function.Surjective ((sampleMap D b h).comp e.symm.toLinearMap) :=
    LinearMap.surjective_of_injective (hinj.comp e.symm.injective)
  obtain ⟨x, hx⟩ := hsur y
  exact ⟨e.symm x, hx⟩

/-- A short annihilator gives a nontrivial kernel on the first d observations. -/
theorem short_kernel (hD : D.Monic) (h0 : D.coeff 0 ≠ 0) (hd : 0 < D.natDegree)
    {W : F[X]} {h : ℕ} (hw : W ≠ 0) (hs : W.natDegree < D.natDegree)
    (ha : D ∣ W.comp (X ^ h)) (b : ℕ) :
    ∃ P : F[X], ¬D ∣ P ∧ ∀ j < D.natDegree, residual D P (b + j * h) = 0 := by
  by_contra he
  have hdet (P : F[X]) (hp : ∀ j < D.natDegree, residual D P (b + j * h) = 0) : D ∣ P :=
    Classical.byContradiction fun hn => he ⟨P, hn, hp⟩
  obtain ⟨P, hP⟩ := (sample_bijective hD b h hdet).2
    (fun j => if j.val = 0 then 1 else 0)
  have hv (j : ℕ) (hj : j < D.natDegree) :
      residual D P.val (b + j * h) = if j = 0 then 1 else 0 :=
    congrFun hP ⟨j, hj⟩
  have heq := (annihilator_iff hD h0 hd W b h).mpr ha P.val
  rw [window, sum_eq_single_of_mem W.natDegree (mem_range.mpr (Nat.lt_succ_self _))] at heq
  · rw [hv _ (by omega), Nat.sub_self, ite_eq_left rfl, mul_one, coeff_natDegree] at heq
    exact (leadingCoeff_ne_zero.mpr hw) heq
  · intro i hi hi'
    rw [mem_range] at hi
    rw [hv _ (by omega), ite_eq_right (by omega), mul_zero]

/-- Recurrence propagation extends the loss of injectivity to every observed index.
The terminal coefficient in the forward direction is W(0). -/
theorem invisible_class (hD : D.Monic) (h0 : D.coeff 0 ≠ 0) (hd : 0 < D.natDegree)
    {W : F[X]} {h : ℕ} (hw : W.coeff 0 ≠ 0) (hs : W.natDegree < D.natDegree)
    (ha : D ∣ W.comp (X ^ h)) (b : ℕ) :
    ∃ P : F[X], ¬D ∣ P ∧ ∀ j : ℕ, residual D P (b + j * h) = 0 := by
  have hw' : W ≠ 0 := fun hz => hw (by simp [hz])
  obtain ⟨P, hp, he⟩ := short_kernel hD h0 hd hw' hs ha b
  refine ⟨P, hp, ?_⟩
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hj : j < D.natDegree
    · exact he j hj
    let k := j - W.natDegree
    have hk : k + W.natDegree = j := by unfold k; omega
    have hz := (annihilator_iff hD h0 hd W (b + k * h) h).mpr ha P
    rw [window, sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))] at hz
    · rw [Nat.sub_zero, Nat.add_assoc, ← Nat.add_mul, hk] at hz
      exact (mul_eq_zero.mp hz).resolve_left hw
    · intro i hi hi'
      rw [mem_range] at hi
      rw [Nat.add_assoc, ← Nat.add_mul, ih _ (by omega), mul_zero]

variable {ι : Type*} {S : Finset ι} {r d : ι → ℕ} {c : ι → F} {h : ℕ}

/-- For separated admissible orbits the first d samples already detect every class. -/
theorem grid_detects [CharZero F] (hr : ∀ i ∈ S, 0 < r i) (hc : ∀ i ∈ S, c i ≠ 0)
    (hd : 0 < ∑ i ∈ S, r i * d i) (hh : 0 < h) (hs : Separated S r c h)
    (hcop : ∀ i ∈ S, h.Coprime (r i)) (b : ℕ) (P : F[X]) :
    (∀ j < (grid S r d c).natDegree, residual (grid S r d c) P (b + j * h) = 0) ↔
      grid S r d c ∣ P := by
  apply progression_zero (grid_monic hr d c) (grid_nonzero hr hc d) (by rwa [grid_degree hr])
  intro W hw hW
  have he := natDegree_le_of_dvd ((admissible_iff hr hc hh hs hcop d W).mp hW) hw
  rw [grid_degree hr, ← grid_order hr d c h]
  exact he

/-- A linear equivalence over the original field, with ordinary sample order.
Its inverse reconstructs the reduced numerator without choosing any roots. -/
def gridEquiv [CharZero F] (hr : ∀ i ∈ S, 0 < r i) (hc : ∀ i ∈ S, c i ≠ 0)
    (hd : 0 < ∑ i ∈ S, r i * d i) (hh : 0 < h) (hs : Separated S r c h)
    (hcop : ∀ i ∈ S, h.Coprime (r i)) (b : ℕ) :
    degreeLT F (grid S r d c).natDegree ≃ₗ[F] (Fin (grid S r d c).natDegree → F) :=
  LinearEquiv.ofBijective (sampleMap _ b h) (sample_bijective (grid_monic hr d c) b h
    (fun P => (grid_detects hr hc hd hh hs hcop b P).mp))

/-- A noncoprime step loses information even if all indices are made available. -/
theorem grid_collision [CharZero F] (hr : ∀ i ∈ S, 0 < r i) (hc : ∀ i ∈ S, c i ≠ 0)
    (hd : ∀ i ∈ S, 0 < d i) (hh : 0 < h) (hs : Separated S r c h)
    {i : ι} (hi : i ∈ S) (hbad : ¬h.Coprime (r i)) (b : ℕ) :
    ∃ P : F[X], ¬grid S r d c ∣ P ∧
      ∀ j : ℕ, residual (grid S r d c) P (b + j * h) = 0 := by
  have hl : (compressed S r d c h).natDegree < (grid S r d c).natDegree := by
    rw [compressed, grid_degree (lengths_pos hr h), grid_degree hr]
    exact order_loss hr hd hi hbad
  have hn : (compressed S r d c h).coeff 0 ≠ 0 :=
    grid_nonzero (lengths_pos hr h) (fun j hj => pow_ne_zero _ (hc j hj)) d
  exact invisible_class (grid_monic hr d c) (grid_nonzero hr hc d)
    ((Nat.zero_le _).trans_lt hl) hn hl
    ((compressed_iff hr hc hh hs d _).mpr dvd_rfl) b

end OddZeta.V3.Quotient

#lint+ docBlameThm
