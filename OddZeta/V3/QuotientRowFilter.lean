module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientRow
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientRowFilter · v3.0.0

Filter necessity for a fixed multiplier. Injectivity on the interior
target space forces the multiplier to be a unit there. An eliminating
row has the full forward filter as a factor, including its multiplicities.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Obstruction

open Polynomial Finset

variable {F : Type*} [Field F]

variable {H T : F[X]} {s n b h : ℕ}

/-- Full column rank on interior moments, expressed without choosing coordinates. -/
def Detects (H T : F[X]) (b h : ℕ) : Prop :=
  ∀ P : F[X], (∀ j : ℕ, residual H (T * P) (b + j * h) = 0) → H ∣ P

/-- The multiplication map on reduced residue classes. -/
def multiply (hH : H.Monic) (T : F[X]) :
    degreeLT F H.natDegree →ₗ[F] degreeLT F H.natDegree where
  toFun P := ⟨(T * P.val) %ₘ H, mem_degreeLT.mpr
    ((degree_modByMonic_lt _ hH).trans_le degree_le_natDegree)⟩
  map_add' P Q := by
    apply Subtype.ext
    change (T * (P.val + Q.val)) %ₘ H = _
    rw [mul_add, add_modByMonic]
    rfl
  map_smul' a P := by
    apply Subtype.ext
    change (T * (a • P.val)) %ₘ H = _
    rw [mul_smul_comm, smul_modByMonic]
    rfl

/-- Injectivity of the observations forces invertibility of the interior numerator. -/
theorem Detects.inverse (ht : Detects H T b h) (hH : H.Monic) :
    ∃ V, H ∣ T * V - 1 := by
  let : FiniteDimensional F (degreeLT F H.natDegree) :=
    Module.Finite.equiv (degreeLTEquiv F H.natDegree).symm
  have hinj : Function.Injective (multiply hH T) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro P hp
    have hd : H ∣ T * P.val :=
      (modByMonic_eq_zero_iff_dvd hH).mp (congrArg Subtype.val hp)
    have hdiv := ht P.val (fun _ => residual_zero hH hd _)
    have hz := (modByMonic_eq_zero_iff_dvd hH).mpr hdiv
    rw [(modByMonic_eq_self_iff hH).mpr (by
      rw [degree_eq_natDegree hH.ne_zero]
      exact mem_degreeLT.mp P.property)] at hz
    exact Subtype.ext hz
  obtain ⟨V, hv⟩ := LinearMap.surjective_of_injective hinj
    ⟨1 %ₘ H, mem_degreeLT.mpr ((degree_modByMonic_lt _ hH).trans_le degree_le_natDegree)⟩
  refine ⟨V.val, (modByMonic_eq_zero_iff_dvd hH).mp ?_⟩
  rw [sub_modByMonic, sub_eq_zero]
  exact congrArg Subtype.val hv

/-- A fixed full-rank multiplier also separates classes without that multiplier. -/
theorem Detects.raw (ht : Detects H T b h) (hH : H.Monic)
    (P : F[X]) (hp : ∀ j : ℕ, residual H P (b + j * h) = 0) : H ∣ P := by
  obtain ⟨V, hv⟩ := ht.inverse hH
  have hd : H ∣ T * (V * P) - P := by
    rw [← mul_assoc, ← sub_one_mul]
    exact dvd_mul_of_dvd_left hv _
  have hdiv := ht (V * P) (fun j => by rw [residual_congr hH hd, hp])
  have hz := dvd_sub (dvd_mul_of_dvd_right hdiv T) hd
  rwa [sub_sub_cancel] at hz

variable {ι : Type*} {S : Finset ι} {r d : ι → ℕ} {x : ι → F}

/-- A forbidden step remains forbidden for any fixed numerator,
even if all infinitely many samples are available. -/
theorem Detects.coprime [CharZero F] (ht : Detects (grid S r d x) T b h)
    (hr : ∀ i ∈ S, 0 < r i) (hx : ∀ i ∈ S, x i ≠ 0) (hd : ∀ i ∈ S, 0 < d i)
    (hh : 0 < h) (hs : Separated S r x h) : ∀ i ∈ S, h.Coprime (r i) := by
  intro i hi
  by_contra hbad
  obtain ⟨P, hp, hzero⟩ := grid_collision hr hx hd hh hs hi hbad b
  exact hp (ht.raw (grid_monic hr d x) P hzero)

/-- If the multiplier has full column rank, an eliminating row necessarily
has every interior orbit factor. -/
theorem Detects.divides [CharZero F] (ht : Detects (grid S r d x) T b h)
    (hr : ∀ i ∈ S, 0 < r i) (hx : ∀ i ∈ S, x i ≠ 0) (hd : ∀ i ∈ S, 0 < d i)
    (hn : 0 < ∑ i ∈ S, r i * d i) (hh : 0 < h) (hs : Separated S r x h)
    (w : Fin (n + 1) → F)
    (hz : ∀ P, ∑ j, w j * residual (grid S r d x) (T * P) (b + j.val * h) = 0) :
    gridWeights S r d x h ∣ backward w := by
  rw [← compressed_eq (ht.coprime hr hx hd hh hs), ← compressed_iff hr hx hh hs]
  have hH := grid_monic hr d x
  have h0 := grid_nonzero hr hx d
  have hdeg : 0 < (grid S r d x).natDegree := by rwa [grid_degree hr]
  have hdiv : grid S r d x ∣ (backward w).comp (X ^ h) * T := by
    apply (residual_separates hH h0 hdeg _ (b + n * h)).mp
    intro P
    rw [mul_assoc, ← backward_residual hH h0 hdeg]
    exact hz P
  rw [mul_comm] at hdiv
  exact ht _ (fun _ => residual_zero hH hdiv _)

/-- Factoring an order-d filter leaves at most s further degrees in a
window of length d+s+1. The residual factor may have lower degree. -/
theorem row_factor {G : F[X]} (hg : G.Monic) (hn : n = s + G.natDegree)
    (w : Fin (n + 1) → F) (hdiv : G ∣ backward w) :
    ∃ Q : F[X], Q.natDegree ≤ s ∧ row w = G.reverse * Q := by
  let A := backward w /ₘ G
  have he : backward w = G * A := by
    have ha := (backward w).modByMonic_add_div G
    rw [(modByMonic_eq_zero_iff_dvd hg).mpr hdiv, zero_add] at ha
    exact ha.symm
  have hA : A.natDegree ≤ s := by
    unfold A
    rw [natDegree_divByMonic _ hg]
    have := backward_bound w
    omega
  refine ⟨A.reflect s, natDegree_reflect_le.trans (max_le le_rfl hA), ?_⟩
  rw [← reflect_backward, he]
  have hspan : n = G.natDegree + s := hn.trans (Nat.add_comm _ _)
  exact (congrArg (fun k => reflect k (G * A)) hspan).trans (reflect_mul G A le_rfl hA)

end OddZeta.V3.Quotient.Obstruction

#lint+ docBlameThm
