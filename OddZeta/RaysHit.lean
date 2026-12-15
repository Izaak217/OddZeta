module

import Batteries.Tactic.Lint
public import OddZeta.RaysTensor
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysHit · v0.3.1

Uniform translated hits at the finite-type scale.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Filter Finset Curve Topology


open Asym Real


variable {ι : Type} [Fintype ι] {α : ι → ℝ} {H N : ℕ} {R δ a : ℝ}

/-- Lowering the power at one coordinate controls its tail. -/
def lowered (j i : ι) : ℕ := by
  classical
  exact if i = j then 1 else 2

omit [Fintype ι] in
/-- Every exponent in the lowered product remains at most two. -/
theorem lowered_le (j i : ι) : lowered j i ≤ 2 := by
  unfold lowered
  split <;> decide

/-- A quartic product outside the interior box is bounded by the sum of
the partially quadratic products. -/
theorem outside (hH : 0 < H) (hδ : 0 < δ) (x : ι → ℝ)
    (hx : ∃ i, δ ≤ distZ (x i)) :
    tensor (fun _ => 2) H x ≤ 5/((H:ℝ)*δ)^2 * ∑ j, tensor (lowered j) H x := by
  classical
  obtain ⟨j,hj⟩ := hx
  have ht (l : ι) : 0 ≤ tensor (lowered l) H x :=
    prod_nonneg (fun _ _ => bump_nonneg _ hH _)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (single_le_sum (fun i _ => ht i) (mem_univ j)) (by positivity))
  unfold tensor
  rw [← mul_prod_erase _ _ (mem_univ j),← mul_prod_erase _ (fun i => bump (lowered j i) H (x i))
    (mem_univ j),← mul_assoc]
  have he : lowered j j = 1 := by simp [lowered]
  rw [he]
  refine mul_le_mul (quartic_tail hH hδ hj) ?_ (prod_nonneg
    (fun _ _ => bump_nonneg _ hH _)) (mul_nonneg (by positivity) (bump_nonneg _ hH _))
  exact le_of_eq (prod_congr rfl fun i hi => by simp [lowered,(mem_erase.mp hi).1])

/-- Relative error below one quarter, uniformly in the target center. -/
theorem average_close {m : ι → ℕ} (hm : ∀ i, m i ≤ 2)
    (hH : 0 < H) (β : ι → ℝ) (hR : 0 < R) (hs : Separated α H R)
    (hn : 4*R ≤ N) :
    (N:ℝ)^2/2 ≤ average m H N α β ∧ average m H N α β ≤ (N:ℝ)^2*2 := by
  have hh := abs_le.mp (average_bound hm hH N β hR hs)
  have ht := pow_le_pow_left₀ (by positivity) hn 2
  constructor <;> nlinarith [hh.1,hh.2]

/-- One triangular difference hits all the coordinate lifts at once.
The difference may be negative, which is harmless for lattice directions. -/
theorem translated_hit (hH : 0 < H) (hδ : 0 < δ) (β : ι → ℝ) (hR : 0 < R)
    (hs : Separated α H R) (hn : 4*R ≤ N)
    (hw : 5*((Fintype.card ι:ℝ)+1) ≤ (H:ℝ)*δ) :
    ∃ z : ℤ, |(z:ℝ)| ≤ N ∧ ∀ i, distZ ((z:ℝ)*α i + β i) < δ := by
  classical
  by_contra! hf
  let c := 5/((H:ℝ)*δ)^2
  let x := fun (p : Fin N × Fin N) (i : ι) => (diffMode p:ℝ)*α i + β i
  have hx (p : Fin N × Fin N) : ∃ i, δ ≤ distZ (x p i) := by
    apply hf (diffMode p)
    have hb : |diffMode p| ≤ (N:ℤ) := by rw [abs_le,diffMode]; constructor <;> omega
    exact_mod_cast hb
  have hu (j : ι) := (average_close (lowered_le j) hH β hR hs hn).2
  have hl := (average_close (fun _ : ι => le_refl 2) hH β hR hs hn).1
  have hh : (N:ℝ)^2/2 ≤ c * ((Fintype.card ι:ℝ) * ((N:ℝ)^2*2)) := by
    apply hl.trans
    calc
      _ ≤ ∑ p : Fin N × Fin N, c * ∑ j, tensor (lowered j) H (x p) :=
        sum_le_sum fun p _ => outside hH hδ (x p) (hx p)
      _ = c * ∑ j, average (lowered j) H N α β := by
        rw [← mul_sum,sum_comm]
        rfl
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by unfold c; positivity)
        simpa using sum_le_sum (s := univ) (fun j _ => hu j)
  have hN : (0:ℝ) < N := (by positivity : 0 < 4*R).trans_le hn
  unfold c at hh
  field_simp at hh
  have hv := pow_le_pow_left₀ (by positivity) hw 2
  nlinarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)]

/-- Uniform inhomogeneous approximation with the optimal finite-type loss.
The orbit length grows as the inverse width raised to the given type. -/
theorem FiniteType.translated (h : FiniteType α a) (ha : 0 ≤ a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ β : ι → ℝ,
      ∃ z : ℤ, |(z:ℝ)| ≤ C*(δ⁻¹)^a ∧ ∀ i, distZ ((z:ℝ)*α i + β i) < δ := by
  obtain ⟨B,hB,hb⟩ := h.separated
  let b := 5*((Fintype.card ι:ℝ)+1)
  have hp : 0 < b := by unfold b; positivity
  refine ⟨4*B*(b+1)^a+1,le_add_of_nonneg_left (by positivity),fun δ hδ hu β => ?_⟩
  let H := ⌈b/δ⌉₊
  have hH : 0 < H := Nat.ceil_pos.mpr (by positivity)
  have h₁ : b ≤ (H:ℝ)*δ := (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  have h₂ : (H:ℝ) ≤ (b+1)*δ⁻¹ := by
    rw [← div_eq_mul_inv]
    apply (Nat.ceil_lt_add_one (by positivity : 0 ≤ b/δ)).le.trans
    rw [add_div]
    exact add_le_add le_rfl ((one_le_div hδ).mpr hu)
  have hr : 0 < B*(H:ℝ)^a := by positivity
  obtain ⟨z,hz,hz'⟩ := translated_hit hH hδ β hr (hb H hH) (Nat.le_ceil _) h₁
  refine ⟨z,hz.trans ?_,hz'⟩
  apply (Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 4*(B*(H:ℝ)^a))).le.trans
  have hu' := Real.one_le_rpow ((one_le_inv₀ hδ).mpr hu) ha
  have hv := Real.rpow_le_rpow (Nat.cast_nonneg H) h₂ ha
  rw [Real.mul_rpow (by positivity) (by positivity)] at hv
  rw [add_mul,one_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hB.le)
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)) hu'

end OddZeta.GraphSieve
end

#lint+ docBlameThm
