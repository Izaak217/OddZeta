module

import Batteries.Tactic.Lint
public import OddZeta.V3.EllipticElementary
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! # Generation and perfectness in the polynomial tests · v3.0.0

The diagonal element with entries 2 and 1/2 is a product of four
transvections. Its commutators produce the upper group, and swapping
the two axes produces the lower one. The computation is made on
visible elements and imposes no perfectness assumption on arithmetic
congruence subgroups.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Elliptic

open scoped commutatorElement

variable {Γ K I : Type} [Group Γ] [Field K] {ρ : Action Γ K I} {L : Subgroup Γ}

section Derived

variable [CharZero K]

/-- A diagonal element produced by elementary matrices. -/
def diag : V K ≃ₗ[K] V K := up 1 * down 1 * up (-1/2) * down (-2)

/-- Its coordinate-swapped counterpart. -/
def reverseDiag : V K ≃ₗ[K] V K := down 1 * up 1 * down (-1/2) * up (-2)

/-- The diagonal commutator gives an arbitrary upper transvection. -/
theorem diag_comm (a : K) : ⁅diag (K := K),up (a/3)⁆ = up a := by
  apply LinearEquiv.ext
  intro x
  simp only [commutatorElement_def, diag, mul_inv_rev, mul_apply_eq_comp,
    up_apply, down_apply, up_inv_apply, down_inv_apply]
  ext <;> ring

/-- The reversed diagonal commutator gives an arbitrary lower transvection. -/
theorem reverseDiag_comm (a : K) : ⁅reverseDiag (K := K),down (a/3)⁆ = down a := by
  apply LinearEquiv.ext
  intro x
  simp only [commutatorElement_def, reverseDiag, mul_inv_rev, mul_apply_eq_comp,
    up_apply, down_apply, up_inv_apply, down_inv_apply]
  ext <;> ring

/-- Both elementary groups remain visible in the derived subgroup. -/
theorem Elementary.comm (h : Elementary ρ L) : Elementary ρ ⁅L,L⁆ := by
  constructor
  · intro i a
    rw [← diag_comm, map_commutatorElement]
    apply Visible.comm _ (h.upper i _)
    simp only [diag, map_mul]
    exact (((h.upper i _).mul (h.lower i _)).mul (h.upper i _)).mul (h.lower i _)
  · intro i a
    rw [← reverseDiag_comm, map_commutatorElement]
    apply Visible.comm _ (h.lower i _)
    simp only [reverseDiag, map_mul]
    exact (((h.lower i _).mul (h.upper i _)).mul (h.lower i _)).mul (h.upper i _)

end Derived

/-- Factorization into three transvections in the chart with nonzero upper right entry. -/
theorem factor_chart {x y z w : K} (hy : y ≠ 0) (hdet : x*w - y*z = 1) :
    point (down ((w-1)/y) * up y * down ((x-1)/y)) = ((x,z),(y,w)) := by
  ext <;> simp [point, mul_apply_eq_comp] <;> field_simp
  all_goals first | ring1 | linear_combination hdet

/-- How the marked columns change under right multiplication by an upper transvection. -/
theorem point_right (A : V K ≃ₗ[K] V K) (a : K) :
    point (A * up a) = ((point A).1,
      (a*(point A).1.1+(point A).2.1, a*(point A).1.2+(point A).2.2)) := by
  simp only [point, mul_apply_eq_comp, up_apply, mul_zero, add_zero, mul_one, zero_add]
  rw [columns A (a,1)]
  simp only [one_mul]

/-- Each determinant-one matrix on a specified plane is visible, with
the identity retained simultaneously on every other plane. -/
theorem Elementary.plane (h : Elementary ρ L) (i : I) (M : Mat K) (hd : det M = 1) :
    ∃ A, Visible ρ L (isolated i A) ∧ point A = M := by
  rcases M with ⟨⟨x,z⟩,⟨y,w⟩⟩
  change x*w - y*z = 1 at hd
  obtain ⟨a,ha⟩ : ∃ a : K, y+a*x ≠ 0 := by
    by_cases hy : y = 0
    · have hx : x ≠ 0 := by
        intro hx
        rw [hx, hy, zero_mul, zero_mul, sub_zero] at hd
        exact zero_ne_one hd
      exact ⟨1,by simpa [hy] using hx⟩
    · exact ⟨0,by simpa using hy⟩
  have hd' : x*(w+a*z) - (y+a*x)*z = 1 := by linear_combination hd
  let A := down ((w+a*z-1)/(y+a*x)) * up (y+a*x) * down ((x-1)/(y+a*x))
  have hp : point A = ((x,z),(y+a*x,w+a*z)) := factor_chart ha hd'
  refine ⟨A * up (-a),?_,?_⟩
  · simp only [A, map_mul]
    exact (((h.lower i _).mul (h.upper i _)).mul (h.lower i _)).mul (h.upper i _)
  · rw [point_right, hp]
    ext <;> ring

/-- Independent assembly on a finite set of planes. -/
theorem Elementary.assemble (h : Elementary ρ L) (M : I → Mat K)
    (hd : ∀ i, det (M i) = 1) (s : Finset I) :
    ∃ a, Visible ρ L a ∧ (∀ i ∈ s, point (a i) = M i) ∧ ∀ i ∉ s, a i = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,Visible.one,by simp,fun _ _ => rfl⟩
  | @insert i s hi ih =>
    obtain ⟨a,ha,hp,hz⟩ := ih
    obtain ⟨b,hb,hq⟩ := h.plane i (M i) (hd i)
    refine ⟨a * isolated i b,ha.mul hb,?_,?_⟩
    · intro k hk
      rw [Pi.mul_apply]
      rcases Finset.mem_insert.mp hk with rfl|hks
      · rw [hz _ hi, one_mul, isolated_here, hq]
      · have hn : k ≠ i := fun e => hi (e ▸ hks)
        rw [isolated_away hn, mul_one, hp _ hks]
    · intro k hk
      have hn : k ≠ i := fun e => hk (Finset.mem_insert.mpr (Or.inl e))
      have hks : k ∉ s := fun e => hk (Finset.mem_insert.mpr (Or.inr e))
      rw [Pi.mul_apply, isolated_away hn, mul_one, hz _ hks]

/-- Simultaneous special linear points satisfy every regular identity on the subgroup. -/
theorem Elementary.vanish [Fintype I] (h : Elementary ρ L) {f : (I → Mat K) → K}
    (hf : Regular f) (hz : ∀ g ∈ L, f (fun i => point (ρ i g)) = 0)
    (M : I → Mat K) (hd : ∀ i, det (M i) = 1) : f M = 0 := by
  obtain ⟨a,ha,hp,_⟩ := h.assemble M hd Finset.univ
  have he : (fun i => point (a i)) = M := funext fun i => hp i (Finset.mem_univ _)
  rw [← he]
  exact ha _ hf.test hz

end OddZeta.V3.Elliptic

#lint+ docBlameThm
