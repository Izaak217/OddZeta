module

import Batteries.Tactic.Lint
public import OddZeta.V3.PeriodColumns
public import OddZeta.V3.PeriodTable
public import OddZeta.V3.PeriodTensor



/-! # A common finite test for compact and affine coordinates · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Period


open Elliptic Finset
variable {F K I A T : Type} [Field F] [Field K] [Algebra F K] [Fintype I] [Fintype A]

/-- Two independent lists give a spanning list on the product. -/
theorem pair_total {B X Y : Type} [Fintype B] (u : X → A → K) (v : Y → B → K)
    (hu : Submodule.span K (Set.range u) = ⊤)
    (hv : Submodule.span K (Set.range v) = ⊤) :
    Submodule.span K (Set.range fun x : X × Y =>
      fun i : A × B => u x.1 i.1 * v x.2 i.2) = ⊤ := by
  rw [total_iff]
  intro c hc i
  apply (total_iff v).mp hv (fun b => c (i.1,b)) _ i.2
  intro y
  apply (total_iff u).mp hu (fun a => ∑ b, c (a,b) * v y b) _ i.1
  intro x
  have h := hc (x,y)
  rw [Fintype.sum_prod_type] at h
  convert h using 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  exact mul_right_comm _ _ _ |>.trans (mul_assoc _ _ _)

/-- A common finite degree bound on all new columns. -/
abbrev Box (I A : Type) (N : ℕ) := (I → Slot N) × (A → Fin (N+1))

/-- Recover the unbounded code without changing the column. -/
def embed {N : ℕ} (i : Box I A N) : Mark I A :=
  (fun j => ⟨(i.1 j).1.val, (i.1 j).2⟩, fun j => (i.2 j).val)

/-- The arithmetic argument will extend a relation to this product of
determinant-one matrices and affine spaces. -/
theorem full_box [CharZero K] [Infinite K] [DecidableEq I] [DecidableEq A] (N : ℕ) :
    Submodule.span K (Set.range fun t : (I → {M : Mat K // det M = 1}) × (A → K) =>
      fun i : Box I A N => table (fun j => (t.1 j).val) t.2 (embed i)) = ⊤ := by
  have hc := product_total (fun _ : I => fun M : {M : Mat K // det M = 1} =>
    columns N M.val) (fun _ => columns_total N)
  have ha := product_total (fun _ : A => fun x : K => fun i : Fin (N+1) => x^i.val)
    (fun _ => affine_total N)
  exact pair_total _ _ hc ha

end OddZeta.V3.Period

#lint+ docBlameThm
