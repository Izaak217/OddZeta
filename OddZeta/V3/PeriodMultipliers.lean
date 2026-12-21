module

import Batteries.Tactic.Lint
public import OddZeta.V3.PeriodTable
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Convert

/-! # Polynomial actions on the full marked span · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Period


open Elliptic Finset
variable {F K I A T : Type} [Field F] [Field K] [Algebra F K] [Fintype I] [Fintype A]

/-- Functions acting by multiplication on a fixed linear space. -/
def multipliers (W : Submodule F (T → K)) : Subalgebra F (T → K) where
  carrier := {f | ∀ u ∈ W, f * u ∈ W}
  add_mem' := by
    intro p q hp hq u hu
    rw [add_mul]
    exact W.add_mem (hp u hu) (hq u hu)
  mul_mem' := by
    intro p q hp hq u hu
    rw [mul_assoc]
    exact hp _ (hq u hu)
  zero_mem' := by intro x hx; rw [zero_mul]; exact W.zero_mem
  one_mem' := by intro x hx; rwa [one_mul]
  algebraMap_mem' := by
    intro c u hu
    rw [← Algebra.smul_def]
    exact W.smul_mem c hu

variable {M : T → I → Mat K} {x : T → A → K}

/-- It is enough to check multiplication on elementary tensors. -/
theorem multiplier_of_table (f : T → K)
    (h : ∀ a, (fun t => f t * table (M t) (x t) a) ∈ entries F M x) :
    f ∈ multipliers (entries F M x) := by
  intro u hu
  unfold entries at hu
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨a,rfl⟩ := hv
    exact h a
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add v w _ _ hv hw => rw [mul_add]; exact Submodule.add_mem _ hv hw
  | smul r v _ hv => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hv

/-- A rule in a single marked factor acts on the full tensor. -/
theorem compact_multiplier (i : I) (f : Mat K → K)
    (h : ∀ u : T → K, Complete (entries F M x) (fun t => M t i) u →
      Complete (entries F M x) (fun t => M t i) (fun t => f (M t i) * u t)) :
    (fun t => f (M t i)) ∈ multipliers (entries F M x) := by
  classical
  refine multiplier_of_table _ fun a => ?_
  have hz := (h _ (complete_rest M x a i)).extract (a.1 i)
  convert hz using 1
  funext t
  rw [table_split _ _ _ i, mul_left_comm]

/-- Multiplying by any affine variable adds a single exponent. -/
theorem affine_multiplier (M : T → I → Mat K) (x : T → A → K) (j : A) :
    (fun t => x t j) ∈ multipliers (entries F M x) := by
  classical
  refine multiplier_of_table _ fun a => ?_
  let b : Mark I A := (a.1, fun l => a.2 l + if j = l then 1 else 0)
  convert in_entries (F := F) M x b using 1
  funext t
  have he : (∏ l, x t l ^ (if j = l then 1 else 0 : ℕ)) = x t j := by
    rw [prod_eq_single j]
    · simp
    · intro l _ h
      simp [Ne.symm h]
    · simp
  simp only [table, b, pow_add, prod_mul_distrib, he]
  ring

/-- The three free entries of a compact matrix preserve the test span. -/
theorem compact_three [CharZero F] (M : T → I → Mat K) (x : T → A → K)
    (i : I) (δ : F) (hd : ∀ t, det (M t i) = algebraMap F K δ) :
    (fun t => (M t i).1.1) ∈ multipliers (entries F M x) ∧
    (fun t => (M t i).2.1) ∈ multipliers (entries F M x) ∧
    (fun t => (M t i).1.2) ∈ multipliers (entries F M x) :=
  ⟨compact_multiplier i (fun m => m.1.1) (fun _ h => h.upper_left δ hd),
    compact_multiplier i (fun m => m.2.1) (fun _ h => h.upper_right δ hd),
    compact_multiplier i (fun m => m.1.2) (fun _ h => h.lower_left δ hd)⟩

end OddZeta.V3.Period

#lint+ docBlameThm
