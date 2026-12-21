module

import Batteries.Tactic.Lint
public import OddZeta.BettiRows
import Mathlib.Tactic.Ring

/-! # A reduced row on a filtered quotient · v3.0.0

The numerical input is the same fixed-line test as in v2. On a quotient by
the largest motivic subobject killed by a row, the new issue is density on
the quotient. Here the comparison of Tate eigenvectors with the span of
rational lifts is explicit. Neither density nor numerical independence is
assumed. Index types can include several entries in every grade.
-/

@[expose] public section

namespace OddZeta.V3

open Finset

variable {G K ι : Type} [Group G] [Field K]

/-- A filtered action on columns, with scalar action on each graded piece. -/
structure FilteredAction (ι G K : Type) [Group G] [Field K] where
  /-- Upper bound for the weights. -/
  height : ℕ
  /-- Weight of each basis vector. -/
  w : ι → ℕ
  /-- The displayed bound applies to the whole quotient. -/
  bound : ∀ i, w i ≤ height
  /-- Tate parameter. -/
  t : G →* K
  /-- Action on columns. -/
  act : G →* Module.End K (ι → K)
  /-- On columns supported in weights at most m, the difference from the
  m-th character is supported in weights strictly below m. -/
  graded : ∀ (m : ℕ) (x : ι → K), (∀ i, m < w i → x i = 0) →
    ∀ (g : G) (i : ι), m ≤ w i → act g x i = t g ^ m * x i

namespace FilteredAction

variable (A : FilteredAction ι G K) (e : (ι → K) →ₗ[K] K)

/-- The annihilator of the translates over a subgroup. -/
def invisible (H : Subgroup G) (x : ι → K) : Prop :=
  ∀ g ∈ H, e (A.act g x) = 0

/-- A Tate eigenvector relative to a subgroup. -/
def eigen (H : Subgroup G) (m : ℕ) (x : ι → K) : Prop :=
  ∀ g ∈ H, A.act g x = (A.t g ^ m) • x

/-- The annihilator is stable, including under subtraction of scalar multiples. -/
theorem lower_invisible (H : Subgroup G) (x : ι → K) (hx : A.invisible e H x)
    (g : G) (hg : g ∈ H) (b : K) :
    A.invisible e H (A.act g x - b • x) := by
  intro h hh
  have hp : e (A.act h (A.act g x)) = 0 := by
    simpa only [map_mul, mul_apply_eq_comp] using hx (h * g) (H.mul_mem hh hg)
  rw [map_sub, map_smul, map_sub, map_smul, hp, hx h hh, smul_zero, sub_zero]

/-- The first nonzero filtration step of an invisible space contains a Tate line. -/
theorem invisible_eigen (H : Subgroup G) (x : ι → K)
    (hx : A.invisible e H x) (hn : x ≠ 0) :
    ∃ m ≤ A.height, ∃ y : ι → K, y ≠ 0 ∧ e y = 0 ∧ A.eigen H m y := by
  classical
  let P : ℕ → Prop := fun m => ∃ y : ι → K,
    A.invisible e H y ∧ y ≠ 0 ∧ ∀ i, m < A.w i → y i = 0
  have hex : ∃ m, P m :=
    ⟨A.height, x, hx, hn, fun i hi => ((A.bound i).not_gt hi).elim⟩
  let r := Nat.find hex
  have hr : r ≤ A.height :=
    Nat.find_min' hex ⟨x, hx, hn, fun i hi => ((A.bound i).not_gt hi).elim⟩
  obtain ⟨y, hy, hy0, hs⟩ := Nat.find_spec hex
  refine ⟨r, hr, y, hy0, ?_, ?_⟩
  · simpa only [map_one, one_apply_eq_self] using hy 1 H.one_mem
  intro g hg
  let z := A.act g y - A.t g ^ r • y
  have hz : ∀ i, r ≤ A.w i → z i = 0 := by
    intro i hi
    simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      A.graded r y hs g i hi, sub_self]
  apply sub_eq_zero.mp
  change z = 0
  by_cases h : r = 0
  · exact funext fun i => hz i (h ▸ Nat.zero_le _)
  by_contra hne
  have hlt : r - 1 < r := Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos
  exact Nat.find_min hex hlt ⟨z, A.lower_invisible e H y hy g hg _, hne,
    fun i hi => hz i (by omega)⟩

/-- Comparison at a grade only concerns the Hom space from a Tate line.
The rational lifts are described as a set. Rational evaluation and the
two-vector implication are the exact pieces of rationality and maximality
used by the argument. -/
structure TateComparison (H : Subgroup G) (m : ℕ) where
  /-- Images of rational Tate maps. -/
  lifts : Set (ι → K)
  /-- Rational linear combinations of lifts can be evaluated in the quotient. -/
  closed : ∀ u ∈ lifts, ∀ v ∈ lifts, e u • v - e v • u ∈ lifts
  /-- A rational Tate line killed by the row has been divided out. -/
  detects : ∀ v ∈ lifts, e v = 0 → v = 0
  /-- Comparison of arithmetic and rational Tate maps on this subgroup. -/
  compare : ∀ v, A.eigen H m v → v ∈ Submodule.span K lifts

/-- A nonzero rational lift gives the formula on its entire scalar span. -/
theorem TateComparison.formula {H : Subgroup G} {m : ℕ}
    (C : A.TateComparison e H m) (u : ι → K) (hu : u ∈ C.lifts)
    (v : ι → K) (hv : v ∈ Submodule.span K C.lifts) :
    e u • v = e v • u := by
  induction hv using Submodule.span_induction with
  | mem y hy =>
    apply sub_eq_zero.mp
    apply C.detects _ (C.closed u hu y hy)
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
  | zero => rw [map_zero, zero_smul, smul_zero]
  | add _ _ _ _ hx hy => rw [map_add, smul_add, add_smul, hx, hy]
  | smul a _ _ hx => rw [map_smul, smul_comm (e u) a, hx, smul_assoc]

/-- Rational detection persists over the arithmetic field. -/
theorem TateComparison.injective {H : Subgroup G} {m : ℕ}
    (C : A.TateComparison e H m) (v : ι → K) (hv : A.eigen H m v) (hz : e v = 0) :
    v = 0 := by
  have hs := C.compare v hv
  by_cases hex : ∃ u ∈ C.lifts, e u ≠ 0
  · obtain ⟨u, hu, hne⟩ := hex
    have h := TateComparison.formula A e C u hu v hs
    rw [hz, zero_smul] at h
    exact (smul_eq_zero.mp h).resolve_left hne
  push Not at hex
  have hbot : Submodule.span K C.lifts ≤ ⊥ :=
    Submodule.span_le.mpr fun u hu => (C.detects u hu (hex u hu) ▸ (⊥ : Submodule K (ι → K)).zero_mem)
  simpa only [Submodule.mem_bot] using hbot hs

/-- Full row span on the quotient from the graded hypotheses. -/
theorem span [Fintype ι] (H : Subgroup G)
    (cmp : ∀ m, m ≤ A.height → A.TateComparison e H m)
    (u : G → ι → K) (hu : ∀ x : ι → K, ∀ g, ∑ i, x i * u g i = e (A.act g x)) :
    Submodule.span K (Set.range fun g : H => u g.val) = ⊤ := by
  let f : ι → H → K := fun i g => u g.val i
  change Submodule.span K (Set.range (flip f)) = ⊤
  rw [span_flip_eq_top_iff_linearIndependent, Fintype.linearIndependent_iff]
  intro x hx
  have hv : A.invisible e H x := by
    intro g hg
    rw [← hu]
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, f, Pi.zero_apply] using
      congrFun hx ⟨g, hg⟩
  by_cases hn : x = 0
  · exact fun i => congrFun hn i
  obtain ⟨m, hm, y, hne, hz, he⟩ := A.invisible_eigen e H x hv hn
  exact (hne (TateComparison.injective A e (cmp m hm) y he hz)).elim

end FilteredAction

end OddZeta.V3

#lint+ docBlameThm
