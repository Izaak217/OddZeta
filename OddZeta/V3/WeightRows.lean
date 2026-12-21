module

import Batteries.Tactic.Lint
public import OddZeta.TateActions
import Mathlib.Tactic.Ring

/-! # Pushouts and repeated weights · v3.0.0

Test every nonzero pushout of one weight. This requires no simultaneous rank
hypothesis and no nonsplitting hypothesis on any finite-index subgroup.
-/

@[expose] public section

namespace OddZeta.V3

variable {ι G K : Type} [Fintype ι] [Group G] [Field K]

/-- Indices of the same weight, including the specified index. -/
abbrev Fiber (T : Triangular ι G K) (i : ι) := {j // T.w j = T.w i}

/-- Upper entry in the extension pushed out by the indicated covector. -/
def push (T : Triangular ι G K) (i : ι) (c : Fiber T i → K) (g : G) : K :=
  ∑ j, c j * T.b g j.val

/-- The scalar pushed-out row is again a cocycle, with the same weight. -/
theorem push_mul (T : Triangular ι G K) (i : ι) (c : Fiber T i → K) (g h : G) :
    push T i c (g * h) = push T i c h + push T i c g * T.t h ^ T.w i := by
  unfold push
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [T.comp, j.property, mul_add, mul_assoc]

/-- No nonzero pushout in this weight admits an equivariant retraction. -/
def NoSplit (T : Triangular ι G K) (i : ι) : Prop :=
  ∀ c : Fiber T i → K, c ≠ 0 → ¬ ∃ u : K,
    ∀ g, push T i c g + u * T.t g ^ T.w i = u

/-- A commutator in the Tate kernel detects each nonzero covector. -/
theorem kernel_witness (T : Triangular ι G K) (i : ι) (hi : NoSplit T i)
    (a : G) (ha : T.t a ^ T.w i ≠ 1) (c : Fiber T i → K) (hc : c ≠ 0) :
    ∃ g : G, T.t g = 1 ∧ push T i c g ≠ 0 := by
  obtain ⟨b, hb⟩ := nonzero_translation (push T i c) (fun g => T.t g ^ T.w i)
    (hi c hc) a ha
  have eq : T.t (b * a) = T.t (a * b) := by rw [map_mul, map_mul, mul_comm]
  obtain ⟨h, hd⟩ := T.divide_eq eq
  refine ⟨_, h, ?_⟩
  have he : push T i c ((b * a)⁻¹ * (a * b)) =
      push T i c (a * b) - push T i c (b * a) := by
    unfold push
    simp only [hd, mul_sub, Finset.sum_sub_distrib]
  rw [he, push_mul, push_mul]
  convert hb using 1
  ring

/-- Nonsplitting in a whole grade implies full span on that grade. -/
theorem kernel_span (T : Triangular ι G K) (i : ι) (hi : NoSplit T i)
    (a : G) (ha : T.t a ^ T.w i ≠ 1) :
    Submodule.span K (Set.range fun g : {g // T.t g = 1} =>
      fun j : Fiber T i => T.b g.val j.val) = ⊤ := by
  let v : Fiber T i → {g // T.t g = 1} → K := fun j g => T.b g.val j.val
  change Submodule.span K (Set.range (flip v)) = ⊤
  rw [span_flip_eq_top_iff_linearIndependent, Fintype.linearIndependent_iff]
  intro c hc
  by_cases hz : c = 0
  · exact fun j => congrFun hz j
  obtain ⟨g, hg, hn⟩ := kernel_witness T i hi a ha c hz
  have e := congrFun hc ⟨g, hg⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v] at e
  exact (hn e).elim

omit [Fintype ι] in
/-- Witnesses on a single fibre lift into the simultaneous translation span. -/
theorem lift_fiber (T : Triangular ι G K) (i : ι) (x : Fiber T i → K)
    (hx : x ∈ Submodule.span K (Set.range fun g : {g // T.t g = 1} =>
      fun j : Fiber T i => T.b g.val j.val)) :
    ∃ v ∈ T.trans ⊤, ∀ j : Fiber T i, v j.val = x j := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨g, rfl⟩ := hy
    exact ⟨T.b g.val, Submodule.subset_span ⟨g.val, Subgroup.mem_top _, g.property, rfl⟩, fun _ => rfl⟩
  | zero => exact ⟨0, (T.trans ⊤).zero_mem, fun _ => rfl⟩
  | add _ _ _ _ hu hv =>
    obtain ⟨u, hu, eu⟩ := hu
    obtain ⟨v, hv, ev⟩ := hv
    exact ⟨_, (T.trans ⊤).add_mem hu hv, fun j => by simp only [Pi.add_apply, eu, ev]⟩
  | smul a _ _ hu =>
    obtain ⟨u, hu, eu⟩ := hu
    exact ⟨_, (T.trans ⊤).smul_mem a hu, fun j => by simp only [Pi.smul_apply, eu]⟩

/-- Reduction to the simultaneous repeated-weight interpolation of the v2 proof. -/
theorem blocks (T : Triangular ι G K) (pos : ∀ i, 0 < T.w i)
    (inf : ∃ a, Function.Injective (fun n : ℕ => T.t a ^ n))
    (ns : ∀ i, NoSplit T i) : T.Blocks := by
  refine ⟨inf, ?_⟩
  obtain ⟨a, ha⟩ := inf
  intro i x
  have hn : T.t a ^ T.w i ≠ 1 := by
    simpa only [pow_zero] using ha.ne (pos i).ne'
  obtain ⟨v, hv, he⟩ := lift_fiber T i (fun j => x j.val)
    (by rw [kernel_span T i (ns i) a hn]; exact Submodule.mem_top)
  exact ⟨v, hv, fun j hj => he ⟨j, hj⟩⟩

/-- One numerical test for all weights and all multiplicities.
The geometric rows and fixed-line theorem are explicit external inputs. -/
theorem independent [CharZero K] (T : Triangular ι G K) (pos : ∀ i, 0 < T.w i)
    (inf : ∃ a, Function.Injective (fun n : ℕ => T.t a ^ n))
    (ns : ∀ i, NoSplit T i) (R : RowTheory G K) (test : R.FixedLine)
    (z : Option ι → ℂ)
    (base : ∀ i, R.presented Bool (fun g => pairRow (T.point g 0 i)) (pairRow (z i))) :
    AlgebraicIndependent AlgNumbers z :=
  T.independent_blocks (blocks T pos inf ns) R test z base

end OddZeta.V3

#lint+ docBlameThm
