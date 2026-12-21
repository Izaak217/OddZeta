module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveBand
public import OddZeta.V3.LerchOrdinaryLocal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The precise finite witness extracted from any interior rank failure · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {I V P : Type} [Fintype I] [AddCommGroup V] [Module ℂ V]
  {J : Finset Index} {D : Places V P} {q : Nat.Primes} {e k : ℕ}

/-- A putative failure after projection to its nonzero coefficients.
The denominator and conductor data are taken from that very support. -/
structure Failure (J : Finset Index) (v : ℂ → V) where
  /-- The remaining indices. -/
  I : Type
  /-- The index set is finite. -/
  [finite : Fintype I]
  /-- The prime selected by rotation. -/
  q : Nat.Primes
  /-- Exact period of twice the shift. -/
  e : ℕ
  /-- Positive period. -/
  [epos : NeZero e]
  /-- Least common conductor. -/
  M : ℕ
  /-- Full circle size. -/
  Q : ℕ
  /-- Positive full circle size. -/
  [qpos : NeZero Q]
  /-- The remaining terms. -/
  x : I → Index
  /-- Their coefficients. -/
  c : I → ℂ
  /-- Exact arithmetic constraints on the support. -/
  B : Band J q e M Q x c
  /-- The relation expressed using individual complementary classes. -/
  relation : (∑ b, B.w b • B.point v b) = 0

attribute [instance] Failure.finite Failure.epos Failure.qpos

/-- Any failure within one eigenspace produces a relation with a genuinely
nonconstant conductor. The case of conductor one alone is excluded using the
ordinary two-coset calculation. -/
theorem failure_of_fiber (H : Ordinary.Archimedean D) (x : I → Index)
    (hx : Function.Injective x) (hJ : ∀ i, x i ∈ J)
    (hn : ∀ i, ¬(x i).Endpoint) (hp : ∀ i, (x i).prime = q)
    (hk : ∀ i, (x i).k = k) (he : ∀ i, (x i).period = e)
    (u : I) (hs : ∀ i, (x i).frequency = (x u).frequency)
    (hf : ¬LinearIndependent ℂ (fun i => (x i).baseClass D.v)) :
    Nonempty (Failure J D.v) := by
  rw [Fintype.linearIndependent_iff] at hf
  push Not at hf
  obtain ⟨c, hc, i, hi⟩ := hf
  have he' : 1 < e := by
    rw [← he u]
    exact lt_of_le_of_ne (x u).period_pos (Ne.symm (mt (x u).period_one.mp (hn u)))
  have : NeZero e := ⟨by omega⟩
  have hl (j) : (x j).level = 2 * e := congrArg (2 * ·) (he j)
  let S := {j // c j ≠ 0}
  let z : S → Index := fun j => x j.val
  let d : S → ℂ := fun j => c j.val
  have hd : (∑ j, d j • (z j).baseClass D.v) = 0 := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun j => c j ≠ 0)] at hc
    have hz : (∑ j : {j // ¬c j ≠ 0}, c j.val • (x j.val).baseClass D.v) = 0 :=
      sum_eq_zero fun j _ => by rw [not_not.mp j.property, zero_smul]
    rw [hz, add_zero] at hc
    exact hc

  have hx' : Function.Injective z := hx.comp Subtype.val_injective
  have hs' (j l : S) : (z j).frequency = (z l).frequency :=
    (hs j.val).trans (hs l.val).symm
  obtain ⟨v, hv⟩ : ∃ v : S, (z v).f ≠ 1 := by
    by_contra! h
    let a : S := ⟨i, hi⟩
    have hh := Ordinary.fiber H z hx' h (fun j => hp j.val) (fun j => hk j.val)
      (fun j => hl j.val) rfl a (fun j => hs' j a)
    exact hi (Fintype.linearIndependent_iff.mp hh d hd a)
  let M := univ.lcm (fun j => (z j).f)
  have hM : NeZero M := ⟨lcm_ne_zero_iff.mpr fun j _ => NeZero.ne (z j).f⟩
  let B : Band J q e M (2 * e * M) z d := {
    period := he', full := rfl, u := v, nonordinary := hv, distinct := hx',
    source := fun j => hJ j.val, prime := fun j => hp j.val,
    weight := fun j => (hk j.val).trans (hk v.val).symm,
    level := fun j => hl j.val, frequency := fun j => hs' j v,
    active := fun j => j.property, least := rfl }
  exact ⟨{
    I := S, q := q, e := e, M := M, Q := 2 * e * M,
    x := z, c := d, B := B, relation := B.relation D.v hd}⟩

/-- Rotation projection excludes all interior dependence as soon as the
explicit finite failure data are impossible. -/
theorem local_of_no_failure (H : Ordinary.Archimedean D) (T : Rotation.Action J D)
    (hnf : IsEmpty (Failure J D.v)) : Rotation.Local J D := by
  intro A _ x hx hJ hn k hk q hp e he
  have ht (i) : T.T q ((x i).baseClass D.v) =
      (x i).frequency • (x i).baseClass D.v := by
    rw [T.class_eigen q (x i) (hJ i) (hn i), Rotation.eigen, ite_eq_left (hp i)]
  rw [Fintype.linearIndependent_iff]
  intro c h i
  apply Rotation.coefficient (fun j => (x j).baseClass D.v) (T.T q)
    (fun j => (x j).frequency) ht c (by rw [h, map_zero]) i ((x i).frequency_ne (hn i))
  by_contra hf
  obtain ⟨R⟩ := failure_of_fiber H
    (fun j : {j // (x j).frequency = (x i).frequency} => x j.val)
    (hx.comp Subtype.val_injective) (fun j => hJ j.val) (fun j => hn j.val)
    (fun j => hp j.val) (fun j => hk j.val) (fun j => he j.val) ⟨i, rfl⟩
    (fun j => j.property) hf
  exact hnf.false R


end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
