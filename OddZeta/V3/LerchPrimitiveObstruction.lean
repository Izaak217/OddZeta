module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveCandidates
public import OddZeta.V3.LerchPrimitiveSplitList
public import OddZeta.V3.LerchPrimitiveSharp
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # All interior rank failures lie in the short arithmetic table · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {V P : Type} [AddCommGroup V] [Module ℂ V] {J : Finset Index}
  {D : Places V P} {m : ℕ} {v : ℂ → V}

/-- Local arithmetic data for each nonconstant primitive conductor in the
input list. No relation or rank test occurs in the data. For a split orbit,
the factor may depend on the sign of the chosen label. -/
def Supply (J : Finset Index) (v : ℂ → V) : Prop :=
  ∀ i ∈ J, ¬i.Endpoint → 3 ≤ i.f →
    ∀ (Q : ℕ) [NeZero Q], ∀ b : ZMod Q, labelOrder (2 * i.period) b = i.f →
      ∃ n, Divisor i.prime i.f n ∧ (FullFactor i.prime i.f n ∨ SplitFactor i.prime i.f n) ∧
        ∀ ℓ ∈ n.primeFactors, Available v i.prime i.period i.f ℓ b

namespace Failure

variable (R : Failure J v)

/-- The maximal order set used in the real-prime short table. -/
def S : Finset ℕ := maxOrders (2 * R.e) R.B.w

/-- The undoubled lcm of the maxima recovers the chosen conductor level. -/
theorem lcm : R.S.lcm id = R.M := (maxOrders_lcm _ _).trans R.B.minimal

/-- The set of maximal orders cannot be empty. -/
theorem nonempty : R.S.Nonempty := maxOrders_nonempty _ R.B.nonzero

/-- No nontrivial maximal conductor is 2 mod 4. -/
theorem allowed (h : m ∈ R.S) : Odd m ∨ 4 ∣ m :=
  admissible (2 * R.e) R.x R.c (mem_filter.mp h).1

/-- Every maximal order is at least three. The conductor-one case was
removed before constructing the failure. -/
theorem lower (h : m ∈ R.S) : 3 ≤ m := by
  have ht := mem_filter.mp h
  have hp := order_pos ht.1
  have hn : m ≠ 1 := by
    intro he
    exact R.B.nonordinary ((ht.2 _ R.B.nontrivial (he.symm ▸ one_dvd _)).trans he)
  rcases R.allowed h with ⟨b, hb⟩ | ⟨b, hb⟩ <;> omega

/-- Every maximal conductor appears in the input at this period and prime. -/
theorem original (h : m ∈ R.S) : ∃ i ∈ J, ¬i.Endpoint ∧ i.period = R.e ∧
    i.prime = R.q ∧ i.f = m := by
  have hm : m ∈ orders (2 * R.e) R.B.w := (mem_filter.mp h).1
  rw [R.B.orders_eq] at hm
  obtain ⟨i, _, hi⟩ := mem_image.mp hm
  have he : (R.x i).period = R.e :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (R.B.level i)
  exact ⟨R.x i, R.B.source i, fun h' => R.B.period.ne (by
    rw [← he, (R.x i).period_one.mpr h']), he, R.B.prime i, hi⟩

/-- A surviving maximal order contributes one primitive factor with
the full exponent at every prime in its factorization. -/
theorem factor (A : Supply J v) (h : m ∈ R.S) :
    ∃ n, Divisor R.q m n ∧ (FullFactor R.q m n ∨ SplitFactor R.q m n) ∧ n ∣ R.e := by
  obtain ⟨i, hi, hn, he, hp, hf⟩ := R.original h
  obtain ⟨b, hb, ho⟩ := (maximal_label h).1
  have ht := A i hi hn (hf.symm ▸ R.lower h) R.Q b
  rw [he, hp, hf] at ht
  obtain ⟨n, hd, hF, hl⟩ := ht ho
  exact ⟨n, hd, hF, R.divides h b hb ho hd hl⟩

end Failure

/-- The sharp logarithmic upper bound and the local primitive factors
supply all numerical inputs to the short-table theorem. -/
theorem Failure.candidates (R : Failure J D.v) (H : Ordinary.Archimedean D)
    (A : Supply J D.v) : ∃ n, Candidates R.q.val R.e R.S n := by
  choose! n hn hF hd using fun m h => R.factor A (m := m) h
  have hm (m) (h : m ∈ R.S) := lt_of_lt_of_le (by decide : 0 < 3) (R.lower h)
  have hl (m) (h : m ∈ R.S) := (hn m h).large (hm m h)
  have hp := NeZero.pos R.e
  have hprod := divisor_product hp hn hd
  have hc : Cutoff R.q.val (R.S.lcm id) R.e := by rw [R.lcm]; exact R.sharp H
  have hpos : 0 < R.S.lcm id := Nat.pos_of_ne_zero
    (lcm_ne_zero_iff.mpr fun m h => (hm m h).ne')
  have hs := short_all hpos hp hc hprod
  refine ⟨n, hp, R.nonempty, fun _ => R.lower, ?_, hl, hprod, hc, ?_⟩
  · exact fun _ ha _ hb => (mem_filter.mp ha).2 _ (mem_filter.mp hb).1
  · intro m h
    have hu := short_subset hm (fun m h => (hl m h).le)
      (show ({m} : Finset ℕ) ⊆ R.S from singleton_subset_iff.mpr h) hs
    rw [lcm_singleton, id_eq, show normalize m = m by simp, prod_singleton] at hu
    apply amount_eq
    exact (hF m h).imp (fun hf => full_list (R.lower h) (R.allowed h) (hn m h) hf hu)
      (fun hf => split_list (R.lower h) (hn m h) hf hu)

/-- Every putative interior dependence has one of the explicit residual
prime, conductor and period triples. -/
theorem Failure.residual (R : Failure J D.v) (H : Ordinary.Archimedean D)
    (A : Supply J D.v) : Residual R.q.val R.M R.e := by
  obtain ⟨n, hn⟩ := R.candidates H A
  rw [← R.lcm]
  exact hn.residual

/-- A finite family avoiding the residual periods at each selected prime. -/
def Avoids (J : Finset Index) : Prop :=
  ∀ i ∈ J, ¬i.Endpoint → ∀ M, ¬Residual i.p M i.period

/-- Outside the short periods the local rank follows entirely from the
rotation and logarithm actions, primitive places and arithmetic norm bounds. -/
theorem local_away (H : Ordinary.Archimedean D) (T : Rotation.Action J D)
    (A : Supply J D.v) (h : Avoids J) : Rotation.Local J D := by
  apply local_of_no_failure H T
  constructor
  intro R
  obtain ⟨m, hm⟩ := R.nonempty
  obtain ⟨i, hi, hn, he, hp, _⟩ := R.original hm
  have hp' : i.p = R.q.val := congrArg Subtype.val hp
  exact h i hi hn R.M (by rw [hp', he]; exact R.residual H A)


end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
