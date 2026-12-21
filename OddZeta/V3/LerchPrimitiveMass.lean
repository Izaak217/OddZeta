module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveSigns
public import OddZeta.V3.LerchPrimitivePlace
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Primitive divisor tests and the product obstruction for real primes · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {V : Type} [AddCommGroup V] [Module ℂ V] {J : Finset Index}
  {q : Nat.Primes} {e m ℓ n Q : ℕ} [NeZero Q] {v : ℂ → V}

/-- Primitive rational factors of a real prime at the specified order.
This also allows a factor from a single sign orbit in a split case. -/
structure Divisor (q : Nat.Primes) (m n : ℕ) : Prop where
  /-- A nonempty primitive factor. -/
  nontrivial : 1 < n
  /-- The factor is taken before deleting any power of the period. -/
  divides : n ∣ q.val ^ m - 1
  /-- All its primes see the exact order. -/
  order : ∀ ℓ ∈ n.primeFactors, orderOf (q.val : ZMod ℓ) = m

/-- A primitive divisor automatically exceeds the order. -/
theorem Divisor.large (H : Divisor q m n) (hm : 0 < m) : m < n := by
  obtain ⟨ℓ, hp, hd⟩ := Nat.exists_prime_and_dvd H.nontrivial.ne'
  have hn := lt_trans zero_lt_one H.nontrivial
  have ho := H.order ℓ (Nat.mem_primeFactors.mpr ⟨hp, hd, hn.ne'⟩)
  have : Fact ℓ.Prime := ⟨hp⟩
  have hq : (q.val : ZMod ℓ) ≠ 0 := by
    intro hz
    have hpow : (q.val : ZMod ℓ) ^ m = 1 := by rw [← ho, pow_orderOf_eq_one]
    rw [hz, zero_pow hm.ne'] at hpow
    exact zero_ne_one hpow
  have h := ZMod.orderOf_dvd_card_sub_one hq
  rw [ho] at h
  have h₁ := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) h
  have h₂ := Nat.le_of_dvd hn hd
  omega

/-- Different phase orders have disjoint rational prime supports.
Consequently the separate local divisibilities multiply. -/
theorem divisor_product {S : Finset ℕ} {n : ℕ → ℕ} (he : 0 < e)
    (hd : ∀ m ∈ S, Divisor q m (n m)) (hle : ∀ m ∈ S, n m ∣ e) :
    (∏ m ∈ S, n m) ∣ e := by
  have hn (m) (hm : m ∈ S) := (lt_trans zero_lt_one (hd m hm).nontrivial).ne'
  apply (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hn) he.ne').mp
  intro ℓ
  rw [Nat.factorization_prod hn, Finsupp.finsetSum_apply]
  let a := orderOf (q.val : ZMod ℓ)
  have hz (m) (hm : m ∈ S) (h : m ≠ a) : (n m).factorization ℓ = 0 := by
    by_contra hne
    have hmem : ℓ ∈ (n m).primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      exact hne
    exact h ((hd m hm).order ℓ hmem).symm
  by_cases ha : a ∈ S
  · rw [sum_eq_single_of_mem a ha hz]
    exact (Nat.factorization_le_iff_dvd (hn a ha) he.ne').mpr (hle a ha) ℓ
  · rw [sum_eq_zero (fun m hm => hz m hm (fun h => ha (h ▸ hm)))]
    exact Nat.zero_le _

/-- Local input for one active sign. In the split dyadic case one
may instead supply two distinct signs over the related phases. -/
def Available (v : ℂ → V) (q : Nat.Primes) (e m ℓ : ℕ) (b : ZMod Q) : Prop :=
  AtSign v q e m ℓ b ∨ ∃ a d : ZMod Q, label e a ≠ label e d ∧
    Related (label (2 * e) b) (label (2 * e) a) ∧
    Related (label (2 * e) b) (label (2 * e) d) ∧
    AtSign v q e m ℓ a ∧ AtSign v q e m ℓ d

namespace Failure

variable (R : Failure J v)

/-- At a maximal conductor every tested local exponent is at most
the corresponding exponent of the period. -/
theorem exponent (hm : m ∈ maxOrders (2 * R.e) R.B.w)
    (b : ZMod R.Q) (hw : R.B.w b ≠ 0) (ho : labelOrder (2 * R.e) b = m)
    (h : Available v R.q R.e m ℓ b) :
    (R.q.val ^ m - 1).factorization ℓ ≤ R.e.factorization ℓ := by
  obtain ⟨χ, hi, hc⟩ := R.B.eigen
  apply local_exponent R.B.full' χ hi R.B.w hc (R.B.point v) ⊥ (show _ = 0 from R.relation)
  rcases h with h | ⟨a, d, hn, ha, hd, hua, hud⟩
  · exact sign_test R.B.full' v R.q R.B.w hm b hw ho h
  · rcases R.B.surviving b a d hw ha hd hn with ha' | hd'
    · exact sign_test R.B.full' v R.q R.B.w hm a ha' (ha.1.trans ho) hua
    · exact sign_test R.B.full' v R.q R.B.w hm d hd' (hd.1.trans ho) hud

/-- The full chosen primitive divisor divides the rotation period. -/
theorem divides (hm : m ∈ maxOrders (2 * R.e) R.B.w)
    (b : ZMod R.Q) (hw : R.B.w b ≠ 0) (ho : labelOrder (2 * R.e) b = m)
    (hn : Divisor R.q m n) (h : ∀ ℓ ∈ n.primeFactors, Available v R.q R.e m ℓ b) : n ∣ R.e := by
  have hn' := (lt_trans zero_lt_one hn.nontrivial).ne'
  have hm' := order_pos (mem_filter.mp hm).1
  have hp := Nat.sub_pos_of_lt (one_lt_pow₀ R.q.property.one_lt hm'.ne')
  apply (Nat.factorization_le_iff_dvd hn' (NeZero.ne R.e)).mp
  intro ℓ
  by_cases hℓ : ℓ ∈ n.primeFactors
  · exact ((Nat.factorization_le_iff_dvd hn' hp.ne').mpr hn.divides ℓ).trans
      (R.exponent hm b hw ho (h ℓ hℓ))
  · rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hℓ
    rw [hℓ]
    exact Nat.zero_le _

end Failure


end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
