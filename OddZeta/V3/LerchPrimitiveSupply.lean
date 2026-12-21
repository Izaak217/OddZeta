module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveDyadic
public import OddZeta.V3.LerchPrimitiveObstruction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Constructing all primitive factors and all the required places · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


open Ordinary
variable {V : Type} [AddCommGroup V] [Module ℂ V] {v : ℂ → V}
    {q : Nat.Primes} {ℓ m e Q : ℕ} [NeZero e] [NeZero Q] {b : ZMod Q}

/-- Under the independent quadratic sign action each place of the full
factor can be moved to the specified lift. -/
theorem odd_available (F : FiniteReadings v) (hm : Odd m) (hc : Changes q.val m)
    (A : Adic ℓ) (hq : ¬ℓ ∣ q.val) (hℓ : ¬ℓ ∣ 2 * m) (hd : ℓ ∣ cyclo q m)
    (ho : labelOrder (2 * e) b = m) : Available v q e m ℓ b := by
  let : NeZero m := ⟨hm.pos.ne'⟩
  apply Or.inl
  apply at_sign F hq hℓ
  rcases full_meets A hq (squareBase_sq q e) (primitive_lift ho) hd with h|h
  · exact h
  obtain ⟨σ,hσ,hs⟩ := hc
  apply Meets.conjugate (σ := σ)
  rw [map_div₀,hσ.half hm (primitive_lift ho).pow_eq_one,
    hs _ (squareBase_sq q e),div_neg]
  exact h

/-- The integer assigned to the selected sign is stripped only by the
conductor gcd, and every remaining prime sees that very sign. -/
theorem split_available (F : FiniteReadings v) (hm : 3 ≤ m) (hu : Odd m)
    (hc : ¬Changes q.val m) (ho : labelOrder (2 * e) b = m) :
    ∃ n, Divisor q m n ∧ SplitFactor q m n ∧ ∀ ℓ ∈ n.primeFactors, Available v q e m ℓ b := by
  let : NeZero m := ⟨hu.pos.ne'⟩
  obtain ⟨hd,hp⟩ := (changes_or_split q hu).resolve_left hc
  obtain ⟨f,H⟩ := exists_signed hu hc (squareBase_sq q e) (primitive_lift ho)
  obtain ⟨a,c,ha,hc',ht⟩ := H.integers hm
  have hb := H.opposite.norm_integer hc'
  have hn := split_divisor hm hu hd hp ht hb
  refine ⟨_,hn,split_factor hu hd hp ht hb,fun ℓ hℓ ↦ ?_⟩
  obtain ⟨hq,hℓ',⟨A⟩⟩ := hn.place hm hℓ
  have hne : a.natAbs ≠ 0 :=
    left_ne_zero_of_mul (ht.trans_ne (cyclo_pos q m).ne')
  have hv := (Nat.dvd_of_mem_primeFactors hℓ).trans (strip_dvd m a.natAbs)
  exact Or.inl (at_sign F hq hℓ' (H.meets A hq ha hne hv))

/-- Uniform primitive place selection over every admissible conductor,
with no restrictions on the choice of a phase representing its order. -/
theorem factor_places (F : FiniteReadings v) (q : Nat.Primes) (hm : 3 ≤ m) (ha : Odd m ∨ 4 ∣ m)
    (ho : labelOrder (2 * e) b = m) :
    ∃ n, Divisor q m n ∧ (FullFactor q m n ∨ SplitFactor q m n) ∧
      ∀ ℓ ∈ n.primeFactors, Available v q e m ℓ b := by
  have hp : 0 < m := by omega
  by_cases hc : Odd m ∧ ¬Changes q.val m
  · obtain ⟨n,h₁,h₂,h₃⟩ := split_available F hm hc.1 hc.2 ho
    exact ⟨n,h₁,Or.inr h₂,h₃⟩
  have hn := full_divisor q hm ha
  refine ⟨_,hn,Or.inl (full_factor q hp),fun ℓ hℓ ↦ ?_⟩
  obtain ⟨hq,hℓ',⟨A⟩⟩ := hn.place hm hℓ
  have hd := (Nat.dvd_of_mem_primeFactors hℓ).trans (strip_dvd m (cyclo q m))
  rcases ha with hu|hu
  · exact odd_available F hu (by_contra fun h ↦ hc ⟨hu,h⟩) A hq hℓ' hd ho
  · exact even_available F hp hu A hq hℓ' hd ho

/-- The primitive place supply follows entirely from the extension
of additive valuations to the bracket space. -/
theorem supply (F : FiniteReadings v) (J : Finset Index) : Supply J v := by
  intro i _ _ hm Q _ b ho
  let : NeZero i.period := ⟨i.period_pos.ne'⟩
  exact factor_places F i.prime hm (index_allowed i) ho

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
