module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowMovingOrders
/-! # OddZeta.SingleRowSimultaneous · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel Kernel.Den Filter

/-- A fixed number of digit pairs and Taylor orders gives only finitely
many small-prime exclusions. -/
theorem finite_band_units (K : Finset ℕ) (D : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ k ∈ K, ∀ m ∈ range D, ∀ ℓ ∈ range D,
      k+2<p ∧ (p.Prime → Good p (seed k ℓ (m+1))) := by
  apply (eventually_all_finset K).mpr
  intro k _
  apply (eventually_all_finset _).mpr
  intro m _
  apply (eventually_all_finset _).mpr
  intro ℓ _
  let x := seed k ℓ (m+1)
  filter_upwards [eventually_gt_atTop (k+2),eventually_gt_atTop x.num.natAbs,
    eventually_gt_atTop x.den] with p hk hn hd
  refine ⟨hk,fun hp => ?_⟩
  let _ : Fact p.Prime := ⟨hp⟩
  exact Good.large (show x ≠ 0 from (band_pos (Nat.succ_pos _) _ _).ne') hn hd

/-- If p exceeds a positive fixed fraction of M, the upper digits of
all indices up to M lie below a single finite bound. -/
theorem large_digit {η : ℝ} {p M D v : ℕ} (hp : 0<p) (hd : 1/η < D)
    (hη : 0<η) (hm : 0<M) (hl : η*M < p) (hv : v≤M) : v/p < D := by
  have h1 := (div_lt_iff₀ hη).mp hd
  have h2 : (0:ℝ)<D := (by positivity : 0<1/η).trans hd
  have h3 : (M:ℝ) < D*p := by
    linarith only [mul_lt_mul_of_pos_right h1 (Nat.cast_pos (α:=ℝ) |>.mpr hm),
      mul_lt_mul_of_pos_left hl h2]
  exact (Nat.div_lt_iff_lt_mul hp).mpr (hv.trans_lt (by exact_mod_cast h3))

/-- Simultaneous vanishing criterion for every finite collection of
orders, with p>η(N+n) on the entire carry region. -/
theorem carry_simultaneous (K : Finset ℕ) {η : ℝ} (hη : 0<η) :
    ∀ᶠ M : ℕ in atTop, ∀ n N : ℕ, M=N+n → ∀ p : ℕ, p.Prime → η*M < p →
      p ≤ N%p+n%p → ∀ k ∈ K,
        Good p (seed k (N/p) (n/p+1)) ∧
        (Agree p ((p:ℚ)^(k+4+n.centralBinom.factorization p)*R k N n) 0 ↔
          (carrySum p (n%p) (N%p):ZMod p)=0) := by
  obtain ⟨D,hD⟩ := exists_nat_gt (1/η)
  obtain ⟨P,hP⟩ := eventually_atTop.mp (finite_band_units K D)
  have ht : Tendsto (fun M : ℕ => η*M) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hη
  filter_upwards [ht.eventually (eventually_ge_atTop (P:ℝ)),
    ht.eventually (eventually_ge_atTop ((2*D:ℕ):ℝ)),eventually_gt_atTop (0:ℕ)]
    with M h1 h2 hm
  intro n N he p hp hl hc k hk
  let _ : Fact p.Prime := ⟨hp⟩
  have h₁ : P < p := by exact_mod_cast h1.trans_lt hl
  have h₂ : 2*D < p := by exact_mod_cast h2.trans_lt hl
  have hd {v : ℕ} := large_digit (v:=v) hp.pos hD hη hm hl
  obtain ⟨hu,hg⟩ := hP p h₁.le k hk (n/p) (mem_range.mpr (hd (by omega)))
    (N/p) (mem_range.mpr (hd (by omega)))
  have hs : M<D*p := (Nat.div_lt_iff_lt_mul hp.pos).mp (hd (le_refl M))
  have ht : 2*M<p*p := by
    have h3 := Nat.mul_le_mul_right p h₂.le
    rw [mul_assoc] at h3
    omega
  exact ⟨hg hp,carry_zero_iff hu (Nat.mod_lt _ hp.pos) (Nat.mod_lt _ hp.pos)
    (Nat.div_add_mod _ _).symm (Nat.div_add_mod _ _).symm hc (by omega) (by omega) (hg hp)⟩

end OddZeta.SingleRow

#lint+ docBlameThm

