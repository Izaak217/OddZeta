module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SearchPrimeBox
public import OddZeta.SingleRowSimultaneous
/-! # OddZeta.SearchPrimeLocal · v0.3.1 -/

@[expose] public section

namespace OddZeta.Search
open Finset Real

open Kernel Kernel.Den SingleRow Filter

/-- All shorter positive rational rows with bounded upper digits are
units at sufficiently large primes. This includes upper order zero. -/
theorem smaller_units (D : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ m ∈ range D, ∀ ℓ ∈ range D, m≤ℓ → 0<ℓ → p.Prime →
      Good p (R7 m (ℓ+1)) := by
  apply (eventually_all_finset _).mpr
  intro m _
  apply (eventually_all_finset _).mpr
  intro ℓ _
  let x := R7 m (ℓ+1)
  filter_upwards [eventually_gt_atTop x.num.natAbs,
    eventually_gt_atTop x.den] with p hn hd
  intro h h' hp
  let _ : Fact p.Prime := ⟨hp⟩
  have hx : 0 < R 4 (ℓ+1) m := (smaller_bounds (by decide : 0<4)
    (by omega : 2≤ℓ+1) (by omega : m≤ℓ+1)).1
  exact Good.large hx.ne' hn hd

/-- The exact local no-carry statement of Appendix A for every fixed
positive relative cutoff. No upper bound on N/n is needed. -/
theorem horizontal_local {η : ℝ} (hη : 0<η) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, n≤N → ∀ p : ℕ, p.Prime →
      η*(N+n:ℕ)<p → p≤N+n → ¬p ∣ n*N → n%p+N%p<p →
      Agree p ((p:ℚ)^7*R7 n N) (R7 (n/p) (N/p+1)) ∧
      Good p (R7 (n/p) (N/p+1)) ∧
      (R7 n N).den.factorization p = 7 ∧ (qmin n N).factorization p = 7 ∧
      (∀ a : ℤ, (q n N a).factorization p = 7) ∧
      (Q n).factorization p = 5*(if p≤2*(n%p) then 1 else 0) := by
  obtain ⟨D,hD⟩ := exists_nat_gt (1/η)
  obtain ⟨P,hP⟩ := eventually_atTop.mp (smaller_units D)
  have ht : Tendsto (fun n : ℕ => η*n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hη
  filter_upwards [ht.eventually (eventually_ge_atTop (P:ℝ)),
    ht.eventually (eventually_ge_atTop (D:ℝ)),
    ht.eventually (eventually_ge_atTop (orderScale 4:ℝ)),eventually_gt_atTop (0:ℕ)]
    with n h₁ h₂ h₃ hn
  intro N hl p hp hh hu hd hc
  let _ : Fact p.Prime := ⟨hp⟩
  have h₀ := (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (show n≤N+n by omega)) hη.le).trans_lt hh
  have hP' : P<p := by exact_mod_cast h₁.trans_lt h₀
  have hD' : D<p := by exact_mod_cast h₂.trans_lt h₀
  have hb : orderScale 4<p := by exact_mod_cast h₃.trans_lt h₀
  have hp' : 2<p := (by decide : 2≤orderScale 4).trans_lt hb
  have hm : 0<N+n := by omega
  have hfull := large_digit hp.pos hD hη hm hh le_rfl
  have hs : N+n<p*p := ((Nat.div_lt_iff_lt_mul hp.pos).mp hfull).trans_le
    (Nat.mul_le_mul_right _ hD'.le)
  have hs' : 2*n<p*p := by omega
  have ha : ¬p ∣ n := fun h => hd (dvd_mul_of_dvd_left h _)
  have ha' : ¬p ∣ N := fun h => hd (dvd_mul_of_dvd_right h _)
  have hN := Nat.div_add_mod N p
  have hn' := Nat.div_add_mod n p
  have hneq := Nat.pos_of_ne_zero (Nat.dvd_iff_mod_eq_zero.not.mp ha')
  have hprop : n/p≤N/p := Nat.div_le_div_right hl
  have hpos : 0<N/p := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at hN
    rw [Nat.eq_zero_of_le_zero (hprop.trans h),mul_zero] at hn'
    omega
  have hgood := hP p hP'.le (n/p)
    (mem_range.mpr (large_digit hp.pos hD hη hm hh (by omega))) (N/p)
    (mem_range.mpr (large_digit hp.pos hD hη hm hh (by omega))) hprop hpos hp
  have hscale : Good p (scale 4) := by
    rw [← scale_eq]
    exact Good.small (scale_positive _) hb
  have had : Agree p ((p:ℚ)^7*R7 n N) (R7 (n/p) (N/p+1)) :=
    no_carry_descent (ℓ:=N/p) hp' hscale hs' hs (by omega) (by rw [Nat.mul_succ]; omega)
  have hg := Agree.good had hgood
  have hq (a : ℤ) : (q n N a).factorization p = 7 := by
    rw [q_moving]
    exact moving_order hn ha hs' (by decide : 5<7) hg a
  refine ⟨had,hgood,good_exact (by decide) hg,?_,hq,?_⟩
  · obtain ⟨a,h⟩ := qmin_attained hn N
    rw [← h,hq]
  have hQ := double_order hn ha hs'
  rw [← Q_twice,Nat.factorization_mul (by decide) (Q_pos hn).ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) hp'),
    zero_add,carry_index hs'] at hQ
  exact hQ

/-- The product of the primes outside K₀ dominates the literal fraction
used in the determinant estimate, even if K₀ contains additional primes. -/
theorem retained_ratio (b : Box) (n N : ℕ) :
    (modulus b.primes:ℝ)/K0 n N ≤ modulus (b.primes \ heavy n N) := by
  have h₁ := modulus_pos (Box.prime b)
  have h₂ : 0 < modulus (b.primes \ heavy n N) :=
    modulus_pos fun p h => Box.prime b p (Finset.mem_sdiff.mp h).1
  have h₃ := K0_pos n N
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_div (by positivity) (by positivity)]
  linarith only [retained_mass b n N]

/-- The literal strict recovery inequality of the appendix, uniform
over all sufficiently narrow boxes meeting a listed pair. -/
theorem recovery_ratio :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, n≤N → N<3*n →
      (qmin n N:ℚ) ≤ limit n N → ∀ b : Box, b.Valid → b.Inside n N →
      (b.span:ℝ)≤δ*n → 2*√((modulus b.primes:ℝ)*b.height) <
        (modulus b.primes:ℝ)/K0 n N := by
  obtain ⟨d,hd,h⟩ := box_mass_small (by norm_num : (0:ℝ)<1/20)
  obtain ⟨e,he,h'⟩ := box_height_small (by norm_num : (0:ℝ)<1/20)
  refine ⟨min d e,by positivity,?_⟩
  filter_upwards [h,h',heavy_bound,eventually_ge_atTop (100:ℕ)] with n hM hH hK hn
  intro N hl hu hq b hb hi hs
  have hm := (abs_le.mp (hM N hl hu b hb hi (hs.trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))))).1
  have hh := hH N hu b hb hi (hs.trans
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)))
  have hk := hK N hl hu hq
  have h₁ := modulus_pos (Box.prime b)
  have h₂ := Box.height_pos hb
  have h₃ := K0_pos n N
  have h₄ : (100:ℝ)≤n := by exact_mod_cast hn
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by norm_num) (by positivity),log_sqrt (by positivity),
    log_mul (by positivity) (by positivity),log_div (by positivity) (by positivity)]
  linarith only [hm,hh,hk,h₄,log_two_lt_d9]

end OddZeta.Search

#lint+ docBlameThm

