module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SearchPrimeWindows
/-! # OddZeta.SearchPrimeApprox · v0.3.1 -/

@[expose] public section

namespace OddZeta.Search
open Finset Real

open Kernel Kernel.Den SingleRow Chebyshev Filter

/-- Relative error on a compact interval of multiples of the order. -/
def Accurate (n : ℕ) : Prop :=
  ∀ x : ℝ, (n:ℝ) ≤ 4*x → x ≤ 5*n → |theta x-x| ≤ 0.0001*n

/-- The exact numerical accuracy used for the margin is eventually
available without any effective cutoff. -/
theorem eventually_accurate : ∀ᶠ n : ℕ in atTop, Accurate n :=
  theta_window (by norm_num : (0:ℝ)<0.0001)

/-- First-band interval loss estimate with explicit linear error. -/
theorem first_estimate {n N : ℕ} (hl : n≤N) (hu : N≤2*n) (h : Accurate n) :
    mass (firstWindow n N) - mass (firstBand n) ≤
      ((N:ℝ)-n)/2-n+0.0004*n := by
  have h₁ : (n:ℝ)≤N := by exact_mod_cast hl
  have h₂ : (N:ℝ)≤2*n := by exact_mod_cast hu
  have h₀ : (0:ℝ)≤n := by positivity
  rw [firstWindow,firstBand,primeBand_mass (by linarith),primeBand_mass (by linarith)]
  have hN := abs_le.mp (h N (by linarith) (by linarith))
  have hM := abs_le.mp (h (((N:ℝ)+n)/2) (by linarith) (by linarith))
  have hn := abs_le.mp (h n (by linarith) (by linarith))
  have ht := abs_le.mp (h (2*n) (by linarith) (by linarith))
  linarith only [hN.2,hM.1,hn.2,ht.1]

/-- The second central band saves n/6 apart from the short allowed
interval of length (N−n)/4 and the explicit theta errors. -/
theorem second_estimate {n N : ℕ} (hl : n≤N) (hu : 2*N≤3*n) (h : Accurate n) :
    mass (secondWindow n N) - mass (secondBand n) ≤
      ((N:ℝ)-n)/4-n/6+0.0004*n := by
  have h₁ : (n:ℝ)≤N := by exact_mod_cast hl
  have h₂ : 2*(N:ℝ)≤3*n := by exact_mod_cast hu
  have h₀ : (0:ℝ)≤n := by positivity
  rw [secondWindow,secondBand,primeBand_mass (by linarith),primeBand_mass (by linarith)]
  have hN := abs_le.mp (h (N/2) (by linarith) (by linarith))
  have hM := abs_le.mp (h (((N:ℝ)+n)/4) (by linarith) (by linarith))
  have hn := abs_le.mp (h (n/2) (by linarith) (by linarith))
  have ht := abs_le.mp (h (2*n/3) (by linarith) (by linarith))
  linarith only [hN.2,hM.1,hn.2,ht.1]

/-- Central loss estimates in the three overlapping ranges. The
bounds concern the exact retained support used to lower-bound H. -/
theorem loss_cases {n N : ℕ} (hn : 8≤n) (hl : n≤N) (hr : Room n N) (ha : Accurate n) :
    (2*N ≤ 3*n → mass (centralLoss n N) ≤
      2*(n:ℝ)*log 2 + 3*((N:ℝ)-n)/4 - 7*n/6 + 0.0008*n) ∧
    (N ≤ 2*n → mass (centralLoss n N) ≤
      2*(n:ℝ)*log 2 + ((N:ℝ)-n)/2 - n + 0.0004*n) ∧
    mass (centralLoss n N) ≤ 2*(n:ℝ)*log 2 := by
  refine ⟨fun hu => ?_,fun hu => ?_,central_loss⟩
  · linarith only [loss_near hn hl hu hr,first_estimate hl (by omega) ha,second_estimate hl hu ha]
  · linarith only [loss_mid hn hl hu hr,first_estimate hl hu ha]

/-- The two logarithmic overheads fit into three thousandths of n. -/
theorem grid_overhead :
    ∀ᶠ n : ℕ in atTop, log (Q n)/2 + log 8 ≤ 5*n*log 2+0.003*n := by
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (2000:ℝ)),
    eventually_ge_atTop (3000:ℕ)] with n h hn
  have hn' : 0<n := by omega
  have h1 := log_power (T:=1000) (by exact_mod_cast hn' : 1≤(n:ℝ)) 1 (by norm_num; linarith)
  have h2 : (3000:ℝ)≤n := by exact_mod_cast hn
  have h3 : log (8:ℝ) < 3 := by
    rw [show (8:ℝ)=2^3 by norm_num,log_pow]
    norm_num
    linarith [log_two_lt_d9]
  rw [Q_grid]
  linarith only [h1,h2,h3,log_grid_upper hn']

end OddZeta.Search

#lint+ docBlameThm

