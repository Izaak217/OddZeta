module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SearchPrimeUniform
public import OddZeta.SearchPrimeBoxMass
/-! # OddZeta.SearchPrimeRanges · v0.3.1 -/

@[expose] public section

namespace OddZeta.Search
open Finset Real

open Kernel Kernel.Den SingleRow Filter Chebyshev

/-- Approximate prime weight on any interval with endpoints in the
compact range of the uniform theta bound. -/
theorem band_deviation {n : ℕ} {a b ε : ℝ}
    (hθ : ∀ x : ℝ, (n:ℝ)≤4*x → x≤5*n → |theta x-x|≤ε*n)
    (ha : (n:ℝ)≤4*a) (hab : a≤b) (hb : b≤5*n) :
    |mass (primeBand a b)-(b-a)| ≤ 2*ε*n := by
  have h₁ := abs_le.mp (hθ a ha (hab.trans hb))
  have h₂ := abs_le.mp (hθ b (by linarith only [ha,hab]) hb)
  rw [primeBand_mass hab]
  apply abs_le.mpr
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

/-- The whole open carry interval used for K₀. -/
noncomputable def carryBand (n N : ℕ) := (Ioo N (N+n)).filter Nat.Prime

/-- The exception set really is a subset of the full open interval. -/
theorem heavy_subset {n N : ℕ} : heavy n N ⊆ carryBand n N := by
  intro p hp
  obtain ⟨h₁,h₂,_⟩ := heavy_mem.mp hp
  exact mem_filter.mpr ⟨mem_Ioo.mpr h₁,h₂⟩

/-- In the strip the entire carry interval has weight n+o(n).
The upper endpoint is strictly excluded even when it is prime. -/
theorem carry_mass {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, n≤N → N<3*n →
      |mass (carryBand n N)-n| ≤ ε*n := by
  filter_upwards [eventually_gt_atTop (0:ℕ),theta_window (show 0<ε/4 by positivity),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (2/ε))]
      with n hn hθ hlarge
  intro N hl hu
  have hset : carryBand n N = primeBand N (N+n-1:ℕ) := by
    ext p
    rw [carryBand,mem_filter,mem_Ioo,natBand_mem,
      show p≤N+n-1 ↔ p<N+n by omega,and_assoc]
  rw [hset]
  have h := abs_le.mp (band_deviation (a:=N) (b:=(N+n-1:ℕ)) hθ
    (by exact_mod_cast (show n≤4*N by omega))
    (by exact_mod_cast (show N≤N+n-1 by omega))
    (by exact_mod_cast (show N+n-1≤5*n by omega)))
  have hx : ((N+n-1:ℕ):ℝ)+1=N+n := by exact_mod_cast (show N+n-1+1=N+n by omega)
  apply abs_le.mpr
  constructor <;> linarith only [h.1,h.2,hx,(div_le_iff₀ he).mp hlarge]

/-- Both relative band errors are arbitrarily small, in the actual
ranges where the respective no-carry windows apply. -/
theorem range_errors {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, n≤N →
      (N≤2*n → mass (firstWindow n N)-mass (firstBand n) ≤
        ((N:ℝ)-n)/2-n+ε*n) ∧
      (2*N≤3*n → mass (secondWindow n N)-mass (secondBand n) ≤
        ((N:ℝ)-n)/4-n/6+ε*n) := by
  filter_upwards [theta_window (show 0<ε/4 by positivity)] with n hθ
  intro N hl
  have h₀ : (0:ℝ)≤n := by positivity
  have h₁ : (n:ℝ)≤N := Nat.cast_le.mpr hl
  constructor
  · intro hu
    have h₂ : (N:ℝ)≤2*n := by exact_mod_cast hu
    have h₃ := (abs_le.mp (band_deviation (a:=((N:ℝ)+n)/2) (b:=N) hθ
      (by linarith) (by linarith) (by linarith))).2
    have h₄ := (abs_le.mp (band_deviation (a:=n) (b:=2*n) hθ
      (by linarith) (by linarith) (by linarith))).1
    rw [firstWindow,firstBand]
    linarith only [h₃,h₄]
  intro hu
  have h₂ : 2*(N:ℝ)≤3*n := by exact_mod_cast hu
  have h₃ := (abs_le.mp (band_deviation (a:=((N:ℝ)+n)/4) (b:=N/2) hθ
    (by linarith) (by linarith) (by linarith))).2
  have h₄ := (abs_le.mp (band_deviation (a:=n/2) (b:=2*n/3) hθ
    (by linarith) (by linarith) (by linarith))).1
  rw [secondWindow,secondBand]
  linarith only [h₃,h₄]

/-- Three upper bounds for w, with any prescribed positive error.
The bounds overlap at the transition endpoints. -/
theorem overlap_ranges {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, n≤N → N<3*n →
      (2*N≤3*n → w n N ≤ 2*log 2 + 3*(N/(n:ℝ)-1)/4 - 7/6 + ε) ∧
      (N≤2*n → w n N ≤ 2*log 2 + (N/(n:ℝ)-1)/2 - 1 + ε) ∧
      w n N ≤ 2*log 2 + ε := by
  filter_upwards [overlap_small (show 0<ε/3 by positivity),
    range_errors (show 0<ε/3 by positivity),eventually_room,
    eventually_ge_atTop (8:ℕ)] with n hw hb hr hn
  intro N hl hu
  have hn' := Nat.cast_pos (α:=ℝ) |>.mpr (show 0<n by omega)
  have h₀ := (hw N hl hu).2
  have h₁ : (n:ℝ)*(N/(n:ℝ))=N := mul_div_cancel₀ _ hn'.ne'
  obtain ⟨h₂,h₃⟩ := hb N hl
  refine ⟨fun hs => ?_,fun hs => ?_,?_⟩
  · apply le_of_mul_le_mul_left _ hn'
    linarith only [h₀,h₁,h₂ (by omega),h₃ hs,loss_near hn hl hs (hr N)]
  · apply le_of_mul_le_mul_left _ hn'
    linarith only [h₀,h₁,h₂ hs,loss_mid hn hl hs (hr N),mul_nonneg he.le hn'.le]
  apply le_of_mul_le_mul_left _ hn'
  linarith only [h₀,central_loss (n:=n) (N:=N),mul_nonneg he.le hn'.le]

end OddZeta.Search

#lint+ docBlameThm

