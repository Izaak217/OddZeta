module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixMachine
public import OddZeta.SingleRowRates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixFractions · v3.0.0

Executable fractions, normalized errors and reduced ordinary denominators.
-/

@[expose] public section

section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

open Asym.Ray

/-- Executable corrected fraction, with a possible delay on each grid. -/
def fraction : Code → ℕ → ℕ → ℤ → ℚ
  | .inl (p,k) => fun n e a =>
      Search.row k.val n ((p.val-1)*n+e) + (a:ℚ)/signedGrid (p.val-1) n
  | .inr _ => fun n _ a => (a:ℚ)/n

/-- The actual rational correction in mathematical notation. -/
noncomputable def corrected : Coordinate → ℕ → ℕ → ℤ → ℚ
  | .inl (p,k) => fun n e a =>
      Kernel.R k.val ((p.val-1)*n+e) n + (a:ℚ)/signedGrid (p.val-1) n
  | .inr _ => fun n _ a => (a:ℚ)/n

/-- Each programmed fraction agrees with its mathematical correction. -/
theorem fraction_eq (c : Coordinate) (e : Enclosure) :
    fraction (encode c e) = corrected c := by
  funext n d a
  rcases c with ⟨p,k⟩|x
  · simp only [fraction,encode,corrected,Search.row_eq]
  · rfl

/-- The target real number of a coordinate. -/
noncomputable def target : Coordinate → ℝ
  | .inl (_,k) => zetaReal (k.val+3)
  | .inr x => x

/-- The positive scale for the normalized approximation error. -/
noncomputable def scale : Coordinate → ℕ → ℝ
  | .inl (p,_) => SingleRow.grid (p.val-1)
  | .inr _ => fun n => n

/-- Positivity holds for every positive row. -/
theorem scale_pos (c : Coordinate) {n : ℕ} (hn : 0 < n) :
    0 < scale c n := by
  rcases c with ⟨p,k⟩|x
  · exact SingleRow.grid_pos (prev_pos p) hn
  · exact Nat.cast_pos.mpr hn

/-- Each delay and either sign of the correction give the stated scaled
error of the exact rational fraction. -/
theorem error_eq (c : Coordinate) {n : ℕ} (hn : 0 < n) (d : ℕ) (a : ℤ) :
    |phase c n d - a| = scale c n * |target c - (corrected c n d a:ℝ)| := by
  rcases c with ⟨p,k⟩|x
  · have hs : (signedGrid (p.val-1) n:ℝ) ≠ 0 := by
      apply abs_pos.mp
      rw [SingleRow.grid_abs]
      exact SingleRow.grid_pos (prev_pos p) hn
    rw [phase,ray,scale,target,corrected,← SingleRow.grid_abs,← abs_mul]
    push_cast
    congr 1
    conv_rhs => rw [← sub_sub,mul_sub,mul_div_cancel₀ _ hs]
  · have hp : (n:ℝ) ≠ 0 := by positivity
    rw [phase,scale,target,corrected]
    push_cast
    conv_rhs => lhs; rw [← abs_of_pos (Nat.cast_pos.mpr hn : 0 < (n:ℝ))]
    rw [← abs_mul,mul_sub,mul_div_cancel₀ _ hp]

/-- The grid denominator test concerns exactly the reduced denominator
of the computed fraction, with the sign included in the divisor. -/
theorem grid_den (p : Nat.Primes) (k : {k : ℕ // 0 < k}) (n : ℕ) (a : ℤ) :
    denominator (.inl (p,k)) n a = (corrected (.inl (p,k)) n 0 a).den := rfl

/-- Adjacent vertices force full reduction of the ordinary fraction.
Both possible orientations of an edge are accepted. -/
theorem ordinary_den {ι : Type} {G : Finset (Option ι × Option ι)}
    {n : ℕ} (hn : 0 < n) {a : ι → ℤ}
    (hc : coprimeOn G n (fun i => (a i).natAbs)) {i : ι}
    (he : (none,some i) ∈ G ∨ (some i,none) ∈ G)
    (x : ℝ) (d : ℕ) : (corrected (.inr x) n d (a i)).den = n := by
  have hh : Nat.Coprime (a i).natAbs n := by
    rcases he with he|he
    · exact (hc _ he).symm
    · exact hc _ he
  have hz := Rat.den_div_eq_of_coprime (a := a i) (b := (n:ℤ))
    (by exact_mod_cast hn) (by simpa only [Int.natAbs_natCast] using hh)
  rw [Int.cast_natCast] at hz
  exact Int.ofNat_inj.mp hz

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
