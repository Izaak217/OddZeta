module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientLists
public import OddZeta.V3.CharacterConstants
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientConductors · v3.0.0

Match the conductor-four slots of the quotient with the primitive
character benchmark. Ordinary limits are used at weight one. The
identification with the unordered series is only used above one.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window

open Polynomial Finset Filter Topology EulerWindow

variable {ι τ F : Type} [Field F] [CharZero F] [Algebra F ℂ]
  {S : Finset ι} {r d : ι → ℕ} {x : ι → ℚ} {s n b h : ℕ}


/-- Above order one the ordinary alternating limit is the absolutely
convergent real beta series in the character benchmark. -/
theorem beta_series {k : ℕ} (hk : 1 < k) : beta k = Character.beta k := by
  have hi : Function.Injective (fun n : ℕ => n*2+1) := fun i j h => by dsimp at h; omega
  have hs : Summable (fun n : ℕ => (-1:ℝ)^n / ((n:ℝ)*2+1)^k) := by
    apply Summable.of_norm
    have hn : ∀ i : ℕ, |(i:ℝ)*2+1| = (i:ℝ)*2+1 := fun i => abs_of_nonneg (by positivity)
    simpa [Function.comp_def,norm_div,norm_pow,Real.norm_eq_abs,hn] using
      (Real.summable_one_div_nat_pow.mpr hk).comp_injective hi
  apply tendsto_nhds_unique (alternating_tendsto (a := 2) (b := 1) (by decide)
    (by decide) (Nat.zero_lt_of_lt hk))
  unfold Character.beta
  change Tendsto (fun m => alternatingPartial 2 1 k m) atTop _
  simpa only [alternatingPartial,Nat.cast_ofNat,Nat.cast_one,mul_comm (2:ℝ)] using
    hs.hasSum.tendsto_sum_nat

/-- Ambient benchmark containing the Tate coordinate, prime logarithms,
and all the noncritical primitive character values. -/
abbrev Benchmark := Option (Nat.Primes ⊕ Character.Index)

/-- Position of the circular entry of weight k. Index zero denotes pi. -/
def circleIndex (k : ℕ) : Benchmark :=
  if k = 0 then none else if k = 1 then some (.inl ⟨2,Nat.prime_two⟩) else
    if Even k then some (.inr (Character.betaIndex ((k-2)/2))) else
      some (.inr (Character.zetaIndex ((k-3)/2)))

/-- Recover the weight used by this injection. -/
def circleWeight : Benchmark → ℕ
  | none => 0
  | some (.inl _) => 1
  | some (.inr i) => i.j

/-- No circular slots in the extraction list coincide as benchmark indices. -/
theorem circleIndex_injective : Function.Injective circleIndex := by
  apply Function.LeftInverse.injective (g := circleWeight)
  intro k
  unfold circleIndex
  split_ifs <;> simp only [circleWeight,Character.betaIndex,Character.zetaIndex]
  all_goals try simp only [Nat.even_iff] at *
  all_goals omega

/-- At index zero the actual benchmark uses pi itself. -/
theorem circleIndex_pi : Character.values (circleIndex 0) = (Real.pi:ℂ) := rfl

/-- Exact value of every positive circular slot. -/
theorem circleIndex_value (k : ℕ) (hk : 0 < k) :
    Character.values (circleIndex k) = conductor k := by
  rw [circleIndex,ite_eq_right hk.ne',conductor]
  by_cases he : k = 1
  · subst k
    simp [Character.values,Character.primeLog]
  rw [ite_eq_right he,ite_eq_right he]
  by_cases hp : Even k
  · rw [ite_eq_left hp,ite_eq_left hp,Character.values,Character.betaIndex_value]
    rw [Nat.even_iff] at hp
    rw [show 2*((k-2)/2)+2 = k by omega,beta_series (by omega)]
  rw [ite_eq_right hp,ite_eq_right hp,Character.values,Character.zetaIndex_value]
  rw [Nat.even_iff] at hp
  rw [show 2*((k-3)/2)+3 = k by omega]


end OddZeta.V3.Quotient.Window

#lint+ docBlameThm
