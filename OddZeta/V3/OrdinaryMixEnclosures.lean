module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixInteger
public import OddZeta.V3.OrdinaryMixMachine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixEnclosures · v3.0.0

Correctness of the executable selector for rational enclosure oracles.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

open Asym.Ray

/-- The requested bracket at denominator n⁴ determines a uniformly
sufficient rational phase approximation. -/
theorem Brackets.phase_error {x : ℝ} {e : Enclosure} (h : Brackets x e) :
    Err 3 (fun n : ℕ => (n:ℝ)*x - ((n:ℚ) * (e (n^4)).1 : ℚ)) := by
  apply Err.bound 1
  intro n hn
  have hp : 0 < (n:ℝ) := by positivity
  obtain ⟨hl,hu,hd⟩ := h (n^4) (by positivity)
  have ht : ((e (n^4)).2:ℝ) - ((e (n^4)).1:ℝ) ≤ 1/(n:ℝ)^4 := by
    simpa only [Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_natCast,Nat.cast_pow,Rat.cast_pow] using
      (Rat.cast_le (K := ℝ)).mpr hd
  push_cast
  rw [← mul_sub, abs_mul, abs_of_pos hp, abs_of_nonneg (sub_nonneg.mpr hl)]
  apply (mul_le_mul_of_nonneg_left ((sub_le_sub hu le_rfl).trans ht) hp.le).trans
  unfold eps
  field_simp
  exact le_rfl

variable {ι : Type} [Fintype ι] {l : ι → Coordinate} {e : ι → Enclosure}

/-- Actual trials have order-three errors on both kinds of coordinates,
with the same comparison index for every polynomial grid. -/
theorem Encloses.trials_error (h : Encloses l e) (i : ι) :
    Err 3 (fun n => values l n i 0 - (trials (program l e) n i:ℝ)) := by
  let P := comparison (program l e)
  have hP : gridBase (program l e i) ≤ P :=
    (le_sup (f := fun j => gridBase (program l e j)) (mem_univ i)).trans (le_max_right _ _)
  change Err 3 (fun n => phase (l i) n 0 - (estimate (encode (l i) (e i)) P n:ℝ))
  unfold program at hP
  rcases he : l i with ⟨p,k⟩|x
  · rw [he] at hP
    change p.val ≤ P at hP
    simp only [phase,encode,estimate,Executable.gridTrial_eq]
    exact ray_error k.val 3 ((Nat.sub_lt p.property.pos one_pos).trans_le hP)
  exact (h i x he).phase_error

variable [Nonempty ι] {G : Finset (Option ι × Option ι)} {δ ε : ℝ}

/-- Integer blocks, prescribed parts and all graph conditions. The search
contains only integer and rational computations relative to the enclosures. -/
theorem integer_joint (C : CoordinateSubspace)
    (hL : Periods l) (hi : InitialLI l) (he : Encloses l e)
    (S : Finset Nat.Primes) (hG : ∀ z ∈ G, z.1 ≠ z.2)
    (hδ : 0 < δ) (hε : 0 < ε) :
    Infima G S (values l) δ ε ∧
      Selected G S (values l) (trials (program l e)) (fun n i => denominator (l i) n)
        (fun n i => heightCenter (l i) n) (fun i => heightRate (l i)) δ ε :=
  integer_with_trials C hL hi (fun i => (he.trials_error i).weaken (by decide)) S hG hδ hε

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
