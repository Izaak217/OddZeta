module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixAlgebraic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixLogGrid · v3.0.0

Checking the initial logarithmic resonance in the mixed example.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

open Asym.Ray

variable (p : Nat.Primes) (k : {k : ℕ // 0 < k})

/-- The ordinary logarithm paired with the prime grid of the same base. -/
def logGrid : Option Unit → Coordinate :=
  extend (.inl (p,k)) (fun _ => .inr (Real.log ((p.val:ℝ)/(p.val-1:ℝ))))

/-- The logarithm in the linear test is a quarter of the logarithmic center. -/
theorem log_center :
    Real.log ((p.val:ℝ)/(p.val-1:ℝ)) = (1/4) * point (p.val-1) := by
  rw [point,Nat.cast_sub p.property.pos,Nat.cast_one,sub_add_cancel]
  ring

/-- The logarithm is an ordinary period coefficient. -/
theorem logGrid_periods : Periods (logGrid p k) := by
  rintro (_|⟨⟩) x he
  · cases he
  · cases he
    rw [log_center,Complex.ofReal_mul]
    rw [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
    exact curvePeriodField.mul_mem (curvePeriodField.div_mem curvePeriodField.one_mem (by norm_num)) (point_mem (prev_pos p))

/-- Among these mixed pairs the obstruction occurs exactly at order four.
The proof only uses the known transcendence of one logarithm. -/
theorem logGrid_iff : InitialLI (logGrid p k) ↔ k.val ≠ 1 := by
  constructor
  · intro h hk
    let q : ℚ := 4*slopeFactor (p.val-1) 1
    let b := fun j : Option Unit => j.elim (1:ℚ) (fun _ => -q)
    have hh := initialLI_iff.mp h 0 b (by
      simp only [Fintype.sum_option,Fintype.sum_unique,b,Option.elim_none,Option.elim_some,
        logGrid,extend,alpha,Asym.Ray.slope,hk,q,pow_one]
      rw [log_center]
      push_cast
      ring)
    exact one_ne_zero (hh.2 none)
  · intro hk
    let m := fun j : Option (Option Unit) => j.elim 0 (fun i => i.elim k.val (fun _ => 1))
    let q := fun j : Option (Option Unit) => j.elim (1:ℚ)
      (fun i => i.elim (slopeFactor (p.val-1) k.val) (fun _ => 1/4))
    have hm : Function.Injective m := by
      have h₀ := k.property
      rintro (_|(_|⟨⟩)) (_|(_|⟨⟩)) he <;> simp [m] at he ⊢ <;> omega
    have hq : ∀ j, q j ≠ 0 := by
      rintro (_|(_|⟨⟩))
      · exact one_ne_zero
      · exact (slopeFactor_pos _ _).ne'
      · norm_num [q]
    unfold InitialLI
    convert independent_powers hm hq (point_transcendental (prev_pos p)) using 1
    funext j
    rcases j with (_|(_|⟨⟩))
    · simp [q,m]
    · rfl
    · simp only [logGrid,extend,alpha,m,q,Option.elim_some,Rat.cast_div,Rat.cast_one,
        Rat.cast_ofNat,pow_one]
      exact log_center p

/-- In particular log 2 cannot accompany (4,2), and it can accompany (7,2). -/
theorem logTwo_examples :
    ¬ InitialLI (extend (.inl (⟨2,Nat.prime_two⟩,⟨1,one_pos⟩))
        (fun _ : Unit => .inr (Real.log 2))) ∧
      InitialLI (extend (.inl (⟨2,Nat.prime_two⟩,⟨4,by decide⟩))
        (fun _ : Unit => .inr (Real.log 2))) := by
  have h₁ := logGrid_iff ⟨2,Nat.prime_two⟩ ⟨1,one_pos⟩
  have h₄ := logGrid_iff ⟨2,Nat.prime_two⟩ ⟨4,by decide⟩
  norm_num [logGrid] at h₁ h₄
  exact ⟨h₁,h₄⟩

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
