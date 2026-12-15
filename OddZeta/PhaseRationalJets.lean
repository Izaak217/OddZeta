module

import Batteries.Tactic.Lint
public import OddZeta.PhaseMoments
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FunProp
/-! # OddZeta.PhaseRationalJets · v0.3.1

Rational computation of shifted derivatives at the fixed exponential value 1/16.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Search.Phase

open Filter Finset Real Asym Asym.Ray Kernel
open scoped Topology


/-- Product-rule recurrence for the derivatives of the delayed denominator.
The power of t is inserted separately. -/
def invJet (e : ℕ) : ℕ → ℚ
  | 0 => 16/15
  | n+1 => 16/15*(-(e:ℚ))^(n+1) +
      ∑ j ∈ range (n+1), ((n+1).choose (j+1):ℚ) * ((-1)^(j+1)/15) * invJet e (n-j)
termination_by n => n
decreasing_by omega

/-- The rational recurrence gives the exact jet at the diagonal centre. -/
theorem invJet_eq (e n : ℕ) : (invJet e n:ℝ) = shiftedJet 1 e 0 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h := jet_identity (A:=1) (by decide) e n
    cases n with
    | zero =>
      norm_num [invJet,ratio] at h ⊢
      linarith
    | succ n =>
      rw [sum_range_succ'] at h
      have hc : (ratio 1:ℝ) = 1/15 := by norm_num [ratio]
      have he : ∀ j ∈ range (n+1), ((n+1).choose (j+1):ℝ) *
          ((-1)^(j+1)/15:ℝ) * invJet e (n-j) =
          -(((n+1).choose (j+1):ℝ) * (-(-1)^(j+1) * (1/15:ℝ)) *
            shiftedJet 1 e 0 (n+1-(j+1))) := by
        intro j _
        rw [ih (n-j) (by omega),Nat.add_sub_add_right]
        ring
      simp only [hc, Nat.succ_ne_zero, ite_false, ite_true, Nat.choose_zero_right, Nat.cast_one,
        one_mul, Nat.sub_zero] at h
      rw [invJet]
      push_cast
      rw [sum_congr rfl he,sum_neg_distrib]
      linarith only [h]

/-- Restore the fourth power of the centre by Leibniz's formula. -/
def valueJet (r : ℚ) (e i : ℕ) : ℚ :=
  ∑ j ∈ range (i+1), ((i.choose j:ℚ) * (4:ℕ).descFactorial j) *
    (invJet e (i-j) * r^(4-j))

/-- A common real polynomial for the exact and truncated evaluations. -/
def realJet (x : ℝ) (e i : ℕ) : ℝ :=
  ∑ j ∈ range (i+1), ((i.choose j:ℝ) * (4:ℕ).descFactorial j) *
    (shiftedJet 1 e 0 (i-j) * x^(4-j))

/-- Rational computation agrees with real polynomial evaluation. -/
theorem valueJet_eq (r : ℚ) (e i : ℕ) : (valueJet r e i:ℝ) = realJet r e i := by
  simp [valueJet,realJet,invJet_eq]

/-- Full analytic identification at every differentiation order. -/
theorem realJet_eq (e i : ℕ) : realJet (point 1) e i = shiftedJet 1 e 4 i := by
  have h : test 1 e 4 = (fun x : ℝ => x^4) * test 1 e 0 := by
    funext x
    simp only [test,g,Pi.mul_apply,pow_zero]
    ring
  have hp : ContDiffAt ℝ i (fun x : ℝ => x^4) (point 1) := by fun_prop
  rw [shiftedJet, realJet, h, iteratedDeriv_mul hp (Ray.smooth (by decide) e 0 i)]
  refine sum_congr rfl ?_
  intro j _
  rw [iteratedDeriv_pow,shiftedJet]
  ring

/-- Polynomial delay cost of the denominator derivatives. -/
theorem invJet_control (B i : ℕ) :
    WindowErr 1 B 0 (fun _ e => shiftedJet 1 e 0 i) := by
  obtain ⟨C,hC,h⟩ := tilt_jet_bound (A:=1) (by decide) 0 i
  refine ⟨i, _,Err.const C,?_⟩
  intro n _ e _
  have hh := h e (point 1) (by rw [sub_self,abs_zero]; exact (half_pos (point_pos (by decide))).le)
  change |shiftedJet 1 e 0 i| ≤ _
  rw [shiftedJet,test_eq,iteratedDeriv_const_mul_field,abs_mul,
    abs_of_pos (show 0 < multiplier 1 e from exp_pos _),abs_of_nonneg hC]
  refine (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans_eq ?_
  rw [exp_neg]
  field_simp

end OddZeta.Search.Phase
end

#lint+ docBlameThm
