module

import Batteries.Tactic.Lint
public import OddZeta.PhaseRationalJets
public import OddZeta.PhaseCumulants
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseTruncation · v0.3.1

The error from replacing the exact centre by the prescribed rational truncation.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Search.Phase

open Filter Finset Real Asym Asym.Ray SingleRow
open scoped Topology


/-- The actual rational centre on the dyadic block with exponent E. -/
def centre (n : ℕ) : ℚ := rationalCenter (4*E n)

/-- Five powers of 1/n suffice, even before multiplication by the order. -/
theorem centre_error : Err 5 (fun n => (centre n:ℝ) - point 1) := by
  apply Err.bound 3
  intro n hn
  have hc : point 1 = Asym.center := by norm_num [point,Asym.center]
  rw [hc]
  refine (rationalCenter_bound _).trans ?_
  have hh : (n:ℝ) ≤ 2^E n := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
  rw [eps,one_div,one_div,inv_pow,inv_pow]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  exact (pow_le_pow_left₀ (Nat.cast_nonneg n) hh 5).trans (by
    rw [← pow_mul,Nat.mul_comm (E n) 5,pow_mul,pow_mul]
    gcongr
    norm_num)

/-- Lifting a delay-independent error to a window. -/
theorem lift_err {f : ℕ → ℝ} {d : ℕ} (hf : Err d f) (B : ℕ) :
    WindowErr 1 B d (fun n _ => f n) :=
  ⟨0,f,hf,fun _ _ _ _ => by simp⟩

/-- Product rule for errors on a common delay window. -/
theorem mul_err {f g : ℕ → ℕ → ℝ} {B i j : ℕ}
    (hf : WindowErr 1 B i f) (hg : WindowErr 1 B j g) :
    WindowErr 1 B (i+j) (fun n e => f n e * g n e) := by
  obtain ⟨b,t,ht,hh⟩ := hf
  obtain ⟨c,u,hu,hk⟩ := hg
  refine ⟨b+c, _, ht.times hu,fun n hn e he => ?_⟩
  rw [abs_mul,abs_mul,pow_add,mul_mul_mul_comm ((1+(e:ℝ))^b)]
  exact mul_le_mul (hh n hn e he) (hk n hn e he) (abs_nonneg _) (by positivity)

/-- The truncation remains accurate after taking any fixed power. -/
theorem centre_power (i : ℕ) :
    Err 5 (fun n => (centre n:ℝ)^i - point 1^i) := by
  have hb : Err 0 (fun n => (centre n:ℝ)) :=
    ((centre_error.weaken (Nat.zero_le _)).plus (Err.const (point 1))).eq (by intros; ring)
  induction i with
  | zero => exact (Err.zero 5).eq (by intros; ring)
  | succ i ih =>
    exact ((ih.times hb).plus (centre_error.scale (point 1^i))).eq (by intros; ring)

/-- Accuracy of every fixed restored derivative used by the algorithm. -/
theorem jet_error (B i : ℕ) :
    WindowErr 1 B 5 (fun n e => (valueJet (centre n) e i:ℝ) - shiftedJet 1 e 4 i) := by
  let term := fun j (n e : ℕ) => ((i.choose j:ℝ) * (4:ℕ).descFactorial j) *
      (shiftedJet 1 e 0 (i-j) * ((centre n:ℝ)^(4-j)-point 1^(4-j)))
  have h (j : ℕ) (_ : j ∈ range (i+1)) : WindowErr 1 B 5 (term j) :=
    (mul_err (invJet_control B (i-j)) (lift_err (centre_power (4-j)) B)).scale _
  apply (WindowErr.sum _ _ h).eq
  intro n _ e
  rw [valueJet_eq,← realJet_eq,realJet,realJet,← sum_sub_distrib]
  exact sum_congr rfl (by intros; unfold term; ring)

/-- The actual rational derivatives are polynomially bounded in the delay. -/
theorem jet_poly (B i : ℕ) :
    WindowErr 1 B 0 (fun n e => (valueJet (centre n) e i:ℝ)) := by
  have hx : WindowErr 1 B 0 (fun _ e => shiftedJet 1 e 4 i) := by
    let term := fun (j : ℕ) (_ : ℕ) (e : ℕ) => ((i.choose j:ℝ) * (4:ℕ).descFactorial j) *
        (shiftedJet 1 e 0 (i-j) * point 1^(4-j))
    have h (j : ℕ) (_ : j ∈ range (i+1)) : WindowErr 1 B 0 (term j) :=
      ((invJet_control B (i-j)).scale (((i.choose j:ℝ) * (4:ℕ).descFactorial j) *
        point 1^(4-j))).eq (by intros; unfold term; ring)
    exact (WindowErr.sum _ _ h).eq (fun _ _ e => realJet_eq e i)
  exact (((jet_error B i).weaken (Nat.zero_le _)).plus hx).eq (by intros; ring)

end OddZeta.Search.Phase
end

#lint+ docBlameThm
