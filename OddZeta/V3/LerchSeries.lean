module

import Batteries.Tactic.Lint
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Damped Lerch series and residue classes · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open Finset ZMod

/-- The analytic Lerch series. The identities below use the open disk and a positive real
shift, so they apply to rational shifts without a choice of branch. -/
def phi (z : ℂ) (k : ℕ) (a : ℝ) : ℂ :=
  ∑' n : ℕ, z ^ n / ((n : ℂ) + a) ^ k

/-- A periodic coefficient profile evaluated at the series index, including zero. -/
def twist {N : ℕ} (c : ZMod N → ℂ) (z : ℂ) (k : ℕ) (a : ℝ) : ℂ :=
  ∑' n : ℕ, c n * (z ^ n / ((n : ℂ) + a) ^ k)

/-- Classical polylogarithm with positive initial index, used only on the open unit disk. -/
def li (z : ℂ) (k : ℕ) : ℂ :=
  ∑' n : ℕ, z ^ (n + 1) / ((n : ℂ) + 1) ^ k

/-- The prime reciprocal value of §8.422, defined also at composite damping indices. -/
def dirichlet {N : ℕ} (χ : DirichletCharacter ℂ N) (p k : ℕ) (a : ℝ) : ℂ :=
  twist χ (p : ℂ)⁻¹ k a

variable {N : ℕ} [NeZero N] {z : ℂ} {a : ℝ}

/-- Absolute convergence for every finite periodic profile and every nonnegative order. -/
theorem summable_twist (c : ZMod N → ℂ) (hz : ‖z‖ < 1) (k : ℕ) (ha : 0 < a) :
    Summable (fun n : ℕ => c n * (z ^ n / ((n : ℂ) + a) ^ k)) := by
  refine Summable.of_norm_bounded
    (((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left ‖c‖).mul_right (a ^ k)⁻¹) ?_
  intro n
  have he : ‖(n : ℂ) + a‖ = n + a := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [norm_mul, norm_div, norm_pow, norm_pow, he, ← div_eq_mul_inv, mul_div_assoc]
  gcongr
  · exact norm_le_pi_norm c (n : ZMod N)
  · exact le_add_of_nonneg_left (Nat.cast_nonneg n)

/-- Convergence of the untwisted series, including at order one. -/
theorem summable_phi (hz : ‖z‖ < 1) (k : ℕ) (ha : 0 < a) :
    Summable (fun n : ℕ => z ^ n / ((n : ℂ) + a) ^ k) := by
  simpa only [one_mul] using summable_twist (fun _ : ZMod 1 => 1) hz k ha

/-- Conversion between the ordinary series at shift one and the polylogarithm. -/
theorem li_eq_mul_phi (z : ℂ) (k : ℕ) : li z k = z * phi z k 1 := by
  rw [li, phi, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [Complex.ofReal_one, pow_succ', mul_div_assoc]

/-- Absolute convergence of the scaled positive-index series. -/
theorem summable_li (hz : ‖z‖ < 1) (k : ℕ) :
    Summable (fun n : ℕ => z ^ (n + 1) / ((n : ℂ) + 1) ^ k) := by
  simpa only [Complex.ofReal_one, pow_succ' z, mul_div_assoc] using
    (summable_phi hz k (show (0 : ℝ) < 1 by norm_num)).mul_left z

/-- Reducing any positive shift by one gives an explicit initial term. -/
theorem phi_shift (hz : ‖z‖ < 1) (k : ℕ) (ha : 0 < a) :
    phi z k a = 1 / (a : ℂ) ^ k + z * phi z k (a + 1) := by
  rw [phi, (summable_phi hz k ha).tsum_eq_zero_add, phi, ← tsum_mul_left]
  simp only [pow_zero, Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one,
    Complex.ofReal_add, Complex.ofReal_one]
  congr 1
  refine tsum_congr fun n => ?_
  rw [pow_succ', mul_div_assoc, add_assoc, add_comm (1 : ℂ)]

/-- Prime reciprocal damping belongs to the open unit disk already for all integers above one. -/
theorem norm_reciprocal_lt_one {p : ℕ} (hp : 1 < p) : ‖(p : ℂ)⁻¹‖ < 1 := by
  rw [norm_inv, Complex.norm_natCast]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp)

/-- The conductor-one profile is constant, including at index zero. -/
theorem dirichlet_one (p k : ℕ) (a : ℝ) :
    dirichlet (1 : DirichletCharacter ℂ 1) p k a = phi (p : ℂ)⁻¹ k a := by
  unfold dirichlet twist phi
  refine tsum_congr fun n => ?_
  rw [Subsingleton.elim (n : ZMod 1) 1, map_one, one_mul]

/-- At order one the analytic polylogarithm is the negative principal logarithm. -/
theorem li_one (hz : ‖z‖ < 1) : li z 1 = -Complex.log (1 - z) := by
  simpa only [li, pow_one] using (Complex.hasSum_taylorSeries_neg_log' hz).tsum_eq

/-- Complete Lerch (2), the ordinary weight-one endpoint at every damping prime. -/
theorem dirichlet_one_log {p : ℕ} (hp : 1 < p) :
    dirichlet (1 : DirichletCharacter ℂ 1) p 1 1 =
      (p : ℂ) * Real.log ((p : ℝ) / (p - 1)) := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have h0 : (0 : ℝ) < p := by linarith
  have hc : (p : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have he : (p : ℝ) / (p - 1) = (1 - (p : ℝ)⁻¹)⁻¹ := by
    rw [show 1 - (p : ℝ)⁻¹ = ((p : ℝ) - 1) / p by field_simp, inv_div]
  rw [dirichlet_one, he, Real.log_inv, Complex.ofReal_neg,
    Complex.ofReal_log (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ hp').le),
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_inv, Complex.ofReal_natCast,
    ← li_one (norm_reciprocal_lt_one hp), li_eq_mul_phi, mul_inv_cancel_left₀ hc]

/-- Decomposition into arithmetic progressions, with each residue in its least representative. -/
theorem tsum_residues (N : ℕ) [NeZero N] {f : ℕ → ℂ} (hf : Summable f) :
    ∑' n, f n = ∑ j : ZMod N, ∑' m : ℕ, f (m * N + j.val) := by
  let e := (Equiv.prodComm (Fin N) ℕ).trans (Nat.divModEquiv N).symm
  have hs : Summable (fun x => f (e x)) := e.summable_iff.mpr hf
  rw [← e.tsum_eq f, hs.tsum_prod, tsum_fintype]
  refine Fintype.sum_equiv (finEquiv N).toEquiv _ _ fun j => ?_
  have hv : ((finEquiv N) j).val = j.val := by
    cases N with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ _ => rfl
  change (∑' m : ℕ, f (m * N + j.val)) = ∑' m : ℕ, f (m * N + ((finEquiv N) j).val)
  rw [hv]

/-- The unscaled values in a residue block. -/
def grid (N : ℕ) (z : ℂ) (k : ℕ) (a : ℝ) (j : ZMod N) : ℂ :=
  phi (z ^ N) k (((j.val : ℝ) + a) / N)

/-- The residue coordinate after including the diagonal factors of Shift windows (4). -/
def residue (N : ℕ) (z : ℂ) (k : ℕ) (a : ℝ) (j : ZMod N) : ℂ :=
  (z ^ j.val / (N : ℂ) ^ k) * grid N z k a j

/-- Shift windows (4) for every periodic profile. The factor at residue zero is retained. -/
theorem twist_eq_sum_residue (c : ZMod N → ℂ) (hz : ‖z‖ < 1) (k : ℕ) (ha : 0 < a) :
    twist c z k a = ∑ j : ZMod N, c j * residue N z k a j := by
  rw [twist, tsum_residues N (summable_twist c hz k ha)]
  refine sum_congr rfl fun j _ => ?_
  rw [residue, grid, phi, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  have hN : (N : ℂ) ≠ 0 := NeZero.ne _
  have he : (m : ℂ) * N + j.val + a =
      N * ((m : ℂ) + ((j.val : ℂ) + a) / N) := by
    field_simp
    ring
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
    ZMod.natCast_zmod_val, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_natCast]
  rw [he, mul_pow, pow_add, Nat.mul_comm m N, pow_mul, mul_comm ((z ^ N) ^ m)]
  rw [div_mul_div_comm]

omit [NeZero N] in
/-- Pulling a profile up to a multiple period preserves all coefficients, even on nonunits. -/
theorem twist_lift {d : ℕ} (hd : d ∣ N) (c : ZMod d → ℂ) (z : ℂ) (k : ℕ) (a : ℝ) :
    twist (c ∘ ZMod.castHom hd (ZMod d)) z k a = twist c z k a := by
  unfold twist
  simp only [Function.comp_apply, map_natCast]

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
