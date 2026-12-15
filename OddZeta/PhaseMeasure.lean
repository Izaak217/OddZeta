module

import Batteries.Tactic.Lint
public import OddZeta.RaysTypedGrid
public import OddZeta.PhaseJet
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseMeasure · v0.3.1

Power windows in the order and the fixed-degree input at log 2.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Search.Phase

open Filter Finset Real Asym Asym.Ray
open scoped Topology


/-- A fixed-degree height estimate absorbs any fixed number of powers
of the short scale Z as the lower endpoint X = Z^M moves out. -/
theorem exclude_forms (h : LogTwoMeasure) {ι : Type} [Fintype ι] {g : ι → ℕ} {q : ι → ℚ}
    (hg : Function.Injective g) (hq : ∀ i, q i ≠ 0) (A B : ℕ) :
    ∀ᶠ M : ℕ in atTop, ∀ᶠ Z : ℝ in atTop, ∀ b : ι → ℤ,
      (∀ i, |(b i:ℝ)| ≤ Z^A) →
      |∑ i, (b i:ℝ) * ((q i:ℝ) * (Real.log 2)^(g i))| ≤ Z^B / Z^M → b = 0 := by
  obtain ⟨a,_,C,hC,hf⟩ := GraphSieve.log_power_forms h hg hq
  obtain ⟨a',ha⟩ := exists_nat_gt a
  filter_upwards [eventually_ge_atTop (A*a'+B+1)] with M hm
  filter_upwards [eventually_gt_atTop C,eventually_ge_atTop (1:ℝ)] with Z hz h1
  have hp : 0 < Z := hC.trans hz
  intro b hb he
  by_contra hn
  have hH := one_le_pow₀ h1 (n := A)
  have hu := hf b hn _ hH hb
  have hv : (Z^A)^a ≤ (Z^A)^a' :=
    (Real.rpow_le_rpow_of_exponent_le hH ha.le).trans_eq (Real.rpow_natCast _ _)
  apply (lt_irrefl (1:ℝ))
  refine lt_of_le_of_lt (hu.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hv hC.le) he (abs_nonneg _) (by positivity))) ?_
  rw [←mul_div_assoc,div_lt_iff₀ (by positivity),one_mul,←pow_mul]
  calc
    _ = C * Z^(A*a'+B) := by ring
    _ < Z * Z^(A*a'+B) := mul_lt_mul_of_pos_right hz (by positivity)
    _ = Z^(A*a'+B+1) := by ring
    _ ≤ Z^M := pow_le_pow_right₀ h1 hm

/-- No nontrivial quadratic in the order-seven slope can satisfy the two
bounds forced by the five evaluation rows. -/
theorem exclude_quadratic (h : LogTwoMeasure) :
    ∀ᶠ M : ℕ in atTop, ∀ᶠ Z : ℝ in atTop, ∀ a b c : ℤ,
      |(a:ℝ)| ≤ Z^16 → |(b:ℝ)| ≤ Z^16 → |(c:ℝ)| ≤ Z^16 →
      |(a:ℝ) + Ray.slope 1 4 * b + Ray.slope 1 4 ^ 2 * c| ≤ Z^14/(Z^M)^2 →
      a = 0 ∧ b = 0 ∧ c = 0 := by
  let g : Fin 3 → ℕ := ![0,4,8]
  let q : Fin 3 → ℚ := ![1,128/225,(128/225)^2]
  have hg : Function.Injective g := by decide
  have hq : ∀ i, q i ≠ 0 := by intro i; fin_cases i <;> norm_num [q]
  filter_upwards [exclude_forms h hg hq 16 14] with M hm
  filter_upwards [hm,eventually_ge_atTop (1:ℝ)] with Z hz h1
  intro a b c ha hb hc he
  have hp : 0 < Z := by linarith
  have hu : ∀ i : Fin 3, |(![a,b,c] i:ℝ)| ≤ Z^16 := by
    intro i
    fin_cases i <;> first | exact ha | exact hb | exact hc
  have h0 := hz ![a,b,c] hu
  have eq : (∑ i, (![a,b,c] i:ℝ) * ((q i:ℝ) * Real.log 2 ^ g i)) =
      (a:ℝ) + Ray.slope 1 4 * b + Ray.slope 1 4 ^ 2 * c := by
    rw [slope_one,kappa_seven]
    norm_num [q,g,Fin.sum_univ_succ]
    ring
  have hh : ![a,b,c] = (0 : Fin 3 → ℤ) := h0 (by
    rw [eq]
    exact he.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (le_self_pow₀ (one_le_pow₀ h1) (by decide))))
  exact ⟨congrFun hh 0,congrFun hh 1,congrFun hh 2⟩

end OddZeta.Search.Phase
end

#lint+ docBlameThm
