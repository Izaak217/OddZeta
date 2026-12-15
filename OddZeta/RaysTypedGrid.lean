module

import Batteries.Tactic.Lint
public import OddZeta.RaysMonomial
public import OddZeta.RaysRelative
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysTypedGrid · v0.3.1

Reduction of the finite-type assertion for the diagonal grids
to a fixed-degree transcendence measure at log 2.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Filter Finset Curve Topology


open Asym Real


open Kernel

variable {ι : Type} [Fintype ι] {k : ι → ℕ} {q : ι → ℚ}

/-- One fixed polynomial height estimate controls every integer relation
among distinct powers of log 2 with fixed nonzero rational multipliers. -/
theorem log_power_forms (h : LogTwoMeasure) (hk : Function.Injective k)
    (hq : ∀ i, q i ≠ 0) :
    ∃ a : ℝ, 1 ≤ a ∧ ∃ c : ℝ, 0 < c ∧ ∀ b : ι → ℤ, b ≠ 0 → ∀ H : ℝ, 1 ≤ H →
      (∀ i, |(b i:ℝ)| ≤ H) →
      1 ≤ c * H^a * |∑ i, (b i:ℝ) * ((q i:ℝ) * (Real.log 2)^(k i))| := by
  obtain ⟨D,hD,m,hm,he⟩ := MonomialFamily.clear_multipliers hq
  obtain ⟨C,a,hC,ha,hb⟩ := h.uniform (univ.sup k)
  let M := 1 + ∑ i, |(m i:ℝ)|
  have hM : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  have hMp := zero_lt_one.trans_le hM
  refine ⟨a,ha,C*M^a*D,by positivity,?_⟩
  intro b hn H hH hb'
  have hp := hb _ (MonomialFamily.form_ne hk hm hn) (MonomialFamily.form_degree m b k)
    (M*H) (one_le_mul_of_one_le_of_one_le hM hH)
    (MonomialFamily.form_height (zero_le_one.trans hH) hb' m k)
  rw [MonomialFamily.form_eval he,abs_mul,abs_of_nonneg (Nat.cast_nonneg D : (0:ℝ) ≤ D),
    Real.mul_rpow hMp.le (zero_le_one.trans hH)] at hp
  exact hp.trans_eq (by ring)

/-- The additional constant coordinate uses the zeroth power, disjoint
from all strictly positive diagonal exponents. -/
theorem typed_slopes (h : LogTwoMeasure) (hk : Function.Injective k)
    (hp : ∀ i, 0 < k i) :
    ∃ a : ℝ, 1 ≤ a ∧ FiniteType (fun i => kappa (k i)) a := by
  let m := fun l : Option ι => l.elim 0 k
  let q := fun l : Option ι => l.elim (1:ℚ) (fun i => rationalSlope (k i))
  have hi : Function.Injective m := by
    rintro (_ | i) (_ | j) e
    · rfl
    · exact ((hp j).ne e).elim
    · exact ((hp i).ne' e).elim
    · exact congrArg some (hk e)
  have hq : ∀ i, q i ≠ 0 := by
    rintro (_ | i)
    · exact one_ne_zero
    · exact rationalSlope_ne _
  obtain ⟨a,ha,c,hc,he⟩ := log_power_forms h hi hq
  refine ⟨a,ha,c,hc,?_⟩
  intro b hn H hH hb
  simpa only [Fintype.sum_option,q,m,Option.elim_none,Option.elim_some,Rat.cast_one,
    pow_zero,mul_one,slope_eq] using he b hn H hH hb

variable [Nonempty ι] [DecidableEq ι]

/-- The exponent is chosen before the graph, widths, local primes, and
moduli. The only external estimate is the fixed-degree log 2 measure.
The phase is the actual signed grid phase of weight k+3. -/
theorem grid_typed_count (h : LogTwoMeasure) (hk : Function.Injective k)
    (hp : ∀ i, 0 < k i) :
    ∃ a : ℝ, 1 ≤ a ∧ ∀ G : Finset (Option ι × Option ι),
      (∀ e ∈ G, e.1 ≠ e.2) → TypedCount G (fun n i => gridPhase (k i) 0 n) a := by
  obtain ⟨a,ha,hf⟩ := typed_slopes h hk hp
  refine ⟨a,ha,fun _ hG => hf.count ha (β:=fun i => Asym.lambda (k i)) ?_ hG⟩
  intro i
  exact affine_error (u:=gridPhase (k i) 0) (phase_expansion (hp i))

/-- Equivalent statement indexed by the paper's literal orders, each at least four. -/
theorem grid_typed_orders (h : LogTwoMeasure) {s : ι → ℕ} (hs : Function.Injective s)
    (hp : ∀ i, 4 ≤ s i) :
    ∃ a : ℝ, 1 ≤ a ∧ ∀ G : Finset (Option ι × Option ι),
      (∀ e ∈ G, e.1 ≠ e.2) → TypedCount G (fun n i => gridPhase (s i-3) 0 n) a := by
  apply grid_typed_count (k:=fun i => s i-3) h
  · intro i j hij
    have := hp i
    have := hp j
    apply hs
    dsimp at hij
    omega
  · intro i
    have := hp i
    omega

end OddZeta.GraphSieve
end

#lint+ docBlameThm
