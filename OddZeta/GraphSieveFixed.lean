module

import Batteries.Tactic.Lint
public import OddZeta.GraphSieveCombine
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.GraphSieveFixed · v0.3.1

The fixed-prime graph asymptotic with its exact coefficient and
its power-saving exponent. This argument uses finite translations
instead of a fundamental-cell partition.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Finset


open Asym Curve Witness Filter
open scoped Topology

/-- Combine the two volume ranges, using the unsifted estimate for
small volumes and the relative graph discrepancy otherwise. -/
theorem combine_error {N T ω f V X B C ε a b : ℝ}
    (hn : 0 ≤ N) (ht : N ≤ T) (hw : 0 < ω) (hf : 0 < f) (hf' : f ≤ 1)
    (hv : 0 ≤ V) (hx : 1 ≤ X) (hB : 0 < B) (hC : 0 < C)
    (ha : 0 < a) (he : 4*a ≤ ε)
    (h₀ : |T - ω*V| ≤ C*X^ε)
    (h₁ : X^(2*a) ≤ V → |N - f*T| ≤ B*X^(4*a)*V^b) :
    |N - (ω*f)*V| ≤ (B + ω + 2*C) * X^ε * (1 + V^b) := by
  have hx' := zero_lt_one.trans_le hx
  have ht' := hn.trans ht
  have hm : |N - f*T| ≤ B*X^ε*V^b + (ω+C)*X^ε := by
    rcases le_total (X^(2*a)) V with hr | hr
    · refine (h₁ hr).trans ?_
      exact le_add_of_le_of_nonneg
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hx he) hB.le) (by positivity)) (by positivity)
    · have hu : V ≤ X^ε :=
        hr.trans (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
      have h' : |N - f*T| ≤ T := by
        refine abs_le.mpr ⟨?_,?_⟩
        · linarith only [hn,mul_le_of_le_one_left ht' hf']
        · linarith only [ht,mul_nonneg hf.le ht']
      exact h'.trans (le_add_of_nonneg_of_le (by positivity)
        (by linarith only [(abs_le.mp h₀).2,mul_le_mul_of_nonneg_left hu hw.le]))
  have hs : |f*T - (ω*f)*V| ≤ C*X^ε := by
    rw [show f*T - (ω*f)*V = f*(T-ω*V) by ring,abs_mul,abs_of_pos hf]
    exact (mul_le_of_le_one_left (abs_nonneg _) hf').trans h₀
  refine ((abs_sub_le N (f*T) (ω*f*V)).trans (add_le_add hm hs)).trans ?_
  linarith only [show 0 ≤ B*X^ε by positivity,show 0 ≤ (ω+2*C)*X^ε*V^b by positivity]

variable {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {α β : ι → ℝ} {u : ℕ → ι → ℝ} {G : Finset (Option ι × Option ι)}

/-- Theorem 8.3 for a fixed finite prime set, on the natural dyadic
blocks of the deterministic selection theorem. The leading coefficient
retains the exact Euler product from the graph. The phases only require
an order-one affine error. -/
theorem fixed (H : CoordinateSubspace) (S : Finset Nat.Primes)
    (hF : ∀ i, (α i:ℂ) ∈ curvePeriodField)
    (hi : LinearIndependent ℚ (fun j : Option ι => j.elim 1 α))
    (hu : ∀ i, Err 1 (fun n => u n i - (α i*n + β i)))
    (hG : ∀ e ∈ G, e.1 ≠ e.2) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ D : ℕ, sPart S D = D → ∀ P : ι → ℕ, (∀ i, sPart S (P i) = P i) →
      coprimeOn G D P → ∀ h : ι → ℝ, (∀ i, 0 < h i ∧ h i ≤ 1/2) →
      |((graphRows G S u X D P h).card:ℝ) -
        (partDensity S ^ (Fintype.card ι + 1) * graphFactor G S) * volume X D P h| ≤
        C * (X:ℝ)^ε * (1 + (volume X D P h)^(1 - 1/((Fintype.card ι:ℝ)+1))) := by
  intro ε hε
  let a := min (ε/4) 1
  have ha : 0 < a := lt_min (by positivity) one_pos
  have ha' : a ≤ 1 := min_le_right _ _
  have hε' : 4*a ≤ ε := by linarith only [show a ≤ ε/4 from min_le_left _ _]
  let ω := partDensity S ^ (Fintype.card ι + 1)
  have hw : 0 < ω := pow_pos (partDensity_pos S) _
  obtain ⟨hf,hf'⟩ := graphFactor_bounds hG S
  obtain ⟨B,hB,h₁⟩ := large_fixed H S hF hi hu hG ha ha'
  obtain ⟨C,hC,h₀⟩ := exact_discrepancy H S hF hi u hu ε hε
  refine ⟨B+ω+2*C,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ), h₁, tendsto_natCast_atTop_atTop.eventually h₀]
    with X hx hg ht
  intro D hD P hP hc h hh
  have hs : (graphRows G S u X D P h).card ≤ (exactRows S u X D P h).card := by
    classical
    exact card_le_card (filter_subset _ _)
  exact combine_error (Nat.cast_nonneg _) (Nat.cast_le.mpr hs) hw hf hf'
    (volume_limits X hD hP hh).1 (by exact_mod_cast hx) hB hC ha hε'
    (ht D hD P hP h hh) (hg D hD P hP hc h hh)

/-- Direct discharge of the graph-count input for the common-row theorem. -/
theorem graph_count (H : CoordinateSubspace) (S : Finset Nat.Primes)
    (hF : ∀ i, (α i:ℂ) ∈ curvePeriodField)
    (hi : LinearIndependent ℚ (fun j : Option ι => j.elim 1 α))
    (hu : ∀ i, Err 1 (fun n => u n i - (α i*n + β i)))
    (hG : ∀ e ∈ G, e.1 ≠ e.2) : GraphCount G S u :=
  ⟨_,mul_pos (pow_pos (partDensity_pos S) _) (graphFactor_bounds hG S).1,
    fixed H S hF hi hu hG⟩

/-- In particular the same coefficient and estimate apply to the
homogeneous linear family under only slope membership, independence
and the coordinate-subspace input. -/
theorem linear_count (H : CoordinateSubspace) (S : Finset Nat.Primes)
    (hF : ∀ i, (α i:ℂ) ∈ curvePeriodField)
    (hi : LinearIndependent ℚ (fun j : Option ι => j.elim 1 α))
    (hG : ∀ e ∈ G, e.1 ≠ e.2) : GraphCount G S (fun n i => α i*n) :=
  graph_count H S hF hi (β := 0) (fun _ => by simpa using Err.zero 1) hG

end OddZeta.GraphSieve
end

#lint+ docBlameThm
