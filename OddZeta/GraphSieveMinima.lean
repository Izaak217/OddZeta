module

import Batteries.Tactic.Lint
public import OddZeta.GraphSieveReal
public import OddZeta.WitnessBounds
public import OddZeta.PrimitiveLinear
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.GraphSieveMinima · v0.3.1

Both graph minima for arbitrary admissible real blocks, including the
homogeneous linear case.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Finset


open Asym Curve Approx Witness Filter
open scoped Topology

variable {ι : Type} [Fintype ι] {D : ℕ} {P : ι → ℕ} {S : Finset Nat.Primes}
    {h α β γ : ι → ℝ} {u : ℕ → ι → ℝ} {G : Finset (Option ι × Option ι)}

/-- Uniform two-sided bounds for both graph-restricted minima. The
lower bounds apply to the larger unsifted set. The same sifted row
attains both upper bounds. -/
def GraphMinima (G : Finset (Option ι × Option ι)) (S : Finset Nat.Primes)
    (u : ℕ → ι → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
    ∀ D : ℕ, sPart S D = D → ∀ P : ι → ℕ, (∀ i, sPart S (P i) = P i) →
      coprimeOn G D P → localMass D P ≤ X^(1-δ) →
      (∀ n : ℕ, HasParts S u X D P n →
        localMass D P/X * X^(-ε) < ∏ i, distZ (u n i) ∧
        ∃ i, (localMass D P/X)^(1/(Fintype.card ι:ℝ)) * X^(-ε) < distZ (u n i)) ∧
      ∃ n : ℕ, HasParts S u X D P n ∧
        coprimeOn G n (fun i => (round (u n i)).natAbs) ∧
        (∏ i, distZ (u n i)) ≤ localMass D P/X * X^ε ∧
        ∀ i, distZ (u n i) ≤ (localMass D P/X)^(1/(Fintype.card ι:ℝ)) * X^ε

variable [Nonempty ι]

/-- The graph theorem at exactly the scale needed for the two minima. -/
theorem real_power_volume {X : ℝ} (hx : 0 < X) (hD : sPart S D = D)
    (hP : ∀ i, sPart S (P i) = P i) (κ : ℝ) :
    realVolume X D P (fun _ => width (Fintype.card ι) (localMass D P) X κ/2) = X^κ := by
  have hp : 0 < ∏ i, (P i:ℝ) :=
    prod_pos fun i _ => Nat.cast_pos.mpr (hP i ▸ sPart_pos S _)
  have hd : 0 < (D:ℝ) := Nat.cast_pos.mpr (hD ▸ sPart_pos S _)
  unfold realVolume width localMass
  simp only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    prod_div_distrib, prod_const, card_univ, one_div]
  rw [Real.rpow_inv_natCast_pow (by positivity) Fintype.card_ne_zero]
  field_simp

/-- The graph restrictions affect the positive density, but neither
extremal exponent. -/
theorem RealCount.minima {ω : ℝ} (hg : RealCount G S u ω) (hw : 0 < ω)
    (hl : LocalProductLower S u) : GraphMinima G S u := by
  intro δ hδ ε hε
  let κ := min ε δ
  have hκ : 0 < κ := lt_min hε hδ
  obtain ⟨C,hC,hg'⟩ := hg (κ / ((Fintype.card ι:ℝ)+1) / 2) (by positivity)
  filter_upwards [eventually_ge_atTop (1:ℝ),hg',hl.minimum_lower hε,
    graph_margin hκ hw hC 0 (Fintype.card ι)] with X hx hX hbot hmargin
  intro D hD P hP hc hM
  have hx' := zero_lt_one.trans_le hx
  have hn := localMass_nonneg D P
  let w := width (Fintype.card ι) (localMass D P) X κ
  have hr : 0 < w ∧ w ≤ 1 := width_bounds (one_le_mass hD hP) hx (min_le_right _ _) hM
  have he := hX D hD P hP hc (fun _ => w/2)
    (fun _ => ⟨half_pos hr.1,by linarith [hr.2]⟩)
  unfold w at he
  rw [real_power_volume hx' hD hP] at he
  have hpos : 0 < ((realRows G S u X D P (fun _ => w/2)).card:ℝ) := by
    unfold w
    linarith only [hmargin,(abs_le.mp he).1]
  obtain ⟨n,hrow⟩ := card_pos.mp (Nat.cast_pos.mp hpos)
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := mem_realRows.mp hrow
  refine ⟨?_,n,⟨h₁,h₂,h₃,fun i => (h₄ i).2⟩,h₅,?_⟩
  · intro k hk
    have h := hbot D P k hk
    exact ⟨h,max_lower (fun _ => (distZ_bounds _).1) (div_nonneg hn hx'.le) hx hε h⟩
  · refine both_upper (fun _ => (distZ_bounds _).1) hn hx hε (min_le_left ε δ) ?_
    exact fun i => (h₄ i).1.le.trans (half_le_self hr.1.le)

variable [DecidableEq ι]

/-- The graph minima under the original second-order phase hypotheses. -/
theorem phase_minima (H : CoordinateSubspace) (S : Finset Nat.Primes)
    (h : ∀ i, PhaseData (fun n => u n i) (α i) (β i) (γ i))
    (hi : LinearIndependent ℚ (fun j : Option ι => j.elim 1 α))
    (hG : ∀ e ∈ G, e.1 ≠ e.2) : GraphMinima G S u :=
  (fixed_real H S (fun i => (h i).slope) hi (fun i => phase_affine_error (h i)) hG).minima
    (mul_pos (pow_pos (partDensity_pos S) _) (graphFactor_bounds hG S).1)
    (local_product_lower H (fun i n => u n i) h hi S)

/-- The graph minima in the linear case require no individual
transcendence hypothesis on the slopes. -/
theorem linear_minima (H : CoordinateSubspace) (S : Finset Nat.Primes)
    (hF : ∀ i, (α i:ℂ) ∈ curvePeriodField)
    (hi : LinearIndependent ℚ (fun j : Option ι => j.elim 1 α))
    (hG : ∀ e ∈ G, e.1 ≠ e.2) : GraphMinima G S (fun n i => α i*n) :=
  (fixed_real H S hF hi (u := fun n i => α i*n) (β := 0)
    (fun _ => by simpa using Err.zero 1) hG).minima
    (mul_pos (pow_pos (partDensity_pos S) _) (graphFactor_bounds hG S).1)
    (Primitive.homogeneous H S hF hi)

end OddZeta.GraphSieve
end

#lint+ docBlameThm
