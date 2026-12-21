module

import Batteries.Tactic.Lint
public import OddZeta.GraphSieveMinima
public import OddZeta.RaysTypedGrid
public import OddZeta.V3.OrdinaryMixMain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixCount · v3.0.0

Full graph counts for the mixed family and a quantitative abundance
lemma for the selection step. The latter keeps half the main term in
addition to any fixed multiple of the logarithmic exclusion bound.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

open Asym.Ray GraphSieve

/-- Every initial phase has the affine error required by both counting theorems. -/
theorem initial_affine_error (a : Coordinate) :
    Err 1 (fun n => phase a n 0 - (alpha a*n + beta a)) := by
  rcases a with ⟨p,k⟩|x
  · exact phase_affine_error (initial_phase (prev_pos p) k.property)
  apply (Err.zero 1).eq
  intro n _
  simp [phase,alpha,beta,mul_comm]

variable {ι : Type} [Fintype ι] [Nonempty ι]
    {G : Finset (Option ι × Option ι)} {S : Finset Nat.Primes}
    {l : ι → Coordinate} {u : ℕ → ι → ℝ} {a κ δ ω : ℝ}

/-- The full fixed-prime discrepancy, with its actual Euler coefficient,
uniform in the local parts and the individual radii. -/
theorem fixed_count [DecidableEq ι] (C : CoordinateSubspace) (hL : Periods l) (hi : InitialLI l)
    (S : Finset Nat.Primes) (hG : ∀ e ∈ G, e.1 ≠ e.2) :
    RealCount G S (fun n i => values l n i 0)
      (partDensity S ^ (Fintype.card ι + 1) * graphFactor G S) := by
  classical
  exact fixed_real C S hL.mem hi (β := fun i => beta (l i))
    (fun i => initial_affine_error (l i)) hG

/-- The varying-prime alternative needs only a finite-type bound on
the slopes. In particular, this route is independent of the subspace input. -/
theorem typed_count [DecidableEq ι] (hf : FiniteType (fun i => alpha (l i)) a)
    (ha : 1 ≤ a) (hG : ∀ e ∈ G, e.1 ≠ e.2) :
    TypedCount G (fun n i => values l n i 0) a :=
  hf.count ha (β := fun i => beta (l i)) (fun i => initial_affine_error (l i)) hG

/-- Keep a positive fraction of the main term after paying any prescribed
multiple of any fixed power of the logarithm. This applies directly at real endpoints. -/
theorem main_margin (hg : RealCount G S u ω) (hw : 0 < ω)
    (hκ : 0 < κ) (hk : κ ≤ δ) (K : ℝ) (m : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ D : ℕ, sPart S D = D →
      ∀ P : ι → ℕ, (∀ i, sPart S (P i) = P i) → coprimeOn G D P →
        localMass D P ≤ X^(1-δ) →
          ω / 2 * X^κ + K * (Real.log X)^m <
            ((realRows G S u X D P
              (fun _ => width (Fintype.card ι) (localMass D P) X κ/2)).card:ℝ) := by
  obtain ⟨C,hC,hg'⟩ := hg (κ / ((Fintype.card ι:ℝ)+1) / 2) (by positivity)
  have hl := (isLittleO_log_rpow_rpow_atTop (m:ℝ) hκ).const_mul_left K
  filter_upwards [eventually_ge_atTop (1:ℝ),hg',hl.def (by positivity : 0 < ω/4),
    graph_margin hκ (show 0 < ω/4 by positivity) hC 0 (Fintype.card ι)]
    with X hx hX hlog hmargin
  intro D hD P hP hc hM
  have hx' := zero_lt_one.trans_le hx
  simp only [Real.rpow_natCast,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hx'.le κ)] at hlog
  have hb := width_bounds (d := Fintype.card ι) (one_le_mass hD hP) hx hk hM
  have he := hX D hD P hP hc
    (fun _ => width (Fintype.card ι) (localMass D P) X κ/2)
    (fun _ => ⟨half_pos hb.1,by linarith only [hb.2]⟩)
  rw [real_power_volume hx' hD hP] at he
  linarith only [hmargin,(abs_le.mp he).1,(le_abs_self _).trans hlog]

/-- The literal radii used for the selection argument. -/
def radius (d : ℕ) (M X ν : ℝ) : ℝ := (M / X)^(1/(d:ℝ)) * X^ν / 2

/-- Convert the volume parameter into the exponent of the coordinate radius. -/
theorem radius_eq {X ν M : ℝ} {d : ℕ} (hd : 0 < d) (hx : 0 < X) (hm : 0 ≤ M) :
    radius d M X ν = width d M X ((d:ℝ)*ν)/2 := by
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  rw [radius,width,Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hx.le,show (d:ℝ)*ν*(1/(d:ℝ))=ν by field_simp]

/-- The count before the denominator-height tests. The same constant is
valid for all compatible local data with the indicated mass bound. -/
theorem candidate_count [DecidableEq ι] (C : CoordinateSubspace) (hL : Periods l) (hi : InitialLI l)
    (S : Finset Nat.Primes) (hG : ∀ e ∈ G, e.1 ≠ e.2)
    {ν : ℝ} (hv : 0 < (Fintype.card ι:ℝ)*ν) (hk : (Fintype.card ι:ℝ)*ν ≤ δ) (K : ℝ) (m : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ D : ℕ, sPart S D = D →
      ∀ P : ι → ℕ, (∀ i, sPart S (P i) = P i) → coprimeOn G D P →
        localMass D P ≤ X^(1-δ) →
          (partDensity S ^ (Fintype.card ι + 1) * graphFactor G S) / 2 *
            X^((Fintype.card ι:ℝ)*ν) + K * (Real.log X)^m <
              ((realRows G S (fun n i => values l n i 0) X D P
                (fun _ => radius (Fintype.card ι) (localMass D P) X ν)).card:ℝ) := by
  have hw := mul_pos (pow_pos (partDensity_pos S) (Fintype.card ι + 1))
    (graphFactor_bounds hG S).1
  filter_upwards [eventually_gt_atTop (0:ℝ),
    main_margin (fixed_count C hL hi S hG) hw hv hk K m] with X hx hX
  intro D hD P hP hc hM
  simp only [radius_eq Fintype.card_pos hx (localMass_nonneg D P)]
  exact hX D hD P hP hc hM

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
