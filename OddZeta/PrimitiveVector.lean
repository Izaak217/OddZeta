module

import Batteries.Tactic.Lint
public import OddZeta.PrimitiveUniform
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PrimitiveVector · v0.3.1

Counting common-denominator approximations primitive as one vector.
The coefficients may be algebraic. Only linear independence with 1 is required.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Asym.Primitive

open Filter Finset Curve Approx
open scoped Topology

variable {ι : Type} [Fintype ι] {α : ι → ℝ} {S : Finset Nat.Primes}

/-- The counting formula of §8.2, with the main term and error uniform in
the supported parts and in the positive widths up to one half. -/
def PrimitiveDiscrepancy (S : Finset Nat.Primes) (α : ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop,
    ∀ D : ℕ, sPart S D = D → ∀ P : ι → ℕ, (∀ i, sPart S (P i) = P i) →
    JointlyPrimitive D P → ∀ h : ι → ℝ, (∀ i, 0 < h i ∧ h i ≤ 1/2) →
      |((primitiveRows S α X D P h).card:ℝ) -
        partDensity S ^ (Fintype.card ι + 1) * factor (Fintype.card ι) S * vol X D P h| ≤
        K * X^ε * (1 + vol X D P h ^ (↑(Fintype.card ι + 1) : ℝ)⁻¹)

/-- Theorem 8.2, the counting assertion. This also holds for one coordinate. -/
theorem count [Nonempty ι] (C : CoordinateSubspace) (S : Finset Nat.Primes)
    (hF : ∀ i, (α i : ℂ) ∈ curvePeriodField)
    (hi : LinearIndependent ℚ (fun j : Option ι => j.elim 1 α)) :
    PrimitiveDiscrepancy S α := by
  intro ε hε
  let η := min (ε/2) (1/4)
  have he : 0 < η := lt_min (by positivity) (by norm_num)
  have hd : 0 < Fintype.card ι := Fintype.card_pos
  have hs := homogeneous C S hF hi
  obtain ⟨K,hK,hb⟩ := boxes C S hF hi η he
  obtain ⟨Y,hY⟩ := eventually_atTop.mp hb
  refine ⟨K+1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ), nonzero_block hs, cutoff hs hi he,
    min_scale hd (min_le_right (ε/2) (1/4)) Y] with X hx hne hc hscale
  intro D hD P hP hdp h ht
  have hX := zero_lt_one.trans_le hx
  have hd' : 0 < D := hD ▸ sPart_pos S _
  have hp' (i) : 0 < P i := hP i ▸ sPart_pos S _
  let V := vol X D P h
  let t := V ^ (↑(Fintype.card ι + 1) : ℝ)⁻¹
  let G := ⌈t * X^η⌉₊
  have hv : 0 < V ∧ V ≤ X := vol_bounds hX hd' hp' ht
  have hpos : 0 < t := Real.rpow_pos_of_pos hv.1 _
  have hg : 0 < G := Nat.ceil_pos.mpr (by positivity)
  have hu : t ≤ (G:ℝ) := (le_mul_of_one_le_right hpos.le
    (Real.one_le_rpow hx he.le)).trans (Nat.le_ceil _)
  have hcut : ∀ n ∈ exactRows S (linRows α) X D P h, content α n ≤ G :=
    fun n hn => Nat.cast_le.mp ((hc D P h (fun i => (ht i).2) hdp n hn).le.trans (Nat.le_ceil _))
  let A := fun g : ℕ => ((exactRows S (linRows α) (X/g) D P (fun i => h i/g)).card : ℝ)
  have ha (g : ℕ) (hg' : g ∈ Icc 1 G) :
      |A g - partDensity S ^ (Fintype.card ι + 1) * (V/(g:ℝ)^(Fintype.card ι+1))| ≤ K*X^η := by
    have h1 : (1:ℝ) ≤ g := by exact_mod_cast (mem_Icc.mp hg').1
    have h2 : (0:ℝ) < g := one_pos.trans_le h1
    have hh (i) : 0 < h i / (g:ℝ) ∧ h i / (g:ℝ) ≤ 1/2 :=
      ⟨div_pos (ht i).1 h2, (div_le_self (ht i).1.le h1).trans (ht i).2⟩
    have hh' := hY _ (hscale V hv.1 hv.2 g hg') D hD P hP (fun i => h i/g) hh
    unfold V
    rw [← vol_div]
    exact hh'.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (div_pos hX h2).le (div_le_self hX.le h1) he.le) hK.le)
  rw [inversion hX (fun i => (ht i).2) hdp hne hcut]
  have hω := (pow_pos (partDensity_pos S) (Fintype.card ι + 1)).le
  have hω' := pow_le_one₀ (partDensity_pos S).le (density_le S) (n := Fintype.card ι + 1)
  exact (sum_estimate (S := S) (A := A) hd hg hω hω' hv.1 hu ha).trans
    (absorb_error hx hpos hK he (by linarith [show η ≤ ε/2 from min_le_left _ _]))

end OddZeta.Asym.Primitive
end

#lint+ docBlameThm
