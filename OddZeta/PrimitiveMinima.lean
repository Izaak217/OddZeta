module

import Batteries.Tactic.Lint
public import OddZeta.PrimitiveVector
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PrimitiveMinima · v0.3.1

The two minima in §8.2 are attained up to the stated exponent on one and
the same primitive vector. This also gives the simultaneous part of §9.3.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Asym.Primitive

open Filter Finset Curve Approx
open scoped Topology

variable {ι : Type} [Fintype ι] [Nonempty ι] {α : ι → ℝ} {S : Finset Nat.Primes}

/-- Choose a box of volume X^κ on which the main term beats the full inversion error. -/
theorem minimum_upper (hd : PrimitiveDiscrepancy S α) (hdim : 2 ≤ Fintype.card ι) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ D : ℕ, sPart S D = D →
      ∀ P : ι → ℕ, (∀ i, sPart S (P i) = P i) →
      JointlyPrimitive D P → ((D:ℝ) * ∏ i, (P i:ℝ)) ≤ X^(1-δ) →
      ∃ n : ℕ, content α n = 1 ∧ X ≤ n ∧ (n:ℝ) < 2*X ∧ sPart S n = D ∧
        ∀ i, distZ (linRows α n i) ≤ (((D:ℝ) * ∏ j, (P j:ℝ))/X * X^ε)^(1/(Fintype.card ι:ℝ)) ∧
          sPart S (round (linRows α n i)).natAbs = P i := by
  let κ := min ε δ
  have hk : 0 < κ := lt_min hε hδ
  let ω := partDensity S ^ (Fintype.card ι + 1) * factor (Fintype.card ι) S
  have hw : 0 < ω := mul_pos (pow_pos (partDensity_pos S) _)
    ((by norm_num : (0:ℝ) < 1/2).trans_le (half_le hdim S))
  obtain ⟨C,hC,he⟩ := hd (κ/4) (by positivity)
  filter_upwards [he,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by positivity : 0 < κ/4)).eventually (eventually_gt_atTop (2*C/ω))]
    with X hX hx hc
  intro D hD P hP hprim hM
  have hx' := zero_lt_one.trans_le hx
  have hp : 0 < ∏ i, (P i:ℝ) :=
    prod_pos fun i _ => Nat.cast_pos.mpr (hP i ▸ sPart_pos S _)
  have hd' : 0 < (D:ℝ) := Nat.cast_pos.mpr (hD ▸ sPart_pos S _)
  let M := (D:ℝ) * ∏ i, (P i:ℝ)
  have hm : 0 < M := mul_pos hd' hp
  have hbase : M/X * X^κ ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hx']
    calc
      _ ≤ X^(1-δ) * X^δ := mul_le_mul hM (Real.rpow_le_rpow_of_exponent_le hx
        (min_le_right _ _)) (by positivity) (by positivity)
      _ = X := by rw [← Real.rpow_add hx',sub_add_cancel,Real.rpow_one]
  let t := (M/X * X^κ)^(1/(Fintype.card ι:ℝ))
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := Real.rpow_le_one (by positivity) hbase (by positivity)
  have hv : X/D * (∏ i, 2*(t/2)/P i) = X^κ := by
    have ht'' : t^Fintype.card ι = M/X * X^κ := by
      unfold t
      rw [one_div, Real.rpow_inv_natCast_pow (by positivity) Fintype.card_ne_zero]
    rw [prod_div_distrib, prod_const, card_univ, show 2*(t/2) = t by ring, ht'']
    unfold M
    field_simp
  have hs := hX D hD P hP hprim (fun _ => t/2) (fun _ => ⟨by positivity, by linarith⟩)
  unfold vol at hs
  rw [hv] at hs
  have hpow : (X^κ) ^ (↑(Fintype.card ι + 1) : ℝ)⁻¹ ≤ X^(κ/2) := by
    rw [← Real.rpow_mul hx'.le]
    refine Real.rpow_le_rpow_of_exponent_le hx ?_
    rw [← one_div, ← mul_one_div κ]
    gcongr
    exact_mod_cast (by omega : 2 ≤ Fintype.card ι + 1)
  have hl : C*X^(κ/4) * (1 + (X^κ) ^ (↑(Fintype.card ι + 1) : ℝ)⁻¹) < ω * X^κ := by
    calc
      _ ≤ C*X^(κ/4) * (2*X^(κ/2)) := mul_le_mul_of_nonneg_left
        (by linarith [Real.one_le_rpow hx (show 0 ≤ κ/2 by positivity)]) (by positivity)
      _ = 2*C*(X^(κ/4)*X^(κ/2)) := by ring
      _ < (X^(κ/4)*ω)*(X^(κ/4)*X^(κ/2)) :=
        mul_lt_mul_of_pos_right ((div_lt_iff₀ hw).mp hc) (by positivity)
      _ = _ := by
        rw [mul_comm _ ω, mul_assoc, ← Real.rpow_add hx', ← Real.rpow_add hx',
          show κ/4 + (κ/4+κ/2) = κ by ring]
  have hc' : 0 < ((primitiveRows S α X D P (fun _ => t/2)).card:ℝ) := by
    unfold ω at hl
    linarith only [hl, (abs_le.mp hs).1]
  obtain ⟨n,hn⟩ := card_pos.mp (Nat.cast_pos.mp hc')
  obtain ⟨hn',hc₀⟩ := mem_filter.mp hn
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_exactRows.mp hn'
  refine ⟨n,hc₀,h₁,h₂,h₃,fun i => ⟨?_,(h₄ i).2⟩⟩
  have hi : distZ (linRows α n i) ≤ t := (h₄ i).1.le.trans (by linarith)
  exact hi.trans (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hx (min_le_left _ _)) (by positivity)) (by positivity))

/-- Uniform simultaneous minima with a primitive vector and exact local parts.
The lower estimate in fact holds on all the rows with the given parts. -/
def PrimitiveMinima (S : Finset Nat.Primes) (α : ι → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
    ∀ D : ℕ, sPart S D = D → ∀ P : ι → ℕ, (∀ i, sPart S (P i) = P i) →
      JointlyPrimitive D P → localMass D P ≤ X^(1-δ) →
    (∀ n : ℕ, HasParts S (linRows α) X D P n →
      localMass D P/X * X^(-ε) < (∏ i, distZ (linRows α n i)) ∧
      ∃ i, (localMass D P/X)^(1/(Fintype.card ι:ℝ)) * X^(-ε) ≤ distZ (linRows α n i)) ∧
    (∃ n : ℕ, content α n = 1 ∧ HasParts S (linRows α) X D P n ∧
      (∏ i, distZ (linRows α n i)) ≤ localMass D P/X * X^ε ∧
      ∀ i, distZ (linRows α n i) ≤ (localMass D P/X)^(1/(Fintype.card ι:ℝ)) * X^ε)

/-- The two primitive minima of Theorem 8.2. -/
theorem minima (C : CoordinateSubspace) (S : Finset Nat.Primes)
    (hdim : 2 ≤ Fintype.card ι) (hF : ∀ i, (α i : ℂ) ∈ curvePeriodField)
    (hi : LinearIndependent ℚ (fun j : Option ι => j.elim 1 α)) :
    PrimitiveMinima S α := by
  have hp := homogeneous C S hF hi
  have hd := count C S hF hi
  intro δ hδ ε he
  filter_upwards [eventually_ge_atTop (1:ℝ),hp.minimum_lower he,minimum_upper hd hdim hδ he]
    with X hx hl hu
  intro D hD P hP hprim hm
  have hx' := zero_lt_one.trans_le hx
  have hA := div_nonneg (localMass_nonneg D P) hx'.le
  have ht := dim_root (Fintype.card_ne_zero (α := ι)) hA hx he
  obtain ⟨n,hc₀,h₁,h₂,h₃,h₄⟩ := hu D hD P hP hprim hm
  have hn (i : ι) : distZ (linRows α n i) ≤ (localMass D P/X * X^ε)^(1/(Fintype.card ι:ℝ)) :=
    (h₄ i).1
  refine ⟨?_,n,hc₀,⟨h₁,h₂,h₃,fun i => (h₄ i).2⟩,?_,fun i => (hn i).trans ht.1⟩
  · intro m h
    have hm' := hl D P m h
    refine ⟨hm',?_⟩
    by_contra! hsmall
    have hc := prod_dist_le_pow (x := linRows α m) (fun i => (hsmall i).le)
    exact (not_lt_of_ge (hc.trans ht.2)) hm'
  · refine (prod_dist_le_pow (x := linRows α n) hn).trans_eq ?_
    rw [one_div, Real.rpow_inv_natCast_pow (by positivity) Fintype.card_ne_zero]

end OddZeta.Asym.Primitive
end

#lint+ docBlameThm
