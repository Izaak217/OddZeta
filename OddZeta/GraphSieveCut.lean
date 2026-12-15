module

import Batteries.Tactic.Lint
public import OddZeta.WitnessCount
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.GraphSieveCut · v0.3.1

Choose the truncation length from the volume of the anisotropic box.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Finset


open Asym Curve Witness Filter
open scoped Topology

variable {ι : Type} [Fintype ι] {X D L : ℕ} {P : ι → ℕ} {S : Finset Nat.Primes}
    {h α β : ι → ℝ} {u : ℕ → ι → ℝ} {V a : ℝ}

/-- Either the index or a single phase axis gives a useful upper
bound for the volume. -/
theorem volume_limits (X : ℕ) (hD : sPart S D = D)
    (hP : ∀ i, sPart S (P i) = P i) (hh : ∀ i, 0 < h i ∧ h i ≤ 1/2) :
    0 ≤ volume X D P h ∧ volume X D P h ≤ X ∧ ∀ i, volume X D P h ≤ 2*(X:ℝ)*h i := by
  classical
  have h₁ : (X:ℝ)/D ≤ X :=
    div_le_self (by positivity) (by exact_mod_cast (hD ▸ sPart_pos S D : 1 ≤ D))
  have hp (i : ι) : (1:ℝ) ≤ P i := by
    exact_mod_cast (hP i ▸ sPart_pos S (P i) : 1 ≤ P i)
  have h₂ (i : ι) : 0 ≤ 2*h i/P i := by have := (hh i).1; positivity
  have h₃ (i : ι) : 2*h i/P i ≤ 2*h i :=
    div_le_self (by have := (hh i).1; positivity) (hp i)
  have h₄ (i : ι) : 2*h i/P i ≤ 1 := (h₃ i).trans (by linarith [(hh i).2])
  unfold volume
  refine ⟨mul_nonneg (by positivity) (prod_nonneg fun i _ => h₂ i),?_,fun i => ?_⟩
  · exact (mul_le_of_le_one_right (by positivity)
      (prod_le_one₀ (fun i _ => h₂ i) (fun i _ => h₄ i))).trans h₁
  · have h₅ : (∏ j, 2*h j/P j) ≤ 2*h i/P i := by
      simpa only [prod_singleton] using prod_le_prod_of_subset_of_le_one₀
        (subset_univ ({i} : Finset ι)) (fun j _ => h₂ j) (fun j _ _ => h₄ j)
    exact (mul_le_mul h₁ (h₅.trans (h₃ i)) (prod_nonneg fun j _ => h₂ j)
      (by positivity)).trans_eq (by ring)

/-- The cutoff is chosen just small enough for the contracted
congruence counts to be nonempty. -/
theorem choose_length {r : ℕ} (hr : 2 ≤ r) (hx : 1 ≤ (X:ℝ)) (ha : 0 < a)
    (hv : (X:ℝ)^(2*a) ≤ V) (hV : V ≤ X) :
    ∃ L : ℕ, 0 < L ∧ L^2 ≤ X ∧ (L:ℝ)^r * (X:ℝ)^(2*a) ≤ V ∧
      V ≤ 2 * (L:ℝ) * (X:ℝ)^(2*a) * V^(1-1/(r:ℝ)) := by
  have hx' := zero_lt_one.trans_le hx
  have hr' : r ≠ 0 := by omega
  let Z := (X:ℝ)^(2*a)
  have hz : 1 ≤ Z := Real.one_le_rpow hx (by positivity)
  have hz' := zero_lt_one.trans_le hz
  have hv' := hz'.trans_le hv
  let t := (V/Z)^(1/(r:ℝ))
  have ht : 1 ≤ t := Real.one_le_rpow ((one_le_div hz').mpr hv) (by positivity)
  have he : t^r = V/Z := by
    unfold t
    rw [one_div,Real.rpow_inv_natCast_pow (by positivity) hr']
  let L := ⌊t⌋₊
  have hL : 0 < L := Nat.floor_pos.mpr ht
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  have h₁ : (L:ℝ)^r ≤ V/Z := by
    rw [← he]
    exact pow_le_pow_left₀ (by positivity) (Nat.floor_le (zero_le_one.trans ht)) _
  have h₂ : (L:ℝ)^2 ≤ X := (pow_le_pow_right₀ hL' hr).trans (h₁.trans
    ((div_le_self hv'.le hz).trans hV))
  refine ⟨L,hL,by exact_mod_cast h₂,(le_div_iff₀ hz').mp h₁,?_⟩
  have h₃ : t ≤ 2*(L:ℝ) := by
    have h : t < (L:ℝ)+1 := Nat.lt_floor_add_one t
    linarith
  have h₄ : V^(1/(r:ℝ)) ≤ 2*(L:ℝ)*Z := by
    have ht' : V^(1/(r:ℝ)) = t * Z^(1/(r:ℝ)) := by
      unfold t
      rw [← Real.mul_rpow (by positivity) hz'.le,div_mul_cancel₀ _ hz'.ne']
    rw [ht']
    have h₅ : Z^(1/(r:ℝ)) ≤ Z := by
      have h : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
      exact (Real.rpow_le_rpow_of_exponent_le hz ((div_le_one
        (zero_lt_one.trans_le h)).mpr h)).trans_eq (Real.rpow_one _)
    exact mul_le_mul h₃ h₅ (by positivity) (by positivity)
  have h₅ : V^(1/(r:ℝ)) * V^(1-1/(r:ℝ)) = V := by
    rw [← Real.rpow_add hv',show 1/(r:ℝ)+(1-1/(r:ℝ)) = 1 by ring,Real.rpow_one]
  exact h₅.symm.le.trans (mul_le_mul_of_nonneg_right h₄ (by positivity))

/-- Enough volume for the parity classes also absorbs the order-one
phase perturbations and the homogeneous packing error. -/
theorem size_margins {r : ℕ} (hr : 0 < r) (hx : 2 ≤ (X:ℝ)^a)
    (hL : 0 < L) (hv : (L:ℝ)^r * (X:ℝ)^(2*a) ≤ V) :
    2 * (X:ℝ)^a ≤ V / L := by
  have h₁ : (L:ℝ) ≤ (L:ℝ)^r := le_self_pow₀ (by exact_mod_cast hL) hr.ne'
  have he : (X:ℝ)^(2*a) = (X:ℝ)^a * (X:ℝ)^a := by
    rw [show 2*a = a*((2:ℕ):ℝ) by norm_num; ring,Real.rpow_mul_natCast (Nat.cast_nonneg _),sq]
  rw [he] at hv
  rw [le_div_iff₀ (by positivity : (0:ℝ) < L),mul_comm]
  exact (mul_le_mul h₁ (mul_le_mul_of_nonneg_right hx (by positivity)) (by positivity)
    (by positivity)).trans hv

omit [Fintype ι] in
/-- The coordinate margin from the total volume bound. -/
theorem perturb_small (hx : 0 < X) (hL : 0 < L)
    (hv : 2 * (X:ℝ)^a ≤ V/L) (hs : ∀ i, V ≤ 2*(X:ℝ)*h i)
    (hd : ∀ i, ∀ n : ℕ, X ≤ n → |α i*n+β i - u n i| ≤ (X:ℝ)^a/X) :
    ∀ n : ℕ, X ≤ n → ∀ i, |u n i - (α i*n+β i)| ≤ h i/L := by
  intro n hn i
  rw [abs_sub_comm]
  refine (hd i n hn).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [(le_div_iff₀ (by positivity : (0:ℝ) < L)).mp hv, hs i]

end OddZeta.GraphSieve
end

#lint+ docBlameThm
