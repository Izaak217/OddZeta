module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientCubicFinite
public import OddZeta.V3.QuotientLower
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientCubicGrid · v3.0.0

Return from the three-layer determinant calculation to the actual
grid and fixed multipliers. Unequal angular lengths and arithmetic
relations among the rational damping factors are allowed.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Obstruction.Cubic

open Polynomial Finset

open Filter

variable {ι : Type*} {S : Finset ι} {r d : ι → ℕ} {x : ι → ℚ}

/-- Separation of positive rational orbits at step one suffices for
separation between different orbits at every positive step. -/
theorem separate_all (hx : ∀ i ∈ S, 0 < x i) (hsep : Separated S r x 1)
    (h : ℕ) (hh : 0 < h) : Separated S r (fun i => (x i : ℂ)) h := by
  intro i hi j hj hne he
  apply hsep i hi j hj hne
  rw [pow_one,pow_one]
  apply (pow_left_inj₀ (pow_nonneg (hx j hj).le (r i))
    (pow_nonneg (hx i hi).le (r j)) hh.ne').mp
  rw [← pow_mul, ← pow_mul, Nat.mul_comm _ h, Nat.mul_comm _ h, pow_mul, pow_mul]
  change ((x j:ℂ)^h)^r i = ((x i:ℂ)^h)^r j at he
  exact_mod_cast he

/-- Finiteness of the three-layer short-extraction test on the original
grid with exactly the original slots and multiplicities. -/
theorem finite_grid (hne : S.Nonempty) (hr : ∀ i ∈ S, 0 < r i)
    (hd : ∀ i ∈ S, 0 < d i) (hx : ∀ i ∈ S, 0 < x i) (hx' : ∀ i ∈ S, x i < 1)
    (hsep : Separated S r x 1) (U T : ℂ[X]) :
    Set.Finite (successes S r d (fun i => (x i : ℂ)) 3 U T) := by
  obtain ⟨D,hD⟩ := source Complex.I_sq (by decide : 3 ≤ 3) U
  have hr' : 0 < ∑ i : Copies S d, r i.1.val := by
    obtain ⟨i,hi⟩ := hne
    have : Nonempty (Copies S d) := ⟨⟨⟨i,hi⟩,⟨0,hd i hi⟩⟩⟩
    exact sum_pos (fun j _ => hr _ j.1.property) univ_nonempty
  have hf := finite_selectors D (fun i : Copies S d => hx _ i.1.property)
    (fun i => hx' _ i.1.property) (r := fun i => r i.1.val) hr'
  apply (hf.image (fun p => (p.1 - 1,p.2))).subset
  rintro ⟨b,h⟩ ⟨ho,ht,w,c,hrow,hzero⟩
  refine ⟨(b+1,h),⟨ho,?_⟩,rfl⟩
  have hh : 0 < h := ho.pos
  have hc : ∀ i ∈ S, (x i:ℂ) ≠ 0 := fun i hi => by exact_mod_cast (hx i hi).ne'
  have hn : 0 < ∑ i ∈ S, r i * d i :=
    sum_pos (fun i hi => Nat.mul_pos (hr i hi) (hd i hi)) hne
  have hdiv := ht.divides hr hc hd hn hh (separate_all hx hsep h hh) w hzero
  have hmon : (gridWeights S r d (fun i => (x i:ℂ)) h).Monic := grid_monic hr d _
  obtain ⟨Q,hq,hw⟩ := row_factor hmon (s := 3) (by rw [grid_order hr]) w hdiv
  rw [← copies_filter] at hw
  exact hD _ b h w c hrow _ Q hq hw


end OddZeta.V3.Quotient.Obstruction.Cubic

#lint+ docBlameThm
