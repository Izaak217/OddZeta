module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientOrbit
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientGrid · v3.0.0

Exact universal filter order, including steps with collisions. The dimension here
is the interior dimension alone. It is independent of the subsequent recovery
problem involving the circle, the harmonic channel and the limiting periods.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient

open Polynomial Finset

variable {F ι : Type*} [Field F]

/-- Orbit lengths after sampling every h positions. -/
def lengths (r : ι → ℕ) (h : ℕ) (i : ι) : ℕ := r i / h.gcd (r i)

/-- Damping parameters of the shortened orbits. -/
def damping (r : ι → ℕ) (c : ι → F) (h : ℕ) (i : ι) : F :=
  c i ^ (h / h.gcd (r i))

/-- Backward weights of the compressed filter. -/
def compressed (S : Finset ι) (r d : ι → ℕ) (c : ι → F) (h : ℕ) : F[X] :=
  grid S (lengths r h) d (damping r c h)

/-- Separation of radii after the h-th power map, expressed over the base field. -/
def Separated (S : Finset ι) (r : ι → ℕ) (c : ι → F) (h : ℕ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (c j ^ h) ^ r i ≠ (c i ^ h) ^ r j

variable {S : Finset ι} {r d : ι → ℕ} {c : ι → F} {h : ℕ}

/-- A shortened positive orbit retains at least one node. -/
theorem lengths_pos (hr : ∀ i ∈ S, 0 < r i) (h : ℕ) :
    ∀ i ∈ S, 0 < lengths r h i := by
  intro i hi
  exact Nat.div_pos (Nat.le_of_dvd (hr i hi) (Nat.gcd_dvd_right h (r i)))
    (Nat.gcd_pos_of_pos_right h (hr i hi))

/-- Sampling cannot increase the number of nodes in an orbit. -/
theorem lengths_le (r : ι → ℕ) (h : ℕ) (i : ι) : lengths r h i ≤ r i :=
  Nat.div_le_self _ _

/-- The compressed filter agrees with the ordinary grid filter at every admissible step. -/
theorem compressed_eq (hcop : ∀ i ∈ S, h.Coprime (r i)) (d : ι → ℕ) (c : ι → F) :
    compressed S r d c h = gridWeights S r d c h := by
  unfold compressed gridWeights grid
  apply prod_congr rfl
  intro i hi
  simp only [lengths, damping, (hcop i hi).gcd_eq_one, Nat.div_one]

/-- Pairwise separation survives division of each length by its own gcd. -/
theorem compressed_separated (hs : Separated S r c h) {i j : ι}
    (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
    damping r c h j ^ lengths r h i ≠ damping r c h i ^ lengths r h j := by
  intro he
  have H := congrArg (fun a : F => a ^ (h.gcd (r i) * h.gcd (r j))) he
  apply hs i hi j hj hne
  have E (i j : ι) : (damping r c h j ^ lengths r h i) ^
      (h.gcd (r i) * h.gcd (r j)) = (c j ^ h) ^ r i := by
    unfold damping lengths
    rw [← pow_mul, ← pow_mul, ← pow_mul,
      show h / h.gcd (r j) * (r i / h.gcd (r i) * (h.gcd (r i) * h.gcd (r j))) =
        (h / h.gcd (r j) * h.gcd (r j)) * (r i / h.gcd (r i) * h.gcd (r i)) by ring,
      Nat.div_mul_cancel (Nat.gcd_dvd_left _ _), Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
  rw [← E i j, ← E j i, Nat.mul_comm (h.gcd (r j))]
  exact H

/-- With separated transformed radii, the compressed polynomial generates precisely
the ideal of universally annihilating backward weights. -/
theorem compressed_iff [CharZero F] (hr : ∀ i ∈ S, 0 < r i) (hc : ∀ i ∈ S, c i ≠ 0)
    (hh : 0 < h) (hs : Separated S r c h) (d : ι → ℕ) (P : F[X]) :
    grid S r d c ∣ P.comp (X ^ h) ↔ compressed S r d c h ∣ P := by
  constructor
  · intro hp
    unfold compressed grid
    apply Finset.prod_dvd_of_coprime
    · intro i hi j hj hne
      exact (orbit_coprime (compressed_separated hs hi hj hne)).pow
    · intro i hi
      exact (orbit_iff_gcd (hc i hi) hh (hr i hi) (d i) P).mp
        ((dvd_prod_of_mem (fun k => (X ^ r k - C (c k)) ^ d k) hi).trans hp)
  · intro hp
    have hm : (compressed S r d c h).comp (X ^ h) ∣ P.comp (X ^ h) :=
      map_dvd (compRingHom (X ^ h)) hp
    apply dvd_trans _ hm
    unfold compressed grid
    rw [Polynomial.prod_comp]
    apply prod_dvd_prod_of_dvd
    intro i hi
    exact (orbit_iff_gcd (hc i hi) hh (hr i hi) (d i) _).mpr dvd_rfl

/-- Exact least universal filter order for the interior columns, with arbitrary origin. -/
theorem minimum_order [CharZero F] (hr : ∀ i ∈ S, 0 < r i) (hc : ∀ i ∈ S, c i ≠ 0)
    (hd : 0 < ∑ i ∈ S, r i * d i) (hh : 0 < h) (hs : Separated S r c h) (b : ℕ) :
    IsLeast {m : ℕ | ∃ W : F[X], W ≠ 0 ∧ W.natDegree = m ∧
      ∀ P : F[X], window W (residual (grid S r d c) P) b h = 0}
        (∑ i ∈ S, lengths r h i * d i) := by
  have he (W : F[X]) :
      (∀ P : F[X], window W (residual (grid S r d c) P) b h = 0) ↔
        compressed S r d c h ∣ W :=
    (annihilator_iff (grid_monic hr d c) (grid_nonzero hr hc d)
      (by rwa [grid_degree hr]) W b h).trans (compressed_iff hr hc hh hs d W)
  have hdeg : (compressed S r d c h).natDegree = ∑ i ∈ S, lengths r h i * d i :=
    grid_degree (lengths_pos hr h) d _
  constructor
  · exact ⟨compressed S r d c h, (grid_monic (lengths_pos hr h) d _).ne_zero,
      hdeg, (he _).mpr dvd_rfl⟩
  · rintro _ ⟨W, hw, rfl, hW⟩
    rw [← hdeg]
    exact natDegree_le_of_dvd ((he W).mp hW) hw

/-- Every collision produces a strict order loss if all multiplicities are positive. -/
theorem order_loss (hr : ∀ i ∈ S, 0 < r i) (hd : ∀ i ∈ S, 0 < d i)
    {j : ι} (hj : j ∈ S) (hbad : ¬h.Coprime (r j)) :
    ∑ i ∈ S, lengths r h i * d i < ∑ i ∈ S, r i * d i := by
  refine sum_lt_sum (fun i _ => Nat.mul_le_mul_right _ (lengths_le r h i)) ?_
  refine ⟨j, hj, Nat.mul_lt_mul_of_pos_right ?_ (hd j hj)⟩
  have hg := Nat.gcd_pos_of_pos_right h (hr j hj)
  rw [Nat.coprime_iff_gcd_eq_one] at hbad
  exact Nat.div_lt_self (hr j hj) (by omega)

/-- At admissible steps the full grid filter divides every universal filter. -/
theorem admissible_iff [CharZero F] (hr : ∀ i ∈ S, 0 < r i) (hc : ∀ i ∈ S, c i ≠ 0)
    (hh : 0 < h) (hs : Separated S r c h) (hcop : ∀ i ∈ S, h.Coprime (r i))
    (d : ι → ℕ) (P : F[X]) :
    grid S r d c ∣ P.comp (X ^ h) ↔ gridWeights S r d c h ∣ P := by
  rw [compressed_iff hr hc hh hs, compressed_eq hcop]

end OddZeta.V3.Quotient

#lint+ docBlameThm
