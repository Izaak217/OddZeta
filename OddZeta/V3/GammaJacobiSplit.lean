module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaToricProfiles
public import OddZeta.V3.GammaJacobiOrder



/-! # Orders of the full synchronized tensor at split primes · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GammaToric

open GammaWeight
open scoped Classical

variable {N p m : ℕ} [NeZero N] [Fact p.Prime] {A : Type} [CommGroup A]

/-- The places live on algebraic eigenvalues in a multiplicative
group A. No automorphism of the dyadic splitting field is needed. -/
structure Split (A : Type) [CommGroup A] (N p m : ℕ) [NeZero N] [Fact p.Prime] where
  /-- The split prime. -/
  split : m * N = p - 1
  /-- Places of the spectrum. -/
  ord : (ZMod N)ˣ → (A →* Multiplicative ℤ)
  /-- The rational prime in A. -/
  prime : A
  /-- Normalization of the valuations. -/
  norm : ∀ v, (ord v prime).toAdd = 1
  /-- Jacobi values followed by the Tate slot. -/
  root : Num N → (ZMod N)ˣ → A
  /-- The Tate slot has the rational eigenvalue. -/
  tate : ∀ j u, j.val+1 = N → root j u = prime
  /-- Integrality. -/
  integral : ∀ j u v, 0 ≤ (ord v (root j u)).toAdd
  /-- Product of each Jacobi value with its conjugate. -/
  pair : ∀ j u, j.val+1 < N → root j u * root j (-u) = prime
  /-- Reduction of the negative Jacobi sum at each conjugate place. -/
  reduction : ∀ j u v, j.val+1 < N →
    (0 < (ord v (root j u)).toAdd ↔ reduced p m j (u*v) = 0)

namespace Split

variable (P : Split A N p m)

/-- Exact profile on eigenvalues, including the Tate slot. -/
theorem one_order (j : Num N) (u v : (ZMod N)ˣ) :
    (P.ord v (P.root j u)).toAdd = b j (u*v) := by
  rcases lt_or_eq_of_le (show j.val+1 ≤ N from lt j) with hj|hj
  · refine jacobi_order P.split j hj (u*v) _ (P.ord v (P.root j (-u))).toAdd
      (P.integral _ _ _) (P.integral _ _ _) ?_ (P.reduction j u v hj)
    rw [← toAdd_mul,← map_mul,P.pair j u hj,P.norm]
  · rw [P.tate j u hj,P.norm,b,ite_eq_left ((equality_iff j (u*v)).mpr hj).le]

/-- Tensor eigenvalue with its twist. -/
def value (d : Num N → ℤ) (u : (ZMod N)ˣ) (w : ℤ) : A :=
  (∏ j, P.root j u ^ d j) * P.prime ^ w

/-- A power in the open subgroup scales all orders together. -/
theorem value_order (d : Num N → ℤ) (u v : (ZMod N)ˣ) (w : ℤ) (n : ℕ) :
    (P.ord v (P.value d u w ^ n)).toAdd =
    (n : ℤ) * (valuation d (u*v) + w) := by
  simp only [value,map_pow,map_mul,map_prod,map_zpow,toAdd_pow,toAdd_mul,
    toAdd_zpow,toAdd_prod,P.one_order,P.norm,smul_eq_mul,nsmul_eq_mul,
    mul_one,valuation]

end Split

end OddZeta.V3.GammaToric

#lint+ docBlameThm
