module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixBasic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixGridPolynomial · v3.0.0

Expansion of the actual grid coefficients in their finitely many prime logarithms.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace Test

open MvPolynomial Asym.Ray

variable {σ K : Type} [Field K] [CharZero K]
    {x : σ → ℝ} (logP : Nat.Primes → MvPolynomial σ K)

/-- Explicit polynomial for the logarithm of p−1 in prime logarithms.
The sum is empty for p=2. -/
def predecessorLog (p : Nat.Primes) : MvPolynomial σ K :=
  ∑ q : (p.val-1).primeFactors,
    C (((p.val-1).factorization q.val):K) * logP (primeVar q)

/-- A polynomial with rational coefficients represents each grid slope
once its needed prime logarithms have been represented. -/
def gridPoly (p : Nat.Primes) (k : {k : ℕ // 0 < k}) : MvPolynomial σ K :=
  C ((slopeFactor (p.val-1) k.val):K) *
    (4 * (logP p - predecessorLog logP p))^k.val

variable [Algebra K ℝ]

omit [CharZero K] in
/-- Only the prime factors of the predecessor are used in the sum. -/
theorem predecessorLog_eval (p : Nat.Primes)
    (hq : ∀ q : (p.val-1).primeFactors, aeval x (logP (primeVar q)) = Real.log q.val) :
    aeval x (predecessorLog logP p) = Real.log (p.val-1 : ℕ) := by
  let n := p.val-1
  have ht : Real.log n = ∑ q : n.primeFactors, (n.factorization q.val:ℝ) * Real.log q.val := by
    conv_lhs => rw [Nat.prod_primeFactors_coe_pow_factorization (show n ≠ 0 from (prev_pos p).ne')]
    rw [Nat.cast_prod,Real.log_prod (fun q _ =>
      Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors q.property).ne_zero))]
    simp only [Nat.cast_pow,Real.log_pow]
  rw [ht]
  simp only [predecessorLog,map_sum,map_mul,map_natCast,hq,n]

omit [CharZero K] in
/-- The formal prime-logarithm expansion agrees with the actual leading
coefficient, with no requirement on unused prime logarithms. -/
theorem gridPoly_eval (p : Nat.Primes) (k : {k : ℕ // 0 < k})
    (hp : aeval x (logP p) = Real.log p.val)
    (hq : ∀ q : (p.val-1).primeFactors, aeval x (logP (primeVar q)) = Real.log q.val) :
    aeval x (gridPoly logP p k) = alpha (.inl (p,k)) := by
  have hp' : (((p.val-1:ℕ):ℝ)+1) = p.val := by
    exact_mod_cast Nat.sub_add_cancel p.property.pos
  have hp₀ := prev_pos p
  rw [gridPoly,map_mul,aeval_C,map_pow,map_mul,map_ofNat,map_sub,hp,
    predecessorLog_eval logP p hq,alpha,Asym.Ray.slope,point,
    Real.log_div (by positivity) (by positivity),hp',map_ratCast]

end Test

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
