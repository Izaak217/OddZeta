module

import Batteries.Tactic.Lint
public import OddZeta.RaysJet
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysIndependence · v0.3.1

Prime-base rays and ordinary odd zeta values use one triangular substitution.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Asym.Ray

open Filter Finset Curve Topology


open PrimeLogs MvPolynomial

/-- All prime logarithms and ordinary odd zeta coordinates, omitting π. -/
abbrev Var := Nat.Primes ⊕ Order

/-- Numerical values before changing the prime logarithms. -/
def original (i : Var) : ℝ := realValues (some i)

/-- The lower neighbor of a prime base is positive. -/
theorem prev_pos (p : Nat.Primes) : 0 < p.val - 1 :=
  Nat.sub_pos_of_lt p.property.one_lt

/-- A prime divisor in the factorization of p−1 is strictly below p. -/
theorem smaller (p : Nat.Primes) (q : (p.val-1).primeFactors) : q.val < p.val := by
  have hh := Nat.le_of_dvd (prev_pos p) (Nat.dvd_of_mem_primeFactors q.property)
  exact hh.trans_lt (Nat.sub_lt p.property.pos one_pos)

/-- Turn a prime factor into the corresponding variable. -/
def primeVar {n : ℕ} (q : n.primeFactors) : Nat.Primes :=
  ⟨q.val,Nat.prime_of_mem_primeFactors q.property⟩

/-- Linear polynomial for the logarithm of p−1. -/
def predecessor (p : Nat.Primes) : MvPolynomial Var ℚ :=
  ∑ q : (p.val-1).primeFactors,
    C (((p.val-1).factorization q.val):ℚ) * X (.inl (primeVar q))

/-- The triangular change at the prime coordinates leaves all odd zeta
coordinates unchanged. The factor four is included in the slope multipliers. -/
def forward : Var → MvPolynomial Var ℚ
  | .inl p => X (.inl p) - predecessor p
  | .inr s => X (.inr s)

/-- The inverse substitution is obtained by recursion on the prime value. -/
def recover (p : Nat.Primes) : MvPolynomial Var ℚ :=
  X (.inl p) + ∑ q : (p.val-1).primeFactors,
    C (((p.val-1).factorization q.val):ℚ) * recover (primeVar q)
termination_by p.val
decreasing_by exact smaller p q

/-- Inverse substitution on both kinds of coordinate. -/
def inverse : Var → MvPolynomial Var ℚ
  | .inl p => recover p
  | .inr s => X (.inr s)

/-- Substitution in the polynomial algebra gives a genuine left inverse. -/
theorem left_inverse (i : Var) : aeval inverse (forward i) = X i := by
  rcases i with p | s
  · rw [forward,map_sub,aeval_X,inverse,recover]
    simp only [predecessor,map_sum,map_mul,aeval_C,aeval_X,inverse,algebraMap_eq]
    rw [add_sub_cancel_right]
  · rw [forward,aeval_X,inverse]

/-- Prime logarithms evaluate the predecessor polynomial exactly. -/
theorem predecessor_eval (p : Nat.Primes) :
    aeval original (predecessor p) = Real.log (p.val-1 : ℕ) := by
  let n := p.val-1
  have ht : Real.log n = ∑ q : n.primeFactors, (n.factorization q.val:ℝ) * Real.log q.val := by
    conv_lhs => rw [Nat.prod_primeFactors_coe_pow_factorization (show n ≠ 0 from (prev_pos p).ne')]
    rw [Nat.cast_prod,Real.log_prod (fun q _ =>
      Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors q.property).ne_zero))]
    simp only [Nat.cast_pow,Real.log_pow]
  rw [ht]
  simp only [predecessor,map_sum,map_mul,aeval_C,aeval_X,original,primeVar,realValues,n]
  exact sum_congr rfl (fun _ _ => by simp)

/-- The transformed numerical family. -/
def centers : Var → ℝ
  | .inl p => Real.log (((p.val-1:ℕ):ℝ)+1) - Real.log (p.val-1:ℕ)
  | .inr s => zetaReal s.val

/-- The polynomial transformation agrees with the specified real numbers. -/
theorem forward_eval (i : Var) : aeval original (forward i) = centers i := by
  rcases i with p | s
  · have hp : (((p.val-1:ℕ):ℝ)+1) = p.val := by
      exact_mod_cast Nat.sub_add_cancel p.property.pos
    rw [forward,map_sub,aeval_X,predecessor_eval,centers,hp]
    rfl
  · rw [forward,aeval_X]
    rfl

/-- Independence of the transformed family follows from the proved inverse
substitution. It requires no extra change-of-variables assumption. -/
theorem centers_independent {T : RowTheory Gamma ℚ_[2]} (E : GeometricInput T)
    (test : T.FixedLine) : AlgebraicIndependent ℚ centers := by
  have ho : AlgebraicIndependent ℚ original :=
    (E.joint_real test).comp some (Option.some_injective _)
  apply algebraicIndependent_iff.mpr
  intro f h
  have he : aeval forward f = 0 := by
    apply algebraicIndependent_iff.mp ho
    rw [comp_aeval_apply]
    simpa only [forward_eval] using h
  have h' := congrArg (aeval inverse) he
  rw [comp_aeval_apply,map_zero] at h'
  simpa only [left_inverse,aeval_X_left_apply] using h'

/-- A label is either a prime base paired with the positive shifted order
k = s−3, or the odd order of an ordinary coordinate. -/
abbrev Label := (Nat.Primes × {k : ℕ // 0 < k}) ⊕ Order

/-- The slope in each of the two cases in the main theorem. -/
def leading : Label → ℝ
  | .inl (p,k) => slope (p.val-1) k.val
  | .inr s => zetaReal s.val

/-- Index of the underlying transformed variable. -/
def axis : Option Label → Var
  | none => .inl two
  | some (.inl (p,_)) => .inl p
  | some (.inr s) => .inr s

/-- Exponent of that variable, including the degree-zero constant. -/
def degree : Option Label → ℕ
  | none => 0
  | some (.inl (_,k)) => k.val
  | some (.inr _) => 1

/-- Rational coefficient of each monomial. -/
def scalar : Option Label → ℚ
  | none => 1
  | some (.inl (p,k)) => slopeFactor (p.val-1) k.val * 4^k.val
  | some (.inr _) => 1

/-- Every coefficient is nonzero. -/
theorem scalar_ne (i : Option Label) : scalar i ≠ 0 := by
  rcases i with (_ | (⟨p,k⟩ | s))
  · exact one_ne_zero
  · exact mul_ne_zero (slopeFactor_pos _ _).ne' (by positivity)
  · exact one_ne_zero

/-- The transformed variables produce exactly the specified slopes. -/
theorem leading_eq (i : Option Label) :
    i.elim 1 leading = (scalar i:ℝ) * centers (axis i) ^ degree i := by
  rcases i with (_ | (⟨p,k⟩ | s))
  · simp [scalar,degree]
  · have hp := prev_pos p
    simp only [Option.elim_some,leading,slope,point,scalar,centers,axis,degree,
      Real.log_div (by positivity : ((p.val-1:ℕ):ℝ)+1 ≠ 0) (by positivity : ((p.val-1:ℕ):ℝ) ≠ 0),
      Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,mul_pow,mul_assoc]
  · simp [scalar,degree,centers,axis,leading]

/-- The constant and all distinct coordinates have distinct exponent vectors. -/
theorem exponent_injective :
    Function.Injective (fun i : Option Label => Finsupp.single (axis i) (degree i)) := by
  intro i j h
  have he := (Finsupp.single_eq_single_iff _ _ _ _).mp h
  have hpos (l : Label) : 0 < degree (some l) := by
    rcases l with ⟨p,k⟩ | s
    · exact k.property
    · exact one_pos
  rcases he with ⟨ha,hk⟩ | ⟨h0,h1⟩
  · rcases i with _ | i <;> rcases j with _ | j
    · rfl
    · exact ((hpos j).ne hk).elim
    · exact ((hpos i).ne' hk).elim
    rcases i with ⟨p,k⟩ | s <;> rcases j with ⟨p',k'⟩ | s' <;>
      simp only [axis,degree,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at ha hk
    · rw [ha,show k = k' from Subtype.ext hk]
    · rw [ha]
  · rcases i with _ | i <;> rcases j with _ | j
    · rfl
    · exact ((hpos j).ne' h1).elim
    · exact ((hpos i).ne' h0).elim
    · exact ((hpos i).ne' h0).elim

/-- All distinct pairs of order and prime base can be used together with
all distinct ordinary odd orders. No pairwise independence shortcut is used. -/
theorem joint_slopes {T : RowTheory Gamma ℚ_[2]} (E : GeometricInput T)
    (test : T.FixedLine) {ι : Type} [Fintype ι] {l : ι → Label}
    (hl : Function.Injective l) :
    LinearIndependent ℚ (fun j : Option ι => j.elim 1 (fun i => leading (l i))) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  let x := Option.map l
  let d := fun j => Finsupp.single (axis (x j)) (degree (x j))
  have hd : Function.Injective d := exponent_injective.comp (Option.map_injective hl)
  let p : MvPolynomial Var ℚ :=
    ∑ j, C (a j * scalar (x j)) * X (axis (x j)) ^ degree (x j)
  have he : aeval centers p = 0 := by
    have h (j : Option ι) : j.elim 1 (fun i => leading (l i)) =
        (scalar (x j):ℝ) * centers (axis (x j)) ^ degree (x j) := by
      rw [← leading_eq]
      cases j <;> rfl
    have hc (q : ℚ) : algebraMap ℚ ℝ q = (q:ℝ) := rfl
    simp only [p,map_sum,map_mul,map_pow,aeval_C,aeval_X,hc,mul_assoc]
    simpa only [Rat.smul_def,h] using ha
  have hp := algebraicIndependent_iff.mp (centers_independent E test) p he
  have hx : p.coeff (d i) = a i * scalar (x i) := by
    simp only [p,coeff_sum,C_mul_X_pow_eq_monomial,coeff_monomial]
    rw [sum_eq_single_of_mem i (mem_univ i)]
    · exact ite_eq_left rfl
    · intro j _ hj
      exact ite_eq_right (hd.ne hj)
  rw [hp,AddMonoidAlgebra.coeff_zero] at hx
  exact (mul_eq_zero.mp hx.symm).resolve_right (scalar_ne _)

end OddZeta.Asym.Ray
end

#lint+ docBlameThm
