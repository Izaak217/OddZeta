module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaToricLaurent



/-! # From odd beta weights to algebraic independence · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GammaToric


open Finset GammaWeight Period
open scoped Classical

variable {N : ℕ} {I : Type} [Fintype I] {B : IntermediateField ℚ ℂ}

variable {D : ℕ}

/-- The beta exponents of one ordinary monomial. -/
def total (d : I → Num N → ℤ) (m : Powers I D) (j : Num N) : ℤ :=
  ∑ i, ((m.val i).val : ℤ) * d i j

/-- Computing the period of an integral linear combination, including
negative powers of the original beta values. -/
theorem periods (d : I → Num N → ℤ) (m : Powers I D) :
    period (total d m) = moments D (fun i => period (d i)) m := by
  unfold period total moments
  have fold (j : Num N) (f : I → ℤ) :
      beta j ^ (∑ i, f i) = ∏ i, beta j ^ f i := by
    suffices ∀ s : Finset I, beta j ^ (∑ i ∈ s, f i) = ∏ i ∈ s, beta j ^ f i from this _
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t h ih => rw [sum_insert h,prod_insert h,zpow_add₀ (beta_ne_zero _),ih]
  simp only [fold]
  rw [prod_comm]
  apply prod_congr rfl
  intro i _
  rw [← prod_pow]
  apply prod_congr rfl
  intro j _
  rw [mul_comm,zpow_mul,zpow_natCast]



/-- The rational projection of the odd weight of a Laurent expression. -/
def rational (d : Num N → ℤ) (u : (ZMod N)ˣ) : ℚ := symbol d u

/-- The odd weights are additive on monomials. -/
theorem rational_total (d : I → Num N → ℤ) (m : Powers I D) :
    rational (total d m) = ∑ i, ((m.val i).val : ℚ) • rational (d i) := by
  funext u
  have ev (a : (ZMod N)ˣ) :
      valuation (total d m) a = ∑ i, ((m.val i).val : ℤ) * valuation (d i) a := by
    simp only [valuation,total,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  simp only [rational,symbol,ev,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,
    ← sum_sub_distrib,← mul_sub,Int.cast_sum,Int.cast_mul,Int.cast_natCast,Int.cast_sub]

/-- Independence of weights separates all monomials in a degree slice. -/
theorem distinct (d : I → Num N → ℤ)
    (hi : LinearIndependent ℚ (fun i => rational (d i))) (D : ℕ) :
    Function.Injective (fun m : Powers I D => symbol (total d m)) := by
  intro m n he
  have f : rational (total d m) = rational (total d n) :=
    funext fun u => congrArg (Int.cast (R := ℚ)) (congrFun he u)
  rw [rational_total,rational_total] at f
  rw [Fintype.linearIndependent_iff] at hi
  have hh := hi (fun i => ((m.val i).val : ℚ) - (n.val i).val) (by
    simp only [sub_smul,sum_sub_distrib,sub_eq_zero,f])
  apply Subtype.ext
  funext i
  apply Fin.ext
  exact_mod_cast sub_eq_zero.mp (hh i)

variable [NeZero N]

/-- The computable odd weights give the full lower bound after
the split-prime and comparison inputs. -/
theorem independent (hN : 2 ≤ N) (h : Available B N) (d : I → Num N → ℤ)
    (hi : LinearIndependent ℚ (fun i => rational (d i))) :
    AlgebraicIndependent B (fun i => period (d i)) := by
  let : Infinite B := Infinite.of_injective (algebraMap ℚ B) (algebraMap ℚ B).injective
  apply of_moments
  intro D
  have hh := laurent hN h (total d) (distinct d hi D)
  simpa only [periods] using hh

end OddZeta.V3.GammaToric

#lint+ docBlameThm
