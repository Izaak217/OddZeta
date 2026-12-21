module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixInverse
public import OddZeta.V3.OrdinaryMixRank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixFormula · v3.0.0

Finite formal expressions, executable evaluation and certified refinement.
-/

@[expose] public section

section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace Bracket

open MvPolynomial

/-- A finite list of monomials. Each entry consists of a coefficient
and a list of variable indices with repetitions for powers. -/
abbrev Formula (σ K : Type) := List (K × List σ)

namespace Formula

variable {σ K : Type}

/-- Replace every coefficient by its rational oracle. -/
def encode (c : K → Enclosure) (p : Formula σ K) : Formula σ Enclosure :=
  p.map fun t => (c t.1,t.2)

/-- Product of a finite list of input variables. -/
def runFactors (v : σ → Enclosure) : List σ → Stream
  | [] => rat 1
  | i :: t => mul (read (v i)) (runFactors v t)

/-- Executable interval evaluation using only rational brackets. -/
def run (v : σ → Enclosure) : Formula σ Enclosure → Stream
  | [] => rat 0
  | (e,s) :: t => add (mul (read e) (runFactors v s)) (run v t)

/-- Executable stream for a quotient of two expressions. -/
def quotient (v : σ → Enclosure) (p q : Formula σ Enclosure) : Stream :=
  mul (run v p) (inv (run v q))

/-- Finite list of constants read by the expression. -/
def constants (p : Formula σ K) : List K := p.map Prod.fst

variable [Field K]

/-- Polynomial described by the expression. -/
noncomputable def poly (p : Formula σ K) : MvPolynomial σ K :=
  (p.map fun t => C t.1 * (t.2.map X).prod).sum

/-- Appending a variable to every monomial multiplies the expression
by the corresponding polynomial variable. -/
theorem poly_append (p : Formula σ K) (i : σ) :
    poly (p.map fun t => (t.1,t.2 ++ [i])) = poly p * X i := by
  induction p with
  | nil => simp [poly]
  | cons t p h =>
    simp only [poly,List.map_cons,List.map_append,List.prod_append,List.sum_cons,
      List.map_nil,List.prod_singleton,add_mul,mul_assoc] at h ⊢
    rw [h]

/-- Every formal polynomial has a finite expression as above. -/
theorem represents (P : MvPolynomial σ K) : ∃ p : Formula σ K, poly p = P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨[(a,[])],by simp [poly]⟩
  | add p q hp hq =>
    obtain ⟨p,rfl⟩ := hp
    obtain ⟨q,rfl⟩ := hq
    exact ⟨p ++ q,by simp [poly]⟩
  | mul_X p i hp =>
    obtain ⟨p,rfl⟩ := hp
    exact ⟨_,poly_append p i⟩

variable [Algebra K ℝ] {x : σ → ℝ} {v : σ → Enclosure} {c : K → Enclosure}

/-- Convergence of the variable factors of a single monomial. -/
theorem factors_converge (hv : ∀ i, Brackets (x i) (v i)) (s : List σ) :
    Converges (runFactors v s) (aeval x ((s.map X).prod : MvPolynomial σ K)) := by
  induction s with
  | nil => simpa only [runFactors,List.map_nil,List.prod_nil,map_one,Rat.cast_one]
      using rat_converges 1
  | cons i s h =>
    rw [runFactors,List.map_cons,List.prod_cons,map_mul,aeval_X]
    exact (read_converges (hv i)).mul h

/-- The executable calculation converges using enclosures only for
the finitely many coefficients occurring in the given expression. -/
theorem converges_using (hv : ∀ i, Brackets (x i) (v i))
    (p : Formula σ K) (hc : ∀ a ∈ constants p, Brackets (algebraMap K ℝ a) (c a)) :
    Converges (run v (encode c p)) (aeval x (poly p)) := by
  induction p with
  | nil =>
    simpa only [encode,poly,List.map_nil,List.sum_nil,run,map_zero,Rat.cast_zero] using
      rat_converges 0
  | cons t p h =>
    rcases t with ⟨a,s⟩
    have ha := hc a (by simp [constants])
    have h' := h fun b hb => hc b (List.mem_cons_of_mem _ hb)
    simp only [encode,poly,List.map_cons,run,List.sum_cons,map_add,map_mul,aeval_C]
    exact ((read_converges ha).mul (factors_converge (K := K) hv s)).add h'

/-- The specialization to a common coefficient oracle. -/
theorem converges (hv : ∀ i, Brackets (x i) (v i))
    (hc : ∀ a, Brackets (algebraMap K ℝ a) (c a)) (p : Formula σ K) :
    Converges (run v (encode c p)) (aeval x (poly p)) :=
  converges_using hv p fun a _ => hc a

/-- A formally nonzero denominator stays nonzero at the independent
values. No quantitative separation estimate is supplied to the search. -/
theorem quotient_converges (hx : AlgebraicIndependent K x) (hv : ∀ i, Brackets (x i) (v i))
    (hc : ∀ a, Brackets (algebraMap K ℝ a) (c a))
    (p q : Formula σ K) (hq : poly q ≠ 0) :
    Converges (quotient v (encode c p) (encode c q))
      (aeval x (poly p)/aeval x (poly q)) :=
  (converges hv hc p).quotient (converges hv hc q) (Test.denominator_ne hx hq)

/-- The refinement procedure terminates and delivers certified brackets
for the actual rational function. -/
theorem quotient_brackets (hx : AlgebraicIndependent K x) (hv : ∀ i, Brackets (x i) (v i))
    (hc : ∀ a, Brackets (algebraMap K ℝ a) (c a))
    (p q : Formula σ K) (hq : poly q ≠ 0) :
    Brackets (aeval x (poly p)/aeval x (poly q))
      (refine (quotient v (encode c p) (encode c q))
        (quotient_converges hx hv hc p q hq).terminates) :=
  (quotient_converges hx hv hc p q hq).brackets

end Formula
end Bracket

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
