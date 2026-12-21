module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSchedule
public import OddZeta.V3.GeneralMotionArithmetic

/-! # The selected sequence on prefixes and arbitrary finite sublists · v3.0.0

A finite sublist is a subproduct of a sufficiently long prefix.
Its evaluation map detects all geometric endomorphisms. Passing
to integral translates of the marked point uses the same map that
enters the dyadic Kummer proof.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

namespace Selection


open Beta.Ends (arg arg_mem arg_alg Numbers)
open Elliptic (rationalPoints)

namespace Schedule

variable {q : ℕ → ℕ} (S : Schedule q)

/-- Geometric tuple at a prescribed list of reciprocal primes. -/
def tuple (l : ℕ → ℕ) (hl : ∀ n, (l n).Prime) : ∀ n, (S.prefixVariety n).V
  | 0 => 0
  | n+1 => (S.pair n).join (tuple l hl n) ((S.curve n).marked (l n) (hl n).one_lt)

/-- The recursively built stage records precisely this geometric tuple. -/
theorem tuple_run (n : ℕ) : S.tuple S.denominator S.prime n = (S.run n).v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tuple,ih,run]
    rfl

/-- The product criterion holds at every prefix of one infinite sequence. -/
theorem prefix_free (n : ℕ) :
    (S.prefixVariety n).Free (S.tuple S.denominator S.prime n) := by
  rw [S.tuple_run]
  exact (S.run n).free

/-- The actual real arguments are distinct and algebraic, in the open unit interval. -/
theorem arguments :
    Function.Injective (fun n => arg (S.denominator n)) ∧
      ∀ n, arg (S.denominator n) ∈ Set.Ioo (0 : ℝ) 1 ∧
        (arg (S.denominator n) : ℂ) ∈ Numbers :=
  ⟨Beta.Ends.arg_injective.comp S.increasing.injective,fun n =>
    ⟨arg_mem (S.prime n).one_lt,arg_alg _⟩⟩

/-- Every finite set of labels is contained in a tested prefix. -/
theorem finite_bound (s : Finset ℕ) : ∃ n, ∀ i ∈ s, i < n :=
  ⟨s.sup id + 1,fun _ hi => Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)⟩

/-- The product criterion for every subproduct of every finite prefix. -/
theorem sublist {A : Variety} {n : ℕ} (T : Subproduct A (S.prefixVariety n)) :
    A.Free (T.project (S.tuple S.denominator S.prime n)) :=
  T.free (S.prefix_free n)

/-- Apply this criterion in the original finite marking of a Kummer calculation. -/
theorem point_independent {A : Variety} {n : ℕ} (T : Subproduct A (S.prefixVariety n))
    {Γ R I : Type} [Group Γ] [Fintype R] [Fintype I] (D : Arithmetic Γ R I)
    (b : I → A.E) (hb : LinearIndependent ℚ b) (π : rationalPoints D.T.τ →+ A.V)
    (he : ∀ i, π (D.points i) = A.act (b i) (T.project (S.tuple S.denominator S.prime n))) :
    LinearIndependent ℤ D.points :=
  D.of_evaluation b hb π (A.evaluate _) he (S.sublist T)

end Schedule

end Selection
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
