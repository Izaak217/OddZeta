module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionAppend

/-! # An increasing sequence for arbitrary prescribed integral levels · v3.0.0

The choice at step n uses only the earlier product, the next
polarized factor and their finite field of definition. No common
automorphism of an infinite compositum is required.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

namespace Selection


/-- The geometric products along a prescribed sequence of levels. -/
structure Schedule (q : ℕ → ℕ) where
  /-- The product attached to the first n marked arguments. -/
  prefixVariety : ℕ → Variety
  /-- A single factor at the prescribed level. -/
  factor : ℕ → Variety
  /-- Each step is a product decomposition. -/
  pair : ∀ n, Product (prefixVariety n) (factor n) (prefixVariety (n+1))
  /-- The empty product has zero endomorphism space. -/
  empty : ∀ e : (prefixVariety 0).E, e = 0
  /-- The geometric comparisons and positive branches for each level. -/
  curve : ∀ n, Endpoints (factor n) (q n)
  /-- Existence of the finite field of definition for each finite step. -/
  field : ∀ n (v : (prefixVariety n).V), Ground (pair n) (curve n) v

namespace Schedule

variable {q : ℕ → ℕ} (S : Schedule q)

/-- Induction data, with the most recent denominator as a lower bound. -/
structure Stage (n : ℕ) where
  /-- The old bound. -/
  bound : ℕ
  /-- The accumulated tuple of points. -/
  v : (S.prefixVariety n).V
  /-- The criterion at this tuple. -/
  free : (S.prefixVariety n).Free v

/-- No marked points at the start of the induction. -/
def start : S.Stage 0 := ⟨1,0,((S.prefixVariety 0).free_iff _).mpr (fun e _ => S.empty e)⟩

variable {S} {n : ℕ}

/-- Each induction step admits the required next denominator. -/
theorem Stage.next_exists (s : S.Stage n) :
    ∃ l > s.bound, ∃ hp : l.Prime, (S.prefixVariety (n+1)).Free
      ((S.pair n).join s.v ((S.curve n).marked l hp.one_lt)) :=
  (S.field n s.v).append s.free s.bound

/-- Choose one of the allowed prime denominators. -/
def Stage.next (s : S.Stage n) : ℕ := s.next_exists.choose

/-- The new denominator is strictly larger than the old one. -/
theorem Stage.lt_next (s : S.Stage n) : s.bound < s.next := s.next_exists.choose_spec.1

/-- The chosen denominator is prime. -/
theorem Stage.next_prime (s : S.Stage n) : s.next.Prime :=
  s.next_exists.choose_spec.2.choose

/-- Extend the accumulated tuple by the actual positive-branch point. -/
def Stage.extend (s : S.Stage n) : S.Stage (n+1) :=
  ⟨s.next,(S.pair n).join s.v ((S.curve n).marked s.next s.next_prime.one_lt),
    s.next_exists.choose_spec.2.choose_spec⟩

variable (S)

/-- Simultaneous recursion of the denominators and the marked products. -/
def run : ∀ n, S.Stage n
  | 0 => S.start
  | n+1 => (run n).extend

/-- The infinite sequence chosen for the prescribed levels. -/
def denominator (n : ℕ) := (S.run n).next

/-- Primality of every chosen denominator. -/
theorem prime (n : ℕ) : (S.denominator n).Prime := (S.run n).next_prime

/-- In particular there are no repetitions, even at different levels. -/
theorem increasing : StrictMono S.denominator := by
  apply strictMono_nat_of_lt_succ
  intro n
  have he := (S.run (n+1)).lt_next
  rw [run] at he
  exact he

end Schedule

end Selection
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
