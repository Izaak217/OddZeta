module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientBounds
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientCounts · v3.0.0

Exact width thresholds for the two different orders of quantifiers.
The upper bounds retain a rational proper numerator and need no
independence. The converse permits algebraic coefficients of arbitrary
degree and unrestricted rational functions of the observed values.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window

open Polynomial Finset Filter Topology EulerWindow

variable {ι τ F : Type} [Field F] [CharZero F] [Algebra F ℂ]
  {S : Finset ι} {r d : ι → ℕ} {x : ι → ℚ} {s n b h : ℕ}


variable [Fintype τ] {z : τ → ℂ}

/-- For a prescribed admissible pair, a proper rational numerator
works with R observations. The recovery is unconditional. -/
theorem Listed.single_upper (l : Listed s S r d x z) (g : Regular s S r d x)
    (F : Type) [Field F] [CharZero F] [Algebra F ℂ] (A : ℚ[X])
    (b : ℕ) (hh : h.Coprime (2 * ∏ i ∈ S, r i)) (hn : Width s S r d ≤ n) :
    ∃ B : ℚ[X], B.natDegree < (circle ℚ s * grid S r d x).natDegree ∧
      Recovers s S r d x (A.map (algebraMap ℚ F)) (B.map (algebraMap ℚ F)) z b h n := by
  obtain ⟨ho,hcop⟩ := (step_iff S r h).mp hh
  obtain ⟨B,Y,hB,hY,ht⟩ := tailored_upper g.lengths g.nonzero g.total ho
    (g.separate h hh) g.original hcop g.depth g.disk g.order A b
  exact ⟨B,hB,l.recovers F g hY ht hn⟩

/-- Before any choice of origin or admissible step, one proper rational
numerator works with R+1 observations, unconditionally. -/
theorem Listed.uniform_upper (l : Listed s S r d x z) (g : Regular s S r d x)
    (F : Type) [Field F] [CharZero F] [Algebra F ℂ] (A : ℚ[X])
    (hn : Width s S r d + 1 ≤ n) :
    ∃ B : ℚ[X], B.natDegree < (circle ℚ s * grid S r d x).natDegree ∧
      ∀ b h : ℕ, h.Coprime (2 * ∏ i ∈ S, r i) →
        Recovers s S r d x (A.map (algebraMap ℚ F)) (B.map (algebraMap ℚ F)) z b h n := by
  obtain ⟨B,hB,hrec⟩ := uniform_upper_all g.order g.lengths g.nonzero g.total
    g.original g.depth g.disk A
  refine ⟨B,hB,?_⟩
  intro b h hh
  obtain ⟨ho,hcop⟩ := (step_iff S r h).mp hh
  obtain ⟨Y,hY,ht⟩ := hrec b h ho (g.separate h hh) hcop
  exact l.recovers F g hY ht hn

/-- At a fixed step, being able to recover throughout a single block
of 3s origins already requires R+1 observations. -/
theorem Listed.block_lower (l : Listed s S r d x z) (g : Regular s S r d x)
    (hz : AlgebraicIndependent F z) {A B : F[X]} (a : ℕ)
    (hall : ∀ i : Fin s, ∀ t : Fin 3,
      Recovers s S r d x A B z (a+(4*i.val+t.val)) h n) :
    Width s S r d + 1 ≤ n := by
  have hs := g.order
  have hle := ((hall ⟨0,by omega⟩ 0).lower g l hz).2
  by_contra hu
  have he : n = Width s S r d := by omega
  subst n
  obtain ⟨i,t,ht⟩ := l.block_failure g hz A B a h
  exact ht (hall i t)

/-- For one prescribed progression over arbitrary algebraic constants,
the exact threshold is R and the step condition is necessary. -/
theorem Listed.single (l : Listed s S r d x z) (g : Regular s S r d x)
    (hz : AlgebraicIndependent ℚ z) (F : Type) [Field F] [CharZero F] [Algebra F ℂ]
    [Algebra.IsAlgebraic ℚ F] (A : ℚ[X]) (b h n : ℕ) :
    (∃ B : F[X], Recovers s S r d x (A.map (algebraMap ℚ F)) B z b h n) ↔
      h.Coprime (2 * ∏ i ∈ S, r i) ∧ Width s S r d ≤ n := by
  constructor
  · rintro ⟨B,hrec⟩
    exact hrec.lower g l (hz.extendScalars F)
  rintro ⟨hh,hn⟩
  obtain ⟨B,_,hrec⟩ := l.single_upper g F A b hh hn
  exact ⟨_,hrec⟩

/-- With a single numerator chosen for all admissible progressions,
the exact threshold is R+1, also over algebraic constants. -/
theorem Listed.uniform (l : Listed s S r d x z) (g : Regular s S r d x)
    (hz : AlgebraicIndependent ℚ z) (F : Type) [Field F] [CharZero F] [Algebra F ℂ]
    [Algebra.IsAlgebraic ℚ F] (A : ℚ[X]) (n : ℕ) :
    (∃ B : F[X], ∀ b h : ℕ, h.Coprime (2 * ∏ i ∈ S, r i) →
      Recovers s S r d x (A.map (algebraMap ℚ F)) B z b h n) ↔
      Width s S r d + 1 ≤ n := by
  constructor
  · rintro ⟨B,hrec⟩
    exact l.block_lower g (hz.extendScalars F) (h := 1) (A := A.map (algebraMap ℚ F))
      (B := B) 0 (fun _ _ => hrec _ 1 (Nat.coprime_one_left _))
  intro hn
  obtain ⟨B,_,hrec⟩ := l.uniform_upper g F A hn
  exact ⟨_,hrec⟩

/-- Even when just one step is prescribed, exactly R+1 samples are
necessary and sufficient for one numerator serving all later origins. -/
theorem Listed.fixed_step (l : Listed s S r d x z) (g : Regular s S r d x)
    (hz : AlgebraicIndependent ℚ z) (F : Type) [Field F] [CharZero F] [Algebra F ℂ]
    [Algebra.IsAlgebraic ℚ F] (A : ℚ[X]) (a h n : ℕ) :
    (∃ B : F[X], ∀ b ≥ a, Recovers s S r d x (A.map (algebraMap ℚ F)) B z b h n) ↔
      h.Coprime (2 * ∏ i ∈ S, r i) ∧ Width s S r d + 1 ≤ n := by
  constructor
  · rintro ⟨B,hrec⟩
    have hz' := hz.extendScalars F
    exact ⟨((hrec a le_rfl).lower g l hz').1, l.block_lower g hz' (h := h)
      (A := A.map (algebraMap ℚ F)) (B := B) a (fun _ _ => hrec _ (Nat.le_add_right _ _))⟩
  rintro ⟨hh,hn⟩
  obtain ⟨B,_,hrec⟩ := l.uniform_upper g F A hn
  exact ⟨_,fun b _ => hrec b h hh⟩


end OddZeta.V3.Quotient.Window

#lint+ docBlameThm
