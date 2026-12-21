module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEulerComplete
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEulerQuotient · v3.0.0

The explicit polynomial-ring isomorphism and the quadratic inverse
for the complete mixed-level period array.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.LevelMotion

open Beta Beta.Euler Finset

variable {n : ℕ} {D : Type} [LinearOrder D]
variable {R W : Type*} [Field R] [CharZero R] [AddCommGroup W] [Module R W]


open MvPolynomial

variable {ι : Type} {q : ι → ℕ} {J : ι → Type} [∀ i, LinearOrder (J i)]
    {t : ∀ i, J i → ℝ} {B : IntermediateField ℚ ℂ}

/-- The retained variables freely generate the quotient of the full
polynomial ring by the three explicit families of equations. -/
def polynomialEquiv (H : Ground B q t) (h : AlgebraicIndependent B (readValues q t)) :
    MvPolynomial (Affine q J) B ≃ₐ[B] (MvPolynomial (Sheet q J) B ⧸ equations H) := by
  refine AlgEquiv.ofBijective
    ((Ideal.Quotient.mkₐ B (equations H)).comp (rename (retain q J))) ⟨?_,?_⟩
  · intro p r he
    have he' : rename (retain q J) p - rename (retain q J) r ∈ equations H :=
      Ideal.Quotient.eq.mp he
    have hz := eval_representative he'
    rw [aeval_rename,show readAll q t ∘ retain q J = readValues q t from
      funext (fun a => read_retain a)] at hz
    exact h hz
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨g,hg⟩ := representative H p
  exact ⟨g,(Ideal.Quotient.eq.mpr hg).symm⟩

/-- The forward isomorphism is induced by the literal inclusion of
the retained coordinates. -/
theorem polynomialEquiv_apply (H : Ground B q t)
    (h : AlgebraicIndependent B (readValues q t)) (p : MvPolynomial (Affine q J) B) :
    polynomialEquiv H h p = Ideal.Quotient.mk (equations H) (rename (retain q J) p) :=
  rfl

/-- The inverse gives the unique polynomial representing any full
polynomial modulo the explicit equations. -/
theorem normal_iff (H : Ground B q t) (h : AlgebraicIndependent B (readValues q t))
    (p : MvPolynomial (Sheet q J) B) (g : MvPolynomial (Affine q J) B) :
    (polynomialEquiv H h).symm (Ideal.Quotient.mk (equations H) p) = g ↔
      p - rename (retain q J) g ∈ equations H := by
  rw [AlgEquiv.symm_apply_eq,polynomialEquiv_apply,Ideal.Quotient.eq]

variable [Fintype ι] [∀ i, Fintype (J i)] {H : Ground B q t}

/-- The inverse isomorphism takes every generator of the full table
to a polynomial of total degree at most two in the retained variables. -/
theorem Evaluated.inverse_degree (E : Evaluated H) (u : Sheet q J) :
    ((polynomialEquiv H E.independent).symm
      (Ideal.Quotient.mk (equations H) (X u))).totalDegree ≤ 2 := by
  obtain ⟨p,hp,he⟩ := E.degree u
  have hm : X u - rename (retain q J) p ∈ equations H := by
    rw [← E.ideal]
    change aeval (readAll q t) (X u - rename (retain q J) p) = 0
    rw [map_sub,aeval_X,aeval_rename,show readAll q t ∘ retain q J = readValues q t from
      funext (fun a => read_retain a),he,sub_self]
  rw [(normal_iff H E.independent _ p).mpr hm]
  exact hp


end OddZeta.V3.LevelMotion

#lint+ docBlameThm
