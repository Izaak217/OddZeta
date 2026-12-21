module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEulerReduction
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEulerIdeal · v3.0.0

The exact kernel by triangular elimination, including the final
even diagonal pair and degree four.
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

variable {A : Type*} [CommRing A] [Algebra B A]

/-- The inverse image of the image of a subalgebra modulo an ideal. -/
def modulo (S : Subalgebra B A) (I : Ideal A) : Subalgebra B A where
  carrier := {x | ∃ y ∈ S, x-y ∈ I}
  algebraMap_mem' r := ⟨_,S.algebraMap_mem r,by rw [sub_self]; exact I.zero_mem⟩
  zero_mem' := ⟨0,S.zero_mem,by rw [sub_self]; exact I.zero_mem⟩
  one_mem' := ⟨1,S.one_mem,by rw [sub_self]; exact I.zero_mem⟩
  add_mem' := by
    rintro x y ⟨a,ha,hx⟩ ⟨b,hb,hy⟩
    exact ⟨_,S.add_mem ha hb,by rw [add_sub_add_comm]; exact I.add_mem hx hy⟩
  mul_mem' := by
    rintro x y ⟨a,ha,hx⟩ ⟨b,hb,hy⟩
    refine ⟨_,S.mul_mem ha hb,?_⟩
    rw [show x*y-a*b = (x-a)*y + a*(y-b) by ring]
    exact I.add_mem (I.mul_mem_right y hx) (I.mul_mem_left a hy)

/-- Every full polynomial has a representative in the retained
variables modulo the displayed equations. -/
theorem representative (H : Ground B q t) (p : MvPolynomial (Sheet q J) B) :
    ∃ g : MvPolynomial (Affine q J) B, p-rename (retain q J) g ∈ equations H := by
  let f : MvPolynomial (Affine q J) B →ₐ[B] MvPolynomial (Sheet q J) B :=
    rename (retain q J)
  let S := modulo f.range (equations H)
  have hr : ∀ a, X (retain q J a) ∈ S := by
    intro a
    exact ⟨_,⟨X a,show f (X a) = X (retain q J a) from rename_X _ _⟩,
      by rw [sub_self]; exact (equations H).zero_mem⟩
  have he : ∀ p, Relation H X p → p ∈ S := by
    intro p hp
    exact ⟨_,f.range.zero_mem,by rw [sub_zero]; exact Ideal.subset_span hp⟩
  have hp : p ∈ S := by
    induction p using MvPolynomial.induction_on with
    | C a => exact S.algebraMap_mem a
    | add _ _ hx hy => exact S.add_mem hx hy
    | mul_X _ i hx => exact S.mul_mem hx (recover_algebra hr he i)
  obtain ⟨_,⟨g,rfl⟩,h⟩ := hp
  exact ⟨g,h⟩

/-- Reduction preserves exact evaluation at the original periods. -/
theorem eval_representative {H : Ground B q t} {p : MvPolynomial (Sheet q J) B}
    {g : MvPolynomial (Affine q J) B} (h : p-rename (retain q J) g ∈ equations H) :
    aeval (readAll q t) p = aeval (readValues q t) g := by
  have he : aeval (readAll q t) (p-rename (retain q J) g) = 0 := equations_le H h
  rw [map_sub,aeval_rename,show readAll q t ∘ retain q J = readValues q t from
    funext (fun a => read_retain a),sub_eq_zero] at he
  exact he

/-- The three families generate the entire ideal of polynomial
relations once the retained entries are algebraically independent. -/
theorem ideal_eq (H : Ground B q t) (h : AlgebraicIndependent B (readValues q t)) :
    RingHom.ker (aeval (R := B) (readAll q t)).toRingHom = equations H := by
  apply le_antisymm _ (equations_le H)
  intro p hp
  change aeval (readAll q t) p = 0 at hp
  obtain ⟨g,hg⟩ := representative H p
  have hz := h.eq_zero_of_aeval_eq_zero g ((eval_representative hg).symm.trans hp)
  rw [hz,map_zero,sub_zero] at hg
  exact hg


end OddZeta.V3.LevelMotion

#lint+ docBlameThm
