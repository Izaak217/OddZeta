module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreDependentThirdShearFormal

/-! # Invariance of the complete formal Legendre rows · v3.0.4

Each basis change is a triangular linear equivalence on the direct sum of
the symmetric coordinates and the one common multiplicative quotient.
The induced map on the pure logarithmic summand is the identity.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Third.Dependent.Shear

open Legendre.LogBridge
open scoped Classical

variable {I : Type} {J : I → Type} {D : Samples J} [∀ i, Fintype (J i)]
variable {s t : D.Selection} {C : ∀ i k, Clearing s i k} {C' : ∀ i k, Clearing t i k}
variable {f : Principal C} {g : Principal C'}
variable [∀ i, LinearOrder (J i)]

/-- The formal row space of the selected point basis, with a single
logarithmic quotient across all curves. -/
abbrev Space (s : D.Selection) := (Pair (Fiber s) → AlgNumbers) × Residue

/-- Each point-basis pair gives one coordinate row, also on the diagonal. -/
theorem row_mark (s : D.Selection) (u : Pair (Fiber s)) :
    symmetricRow s (mark s u) = Pi.single u 1 := by
  obtain ⟨i,u⟩ := u
  change symmetricRow s ⟨i,(sort u).val.1.val,(sort u).val.2.val⟩ = _
  rw [row_eq]
  simp only [interpolate,expand,coord_basis,ite_smul,one_smul,zero_smul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [Sym2.eq_swap,sorted]

variable [Fintype I]

/-- The unprojected logarithmic combination is independent of basis also
on algebraic relations between the symmetric components of (8.9). -/
theorem algebraic_kernel (hf : f.Closed) (hg : g.Closed) {A : Type} [Fintype A]
    (b : A → Square J) (c : A → AlgNumbers)
    (hc : ∑ a, c a • (formalRow g.differential (b a)).1 = 0) :
    (∑ a, c a • totalClass g.differential (b a)) =
      ∑ a, c a • totalClass f.differential (b a) := by
  let L := Fintype.linearCombination AlgNumbers (totalClass f.differential ∘ mark t)
  have hs (p : Square J) : totalClass g.differential p =
      totalClass f.differential p - L (formalRow g.differential p).1 := by
    rw [class_shear hf hg p]
    simp only [L,formalRow,Fintype.linearCombination_apply,algebraic_smul]
  simp only [hs,smul_sub,Finset.sum_sub_distrib,← map_smul,← map_sum,hc,map_zero,sub_zero]


/-- The combined formal defect is zero on each pair of basis points,
a consequence of the class identity for the identical pair of bases. -/
theorem formal_mark (hf : f.Closed) (u : Pair (Fiber s)) :
    formalRow f.differential (mark s u) = (Pi.single u 1,0) := by
  have hz := class_shear hf hf (mark s u)
  rw [row_mark,Fintype.linearCombination_apply_single,one_smul,Function.comp_apply,
    sub_self] at hz
  apply Prod.ext
  · funext a
    change (symmetricRow s (mark s u) a:AlgNumbers) = (Pi.single u 1 : _ → AlgNumbers) a
    rw [row_mark]
    by_cases ha : a = u <;> simp [ha]
  change prior.mkQ (totalClass f.differential (mark s u)) = 0
  rw [hz,map_zero]

/-- Transport a linear combination of the old basis rows to the new basis.
The logarithmic summand is carried along unchanged. -/
def transport (s : D.Selection) (d : Differential t) : Space s →ₗ[AlgNumbers] Space t where
  toFun x := Fintype.linearCombination AlgNumbers (formalRow d ∘ mark s) x.1 + (0,x.2)
  map_add' x y := by
    rw [Prod.fst_add,Prod.snd_add,map_add,add_add_add_comm]
    simp
  map_smul' c x := by
    rw [RingHom.id_apply,Prod.smul_fst,Prod.smul_snd,map_smul,smul_add]
    simp

/-- Transport fixes the full common logarithmic summand. -/
theorem transport_log (s : D.Selection) (d : Differential t) (z : Residue) :
    transport s d (0,z) = (0,z) := by
  change Fintype.linearCombination AlgNumbers (formalRow d ∘ mark s) 0 + (0,z) = _
  rw [map_zero,zero_add]

/-- Transport carries the precise row of (8.9) to the corresponding row
for the second point basis, including the shared residue class. -/
theorem transport_row (hf : f.Closed) (hg : g.Closed) (p : Square J) :
    transport s g.differential (formalRow f.differential p) = formalRow g.differential p := by
  change Fintype.linearCombination AlgNumbers (formalRow g.differential ∘ mark s)
    (fun u => (symmetricRow s p u:AlgNumbers)) +
    (0,prior.mkQ (totalClass f.differential p)) = _
  apply Prod.ext
  · funext v
    have he := congrFun (row_transport s t p) v
    simp only [Fintype.linearCombination_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      Function.comp_apply] at he
    simp only [Fintype.linearCombination_apply,Prod.fst_add,Prod.fst_sum,Prod.smul_fst,
      Function.comp_apply,formalRow,add_zero,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact_mod_cast he
  have he := class_shear hg hf p
  rw [he]
  simp only [Fintype.linearCombination_apply,Prod.snd_add,Prod.snd_sum,Prod.smul_snd,
    formalRow,Function.comp_apply,map_sub,map_sum,algebraic_smul,map_smul,add_sub_cancel]

/-- Two opposite basis changes compose to the identity on the entire space. -/
theorem transport_left (hf : f.Closed) (hg : g.Closed) :
    Function.LeftInverse (transport t f.differential) (transport s g.differential) := by
  rintro ⟨x,z⟩
  have decomp : (x,z) = (∑ u, x u • formalRow f.differential (mark s u)) + (0,z) := by
    apply Prod.ext
    · simp only [formal_mark hf,Prod.fst_add,Prod.fst_sum,Prod.smul_fst,
        ← Pi.single_smul,smul_eq_mul,mul_one,Finset.univ_sum_single,add_zero]
    simp only [formal_mark hf,Prod.snd_add,Prod.snd_sum,Prod.smul_snd,smul_zero,
      Finset.sum_const_zero,zero_add]
  rw [decomp]
  simp only [map_add,map_sum,map_smul,transport_log,transport_row hf hg,transport_row hg hf]

/-- The full triangular change of coordinates, with inverse obtained by
interchanging the bases and their normalized principal functions. -/
def equivalence (hf : f.Closed) (hg : g.Closed) : Space s ≃ₗ[AlgNumbers] Space t where
  __ := transport s g.differential
  invFun := transport t f.differential
  left_inv := transport_left hf hg
  right_inv := transport_left hg hf

/-- The algebraic rank of every selection of the formal rows is intrinsically
defined, independently of both the basis and the principal functions. -/
theorem rank_eq (hf : f.Closed) (hg : g.Closed) {A : Type} (b : A → Square J) :
    Module.finrank AlgNumbers (Submodule.span AlgNumbers
      (Set.range (formalRow f.differential ∘ b))) =
    Module.finrank AlgNumbers (Submodule.span AlgNumbers
      (Set.range (formalRow g.differential ∘ b))) := by
  have he : formalRow g.differential ∘ b =
      transport s g.differential ∘ (formalRow f.differential ∘ b) := by
    funext a
    exact (transport_row hf hg (b a)).symm
  rw [he]
  exact (LogBridge.map_dimension (formalRow f.differential ∘ b) (transport s g.differential)
    (transport_left hf hg).injective).symm

end OddZeta.V3.Legendre.Third.Dependent.Shear
end

#lint+ docBlameThm
