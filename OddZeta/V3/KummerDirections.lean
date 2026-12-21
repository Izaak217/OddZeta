module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterKernel
public import OddZeta.V3.SymbolRows
import Mathlib.Tactic.Ring

/-! # All first-weight directions, including the angular ones · v3.0.0

A finite list of multiplicative arguments can have relations.  We realize
the restriction of any additive functional on their integral source in
the span of kernel translations.  No independence of absolute values is
needed.  This also works for characters on norm-one arguments.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character

open Finset

variable {I X : Type} [Fintype I] {H : Subgroup Gamma} {w : ℕ}
  {b : I → H → ℚ_[2]} {v : I → X → ℂ}

namespace IntegralSource

variable (D : IntegralSource H w b v)

/-- The span of translations contains every integral coordinate row,
even for a dependent list of classes. -/
theorem integer_direction (q : D.B →+ ℤ) (hb : ∀ i, b i ∈ entries H w)
    (hw : 0 < w) (hf : H.index ≠ 0) :
    (fun i => (q (D.c i) : ℚ_[2])) ∈
      Submodule.span ℚ_[2] (Set.range fun g : {g : H // tate g.val = 1} =>
        fun i => b i g.val) := by
  apply Symbols.evaluation (X := fun i (g : {g : H // tate g.val = 1}) => b i g.val)
  intro c hc
  have split : ∃ u, ∀ g : H, (∑ i, c i * b i g) + u * tate g.val ^ w = u := by
    by_contra hnsp
    let T : Triangular I H ℚ_[2] :=
      { t := tate.comp H.subtype
        w := fun _ => w
        b := fun g i => b i g
        comp := fun g l i => hb i g l }
    obtain ⟨x, hx⟩ := tate_infinite
    obtain ⟨n, hn, _, hnH⟩ := H.exists_pow_mem_of_index_ne_zero hf x
    let a : H := ⟨x ^ n, hnH⟩
    have ha : tate a.val ^ w ≠ 1 := by
      change tate (x ^ n) ^ w ≠ 1
      rw [map_pow, ← pow_mul]
      simpa only [pow_zero] using hx.ne (Nat.mul_pos hn hw).ne'
    obtain ⟨l, hl⟩ := nonzero_translation (fun g => ∑ i, c i * b i g)
      (fun g => tate g.val ^ w) hnsp a ha
    obtain ⟨hk, hd⟩ := T.divide_eq (a := l * a) (b := a * l) (by rw [map_mul, map_mul, mul_comm])
    let k := (l * a)⁻¹ * (a * l)
    have he (i : I) : b i k = b i l + b i a * tate l.val ^ w -
        (b i a + b i l * tate a.val ^ w) := by
      exact (hd i).trans (by rw [T.comp, T.comp]; rfl)
    have h : ∑ i, c i * b i k = 0 := hc ⟨k, hk⟩
    apply hl
    rw [sum_mul, sum_mul, ← sum_sub_distrib, ← h]
    apply sum_congr rfl
    intro i _
    rw [he]
    ring
  obtain ⟨u, hu⟩ := split
  obtain ⟨E, hE, he⟩ := D.reader q
  have h : ∑ i, c i • b i = fun g => u - u * tate g.val ^ w := by
    funext g
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact eq_sub_of_add_eq (hu g)
  simpa only [map_sum, map_smul, smul_eq_mul, he, hE] using congrArg E h

end IntegralSource

/-- Transport of a finite span along a field embedding. -/
theorem map_direction {K L A J : Type} [Field K] [Field L] (ι : K →+* L)
    (y : A → J → K) {x : J → K} (h : x ∈ Submodule.span K (Set.range y)) :
    (fun j => ι (x j)) ∈ Submodule.span L (Set.range fun a j => ι (y a j)) := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact Submodule.subset_span ⟨a, rfl⟩
  | zero =>
    simp only [Pi.zero_apply, map_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply, map_add]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    exact Submodule.smul_mem _ (ι a) hx

namespace Kummer.Source

variable {B : Type} [AddCommGroup B] [Module.Finite ℤ B] (S : Source H B)

/-- The Kummer increments realize all restrictions of additive functionals
on a finite list, including differences invisible to the absolute value.
The two embeddings can take values in an arbitrary common overfield. -/
theorem direction {L : Type} [Field L] (ι : ℚ_[2] →+* L) (j : ℂ →+* L)
    (x : I → B) (f : B →+ ℂ) (hf : H.index ≠ 0) :
    (fun i => j (f (x i))) ∈
      Submodule.span L (Set.range fun g : {g : H // tate g.val = 1} =>
        fun i => ι (S.kappa (x i) g.val : ℚ_[2])) := by
  let σ := fun _ : Unit => (1 : Gamma)
  let r := fun i u => S.negativeLog σ (x i) u / 2
  have hr (i : I) (u : Unit) : S.negativeLog σ (x i) u = 2 * r i u := by
    dsimp [r]
    ring
  let D := S.integral x σ hr
  let R : B →+ (Unit → ℂ) :=
    { toFun := fun b _ => f b
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  obtain ⟨n, hn⟩ := finite_coordinates R
  obtain ⟨q, a, ha⟩ := hn n le_rfl
  let p := fun g : {g : H // tate g.val = 1} => fun i => S.entry (x i) g.val
  have hmem : (fun i => j (f (x i))) ∈
      Submodule.span L (Set.range fun g i => ι (p g i)) := by
    have he : (fun i => j (f (x i))) =
        ∑ k, j (a k ()) • (fun i => (q k (x i) : L)) := by
      funext i
      have h := congrArg j (ha (x i) ())
      simpa only [R, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum, map_mul, map_intCast,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using h.symm
    rw [he]
    apply Submodule.sum_mem
    intro k _
    apply Submodule.smul_mem
    have h : (fun i => (q k (x i) : ℚ_[2])) ∈ Submodule.span ℚ_[2] (Set.range p) :=
      D.integer_direction (q k) (fun i => S.entry_mem (x i)) Nat.zero_lt_one hf
    simpa only [map_intCast] using map_direction ι p h
  refine Submodule.span_le.mpr ?_ hmem
  rintro _ ⟨g, rfl⟩
  have he : (fun i => ι (p g i)) =
      ι ((2 : ℚ_[2])⁻¹) • (fun i => ι (S.kappa (x i) g.val : ℚ_[2])) := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, ← map_mul]
    unfold p entry
    rw [g.property, mul_one, div_eq_mul_inv, mul_comm]
  change (fun i => ι (p g i)) ∈ _
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)

end Kummer.Source

end OddZeta.V3.Character

#lint+ docBlameThm
