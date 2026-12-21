module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreQuarter
public import OddZeta.V3.LerchDegree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Adjoining an ordinary period can remove a logarithmic direction · v3.0.5

If the base already contains the sum of two independent entries, the first
one is still transcendental. Adjoining the second entry then makes the
first one rational over the new base. The last result specializes both
degrees to the real diagonal at parameter 3/4 in Proposition 8.6.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Overlap

open IntermediateField

variable {k E : Type} [Field k] [Field E] [Algebra k E] {x y : E}

/-- The first coordinate is transcendental over the sum field. -/
theorem transcendental_fst (h : AlgebraicIndependent k ![x, y]) :
    Transcendental k⟮y + x⟯ x := by
  have hx : Transcendental k x := h.transcendental (0 : Fin 2)
  have hy : Transcendental k⟮x⟯ y := by
    apply IntermediateField.transcendental_adjoin_iff.mpr
    have ht := h.transcendental_adjoin (s := {(0 : Fin 2)}) (i := 1) (by simp)
    rw [Set.image_singleton] at ht
    exact ht
  have ht : Transcendental k⟮x⟯ (y + x) := by
    intro ha
    apply hy
    have hx' : IsAlgebraic k⟮x⟯ x :=
      isAlgebraic_algebraMap (A := E) (AdjoinSimple.gen k x)
    simpa only [add_sub_cancel_right] using ha.sub hx'
  have hi : AlgebraicIndependent k
      (fun i : Option Unit => i.elim (y + x) (fun _ => x)) := by
    apply AlgebraicIndependent.option_iff.mpr
    refine ⟨algebraicIndependent_unique_type_iff.mpr hx, ?_⟩
    rw [Set.range_const]
    exact IntermediateField.transcendental_adjoin_iff.mp ht
  have hu := hi.transcendental_adjoin (i := some ()) (s := {none}) (by simp)
  rw [Set.image_singleton] at hu
  exact IntermediateField.transcendental_adjoin_iff.mpr hu

/-- Scaling the first entry by minus one quarter gives a single
transcendental reading over the sum field. -/
theorem reading_degree [CharZero E] (h : AlgebraicIndependent k ![x, y]) :
    Algebra.trdeg k⟮y + x⟯ k⟮y + x⟯⟮-x / 4⟯ = 1 := by
  have ht : Transcendental k⟮y + x⟯ (-x / 4) := by
    intro ha
    apply transcendental_fst h
    have h4 : IsAlgebraic k⟮y + x⟯ (4 : E) := by
      exact isAlgebraic_algebraMap (A := E) (⟨4, (k⟮y + x⟯).natCast_mem 4⟩ : k⟮y + x⟯)
    simpa only [div_mul_cancel₀ _ (by norm_num : (4:E) ≠ 0), neg_neg]
      using (ha.mul h4).neg
  have hi : AlgebraicIndependent k⟮y + x⟯ (fun _ : Unit => -x / 4) :=
    algebraicIndependent_unique_type_iff.mpr ht
  have hd := Lerch.trdeg_adjoin_independent hi
  rw [Set.range_const, Cardinal.mk_unit] at hd
  exact hd

/-- A scalar already in the ordinary field has degree zero there. -/
theorem old_degree {F : IntermediateField k E} (hx : x ∈ F) :
    Algebra.trdeg F F⟮x⟯ = 0 := by
  have he : F⟮x⟯ = (⊥ : IntermediateField F E) := by
    exact adjoin_simple_eq_bot_iff.mpr (mem_bot.mpr ⟨(⟨x,hx⟩ : F), rfl⟩)
  rw [he]
  exact trdeg_eq_zero

/-- The same reading adds no transcendence degree once the ordinary
entry has also been included. -/
theorem ordinary_degree (F : IntermediateField k E) (hs : y + x ∈ F) (hy : y ∈ F) :
    Algebra.trdeg F F⟮-x / 4⟯ = 0 := by
  have hx : x ∈ F := by simpa using F.sub_mem hs hy
  exact old_degree (F.div_mem (F.neg_mem hx) (F.natCast_mem 4))

open Forms Forms.Quarter

/-- The quarter-period specialization has a rational endpoint. -/
theorem quarter_parameter :
    t (3/4) = 2/3 ∧
      P (3/4) (2/3) (2/3) = (-Real.log 2 + (3/2)*K (3/4)) / 2 := by
  have h : d (3/4) = 1/2 := by
    rw [d, Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  have ht : t (3/4) = 2/3 := by rw [t,h]; norm_num
  refine ⟨ht, ?_⟩
  rw [← ht, P_t (m := 3/4) (by constructor <;> norm_num), h,
    Real.log_div (by norm_num) (by norm_num), Real.log_one]
  ring

/-- In any ordinary field containing the period and the sum, both the
logarithmic remainder and the original third-kind value have degree zero. -/
theorem quarter_ordinary (F : IntermediateField ℚ ℂ)
    (hs : (K (3/4):ℂ) + Real.log 2 ∈ F) (hk : (K (3/4):ℂ) ∈ F) :
    Algebra.trdeg F F⟮-(Real.log 2:ℂ) / 4⟯ = 0 ∧
    Algebra.trdeg F F⟮(P (3/4) (2/3) (2/3) : ℂ)⟯ = 0 := by
  refine ⟨ordinary_degree F hs hk, old_degree ?_⟩
  rw [quarter_parameter.2]
  push_cast
  have hx : (Real.log 2 : ℂ) ∈ F := by simpa using F.sub_mem hs hk
  exact F.div_mem (F.add_mem (F.neg_mem hx)
    (F.mul_mem (F.div_mem (F.natCast_mem 3) (F.natCast_mem 2)) hk)) (F.natCast_mem 2)

/-- The two different contributions for the actual logarithmic entry.
Only independence of log 2 and the ordinary period over the initial
field is assumed. The degree-zero statements need no such hypothesis. -/
theorem quarter_example (k F : IntermediateField ℚ ℂ)
    (h : AlgebraicIndependent k ![(Real.log 2:ℂ), (K (3/4):ℂ)])
    (hs : (K (3/4):ℂ) + Real.log 2 ∈ F) (hk : (K (3/4):ℂ) ∈ F) :
    let L := k⟮(K (3/4):ℂ) + Real.log 2⟯
    Algebra.trdeg L L⟮-(Real.log 2:ℂ) / 4⟯ = 1 ∧
    Algebra.trdeg F F⟮-(Real.log 2:ℂ) / 4⟯ = 0 ∧
    Algebra.trdeg F F⟮(P (3/4) (2/3) (2/3) : ℂ)⟯ = 0 :=
  ⟨reading_degree h, quarter_ordinary F hs hk⟩

end OddZeta.V3.Legendre.Overlap
end

#lint+ docBlameThm
