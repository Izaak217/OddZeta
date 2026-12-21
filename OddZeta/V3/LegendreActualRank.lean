module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreAlgebraic
public import OddZeta.V3.LegendrePrepared
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreActualRank · v3.0.0

Comparison of the analytic group homomorphism with the explicit
prime family on a common complex curve.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre

variable {p q l : ℕ}


open Forms Forms.Abel WeierstrassCurve

namespace Explicit

/-- Changing between literally equal Weierstrass models. -/
def identify {U V : Affine ℂ} (h : U = V) : U.Point ≃+ V.Point := by
  subst V
  exact AddEquiv.refl _

/-- Changing such a model fixes both affine coordinates. -/
theorem identify_some {U V : Affine ℂ} (h : U = V) {x y : ℂ}
    (hxy : U.Nonsingular x y) :
    identify h (.some x y hxy) = .some x y (h ▸ hxy) := by
  subst V
  rfl

/-- The scaled real model at the reciprocal prime has the same complex
base change as the given rational model. -/
theorem model_eq (p : ℕ) :
    ((realCurve (parameter p)).baseChange ℂ).toAffine = model ℂ p := by
  simp [realCurve,model,curve,Affine.baseChange,WeierstrassCurve.baseChange,
    WeierstrassCurve.map,WeierstrassCurve.toAffine]

/-- Both affine coordinates are carried to their complex embeddings. -/
theorem complex_some {m x y : ℝ} (h : (realCurve m).toAffine.Nonsingular x y) :
    complexMap m (.some x y h) = .some (x:ℂ) (y:ℂ)
      (((realCurve m).toAffine.baseChange_nonsingular (Algebra.ofId ℝ ℂ).injective x y).mpr h) :=
  rfl

/-- The endpoint of the analytic path is exactly the positive-sheet
marked displacement of the prime construction, in the same model. -/
theorem mark_agrees (hp : 1 < p) (hl : 1 < l) :
    identify (model_eq p) (complexMap (parameter p)
      (Forms.Abel.marked (parameters hp hl).1 (argument l))) = positivePath hp hl := by
  rw [marked_eq _ (parameters hp hl).2,map_sub,map_sub,positivePath]
  congr 1
  · erw [affine,complex_some,identify_some,
      positivePoint,point,Affine.Point.some.injEq]
    change (((parameter p:ℝ)*argument l:ℝ):ℂ) = (abscissa p l:ℂ) ∧
      (((parameter p:ℝ)*Forms.y (parameter p) (argument l):ℝ):ℂ) =
        (parameter p:ℂ)*ordinate p l
    have he : Forms.y (parameter p) (argument l) = ordinate p l := (ordinate_eq hp hl).symm
    rw [he]
    simp [parameter,argument,abscissa,mul_comm]
  erw [origin,complex_some,identify_some,
    Legendre.marked,Affine.Point.some.injEq]
  exact ⟨Complex.ofReal_zero,Complex.ofReal_zero⟩

variable {I : Type} {J : I → Type} {p : I → ℕ}

/-- The analytic rank of every explicit list is its cardinality.
This is the integer appearing in the ordinary rank formula. -/
theorem analytic_rank [∀ i, Fintype (J i)] (hp : ∀ i, (p i).Prime) (ho : ∀ i, 2 < p i)
    (f : ∀ i, J i → ℕ) (hi : ∀ i, Function.Injective (f i)) (i : I) :
    pointRank ((samples hp f).hm i) ((samples hp f).t i) = Fintype.card (J i) := by
  let v := fun j : J i => complexMap (parameter (p i))
    (Forms.Abel.marked ((samples hp f).hm i) ((samples hp f).t i j))
  have he : (identify (model_eq (p i))).toAddMonoidHom ∘ v = family (hp i).one_lt ∘ f i := by
    funext j
    exact mark_agrees (hp i).one_lt (sequence_gt_one (hp i).one_lt (f i j))
  have hr := rank_map (identify (model_eq (p i))).toAddMonoidHom
    (identify (model_eq (p i))).injective v
  rw [he] at hr
  rw [← complex_rank]
  exact hr.symm.trans (family_rank (hp i) (ho i) (f i) (hi i))

end Explicit


end OddZeta.V3.Legendre

#lint+ docBlameThm
