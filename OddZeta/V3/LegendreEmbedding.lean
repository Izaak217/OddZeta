module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreReal
public import OddZeta.V3.LegendreRank
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreEmbedding · v3.0.0

Passage to the complex embedding preserves independence and identifies
the exact points defined by the positive real square root.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre

variable {p q l : ℕ}


open WeierstrassCurve
open scoped Classical

/-- The positive-sheet point in the complex group. -/
def positivePoint (hp : 1 < p) (hl : 1 < l) : Points ℂ p :=
  point hp hl (ordinate_sq hp hl)

/-- The corresponding path displacement from the marked point. -/
def positivePath (hp : 1 < p) (hl : 1 < l) : Points ℂ p :=
  positivePoint hp hl - marked ℂ hp

/-- Extension of scalars to the fixed complex embedding on points. -/
def embed (p : ℕ) : Points Numbers p →+ Points ℂ p :=
  Affine.Point.map (W' := (curve p).toAffine) (algebraicClosure ℚ ℂ).val

/-- Scalar extension does not collapse points. -/
theorem embed_injective (p : ℕ) : Function.Injective (embed p) :=
  Affine.Point.map_injective _

/-- The complex image of Q is Q. -/
theorem embed_marked (hp : 1 < p) : embed p (marked Numbers hp) = marked ℂ hp := by
  rw [embed,marked,marked,Affine.Point.map_some,Affine.Point.some.injEq]
  exact ⟨map_zero _,map_zero _⟩

/-- The algebraic choice gives the exact positive-sheet point. -/
theorem embed_point (hp : 1 < p) (hl : 1 < l) :
    embed p (point hp hl (root_sq hp hl)) = positivePoint hp hl := by
  rw [embed,positivePoint,point,point,Affine.Point.map_some,Affine.Point.some.injEq]
  rw [map_ratCast,map_mul,map_ratCast]
  exact ⟨rfl,rfl⟩

variable {a : ℕ → ℕ}

/-- The positive-sheet points in the complex group are independent modulo torsion. -/
theorem Sparse.positive_points (H : Sparse p a) (hp : 1 < p) (ho : Odd p)
    (hc : ∀ i, a i ≡ 1 [MOD p-1]) :
    IndependentModTorsion (fun i => positivePoint hp (H.prime i).one_lt) := by
  have he : (fun i => positivePoint hp (H.prime i).one_lt) =
      embed p ∘ H.points hp (H.roots_sq hp) := by
    funext i
    exact (embed_point hp (H.prime i).one_lt).symm
  rw [he]
  exact (H.independent hp ho hc (H.roots_sq hp)).map _ (embed_injective p)

/-- Likewise for P−Q, with no change of branch or field ambiguity. -/
theorem Sparse.positive_paths (H : Sparse p a) (hp : 1 < p) (ho : Odd p)
    (hc : ∀ i, a i ≡ 1 [MOD p-1]) :
    IndependentModTorsion (fun i => positivePath hp (H.prime i).one_lt) :=
  (H.positive_points hp ho hc).sub_two (marked_two ℂ hp)


end OddZeta.V3.Legendre

#lint+ docBlameThm
