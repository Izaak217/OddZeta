module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionRadicand
public import OddZeta.V3.BetaEndsActual
public import OddZeta.V3.BetaEndsSigns
import Mathlib.Tactic.FieldSimp

/-! # The selected real branch and its separate sign automorphism · v3.0.0

Identify the positive square root used by the integral with the
geometric ordinate. At each step the automorphism can be taken
over the preceding finite field of definition.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

namespace Selection


open Beta.Ends (Numbers arg arg_alg arg_mem rad root_cases map_rad)
open Beta.Euler (Y Y_mem Y_sq)

variable {q l : ℕ}

/-- Positive real ordinate of the selected endpoint, in the algebraic closure. -/
def ordinate (hq : 0 < q) (hl : 1 < l) : Numbers :=
  ⟨(Y q (arg l) : ℂ), Y_mem hq ⟨(arg_mem hl).1.le,(arg_mem hl).2⟩ (arg_alg _)⟩

/-- Its square is exactly the radicand in the valuation proof. -/
theorem ordinate_sq (hq : 0 < q) (hl : 1 < l) :
    ordinate hq hl ^ 2 = rad Numbers q l := by
  have hn : (l : ℂ) ≠ 0 := by exact_mod_cast (show 0 < l from by omega).ne'
  apply (Numbers.val).injective
  rw [map_pow,rad,map_div₀,map_sub,map_one,map_pow,map_natCast]
  change (Y q (arg l) : ℂ)^2 = _
  rw [← Complex.ofReal_pow,Y_sq hq ⟨(arg_mem hl).1.le,(arg_mem hl).2⟩,arg]
  push_cast
  rw [inv_pow]
  field_simp

variable (K : Type) [Field K] [NumberField K] [Algebra K Numbers]

/-- A nonsquare radicand over the chosen field allows the sign to change. -/
theorem flip (hq : 0 < q) (hl : 1 < l) (hs : ¬ IsSquare (rad K q l)) :
    ∃ σ : Numbers ≃ₐ[K] Numbers, σ (ordinate hq hl) = -ordinate hq hl := by
  let : IsGalois ℚ Numbers := isGalois_iff.mpr ⟨inferInstance,inferInstance⟩
  let : IsGalois K Numbers := IsGalois.tower_top_of_isGalois ℚ K Numbers
  have he : ordinate hq hl ^ 2 = algebraMap K Numbers (rad K q l) := by
    rw [ordinate_sq,map_rad]
  by_contra! hn
  have hf (σ : Numbers ≃ₐ[K] Numbers) : σ (ordinate hq hl) = ordinate hq hl :=
    (root_cases he σ).resolve_right (hn σ)
  obtain ⟨x,hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K)
    (ordinate hq hl)).mpr hf
  refine hs ⟨x,?_⟩
  apply (algebraMap K Numbers).injective
  rw [map_mul,hx,← sq,he]

/-- Over any fixed finite field, arbitrarily large prime choices allow
a new sign automorphism fixing that field pointwise. -/
theorem prime_flip (hq : 0 < q) (N : ℕ) :
    ∃ l > N, ∃ hl : l.Prime, ∃ σ : Numbers ≃ₐ[K] Numbers,
      σ (ordinate hq hl.one_lt) = -ordinate hq hl.one_lt := by
  obtain ⟨l,hl,hp,hs⟩ := prime_nonsquare K hq N
  exact ⟨l,hl,hp,flip K hq hp.one_lt hs⟩

end Selection
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
