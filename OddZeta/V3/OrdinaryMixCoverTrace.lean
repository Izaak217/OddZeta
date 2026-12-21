module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixCover
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixCoverTrace · v3.0.0

Every nonvanishing smooth branch of the radical cover with algebraic
parameter endpoints yields actual curve periods. Values of all regular
functions, not just the chosen two coordinates, are checked.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace Cover

open Polynomial

/-- Evaluation of an algebraic polynomial along a smooth path. -/
theorem poly_smooth {s : ℝ → ℂ} (hs : ContDiff ℝ 1 s) (p : R) :
    ContDiff ℝ 1 (fun t => aeval (s t) p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | monomial n a =>
    simp only [aeval_monomial]
    exact contDiff_const.mul (hs.pow n)

/-- Every algebraic polynomial takes algebraic values at the endpoints. -/
theorem poly_alg {s : ℂ} (hs : s ∈ AlgNumbers) (p : R) : aeval s p ∈ AlgNumbers := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact AlgNumbers.add_mem hp hq
  | monomial n a =>
    rw [aeval_monomial]
    exact AlgNumbers.mul_mem a.property (pow_mem hs n)

variable {T : StandardEtalePair R} [Algebra AlgNumbers T.Ring]
    {s u : ℝ → ℂ}
    {c : ℝ → T.Ring →ₐ[AlgNumbers] ℂ}

/-- Every regular function on this curve has a smooth composite with
the chosen parametrization. -/
theorem all_smooth (hg : T.g = X) (hs : ContDiff ℝ 1 s) (hu : ContDiff ℝ 1 u)
    (hn : ∀ t, u t ≠ 0) (hx : ∀ t, c t T.X = u t)
    (hp : ∀ t (p : R), c t (algebraMap R T.Ring p) = aeval (s t) p)
    (a : T.Ring) : ContDiff ℝ 1 (fun t => c t a) := by
  have hc (q : R[X]) : ContDiff ℝ 1 (fun t => c t (aeval T.X q)) := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add]
      exact hp.add hq
    | monomial n p =>
      simp only [aeval_monomial,map_mul,map_pow,hx,hp]
      exact (poly_smooth hs p).mul (hu.pow n)
  obtain ⟨q,k,hq⟩ := clear T hg a
  have he (t : ℝ) : c t a = c t (aeval T.X q) / (u t)^k := by
    rw [← hq,map_mul,map_pow,hx,mul_div_cancel_right₀ _ (pow_ne_zero k (hn t))]
  simp_rw [he]
  simp only [div_eq_mul_inv]
  exact (hc q).mul ((hu.pow k).inv (fun t => pow_ne_zero k (hn t)))

/-- All regular functions take algebraic values once both chart coordinates do. -/
theorem all_alg (hg : T.g = X) {s u : ℂ} {v : T.Ring →ₐ[AlgNumbers] ℂ}
    (hs : s ∈ AlgNumbers) (hu : u ∈ AlgNumbers) (hx : v T.X = u)
    (hp : ∀ p : R, v (algebraMap R T.Ring p) = aeval s p) (a : T.Ring) :
    v a ∈ AlgNumbers := by
  have hc (q : R[X]) : v (aeval T.X q) ∈ AlgNumbers := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add,map_add]
      exact AlgNumbers.add_mem hp hq
    | monomial n p =>
      rw [aeval_monomial,map_mul,map_pow,hx,hp]
      exact AlgNumbers.mul_mem (poly_alg hs p) (pow_mem hu n)
  obtain ⟨b,hb⟩ := inverse T hg
  have hn : u ≠ 0 := by
    rw [← hx]
    exact left_ne_zero_of_mul_eq_one (b := v b) (by rw [← map_mul,hb,map_one])
  obtain ⟨q,k,hq⟩ := clear T hg a
  rw [show v a = v (aeval T.X q) / u^k by
    rw [← hq,map_mul,map_pow,hx,mul_div_cancel_right₀ _ (pow_ne_zero k hn)]]
  exact AlgNumbers.div_mem (hc _) (pow_mem hu _)

/-- A single ordinary differential Q(s) u^(-k) ds on the explicit
standard étale chart. Both endpoints of the branch are proved algebraic
from the defining equation. -/
theorem integral_mem {m : ℕ} (hm : 0 < m) (P Q : R) (k : ℕ)
    (hs : ContDiff ℝ 1 s) (hu : ContDiff ℝ 1 u) (hn : ∀ t, u t ≠ 0)
    (he : ∀ t, u t ^ m = aeval (s t) P)
    (h₀ : s 0 ∈ AlgNumbers) (h₁ : s 1 ∈ AlgNumbers) :
    (∫ t in (0:ℝ)..1, aeval (s t) Q / (u t)^k * deriv s t) ∈ curvePeriodField := by
  let T := cover hm P
  let : Algebra AlgNumbers T.Ring := Algebra.compHom T.Ring (algebraMap AlgNumbers R)
  let : IsScalarTower AlgNumbers R T.Ring := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : Algebra.Smooth AlgNumbers T.Ring := smooth T
  have hg : T.g = X := rfl
  choose c hx hp using fun t => evaluation T (P := P) (m := m) rfl hg (hn t) (he t)
  have ha (t : ℝ) (ht : s t ∈ AlgNumbers) : u t ∈ AlgNumbers := by
    apply mem_algebraicClosure_iff.mpr
    apply IsAlgebraic.of_pow hm
    rw [he]
    exact mem_algebraicClosure_iff.mp (poly_alg ht _)
  obtain ⟨b,hb⟩ := inverse T hg
  have hb' (t : ℝ) : c t b = (u t)⁻¹ := by
    rw [← hx]
    exact eq_inv_of_mul_eq_one_right (by rw [← map_mul,hb,map_one])
  let w := [[(algebraMap R T.Ring Q * b^k,algebraMap R T.Ring X)]]
  have H := mem_of_smooth c (rank T) (all_smooth hg hs hu hn hx hp)
    (all_alg hg h₀ (ha 0 h₀) (hx 0) (hp 0))
    (all_alg hg h₁ (ha 1 h₁) (hx 1) (hp 1)) w
  simpa only [w,iteratedIntegral,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,map_mul,map_pow,hb',hp,aeval_X,mul_one,div_eq_mul_inv,inv_pow] using H

end Cover

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
