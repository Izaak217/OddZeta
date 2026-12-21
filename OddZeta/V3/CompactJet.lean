module

import Batteries.Tactic.Lint
public import OddZeta.V3.FrobeniusParity
public import Mathlib.Algebra.Polynomial.Taylor



/-! # Polynomial jets on a translate · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Compact

open Polynomial
open GeneralMotion (Regular)
variable {K A : Type} [Field K] [Ring A] [Algebra K A]

/-- The derivative at zero is the first coefficient. -/
theorem first_coeff (p : K[X]) : p.coeff 1 = p.derivative.eval 0 := by
  simpa only [taylor_zero,LinearMap.id_apply] using taylor_coeff_one 0 p

/-- Polynomial restriction to the left translate of a line through the
identity. Its first coefficient varies regularly in the translated point. -/
theorem restrict (v : A) {f : A → K} (hf : Regular f) :
    ∃ p : A → K[X], (∀ x t, (p x).eval t = f ((1 + t • v) * x)) ∧
      Regular (fun x => (p x).coeff 1) := by
  induction hf with
  | const c =>
    refine ⟨fun _ => C c,fun _ _ => eval_C,?_⟩
    simpa only [coeff_C_succ] using (Regular.const (X := A) (0:K))
  | linear l =>
    refine ⟨fun x => C (l x) + C (l (v*x)) * X,?_,?_⟩
    · intro x t
      change (C (l x) + C (l (v*x)) * X).eval t = l ((1 + t • v)*x)
      rw [eval_add,eval_C,eval_mul,eval_C,eval_X,add_mul,one_mul,smul_mul_assoc,
        map_add,map_smul,smul_eq_mul,mul_comm (l (v*x))]
    · simp only [coeff_add,coeff_C_succ,zero_add,coeff_mul_X,coeff_C_zero]
      exact Regular.linear (l.comp (LinearMap.mul K A v))
  | add _ _ ih ik =>
    obtain ⟨p,hp,hp1⟩ := ih
    obtain ⟨q,hq,hq1⟩ := ik
    exact ⟨fun x => p x + q x,fun x t => by rw [eval_add,hp,hq],
      by simp only [coeff_add]; exact hp1.add hq1⟩
  | mul hf hg ih ik =>
    obtain ⟨p,hp,hp1⟩ := ih
    obtain ⟨q,hq,hq1⟩ := ik
    refine ⟨fun x => p x * q x,fun x t => by rw [eval_mul,hp,hq],?_⟩
    simp only [first_coeff,derivative_mul,eval_add,eval_mul,hp,hq,zero_smul,add_zero,one_mul]
    simp only [first_coeff] at hp1 hq1
    exact (hp1.mul hg).add (hf.mul hq1)

end OddZeta.V3.Compact

#lint+ docBlameThm
