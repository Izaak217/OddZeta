module

import Batteries.Tactic.Lint
public import OddZeta.V3.EllipticAffine

/-! # Polynomial line tests for the period rows · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Elliptic

variable {K E F : Type} [Field K] [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]

namespace LineTest

variable {f g : E → K}

/-- Pointwise negation. -/
theorem neg (hf : LineTest K f) : LineTest K (fun x => -f x) := by
  simpa only [neg_one_mul] using (const (-1)).mul hf

/-- Pointwise subtraction. -/
theorem sub (hf : LineTest K f) (hg : LineTest K g) :
    LineTest K (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Precomposition with a linear map. -/
theorem comp (hf : LineTest K f) (L : F →ₗ[K] E) : LineTest K (fun x => f (L x)) := by
  intro x v
  simp only [map_add, map_smul]
  exact hf _ _

/-- Powers of polynomial tests. -/
theorem pow (hf : LineTest K f) (n : ℕ) : LineTest K (fun x => f x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (const (E := E) (1 : K))
  | succ n ih => simpa only [pow_succ] using ih.mul hf

/-- Finite sums of polynomial tests. -/
theorem sum {A : Type} (s : Finset A) (u : A → E → K)
    (h : ∀ a ∈ s, LineTest K (u a)) : LineTest K (fun x => ∑ a ∈ s, u a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (const (E := E) (0 : K))
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using
      (h a (Finset.mem_insert_self ..)).add (ih (fun b hb => h b (Finset.mem_insert_of_mem hb)))

/-- Finite products of polynomial tests. -/
theorem prod {A : Type} (s : Finset A) (u : A → E → K)
    (h : ∀ a ∈ s, LineTest K (u a)) : LineTest K (fun x => ∏ a ∈ s, u a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (const (E := E) (1 : K))
  | @insert a s ha ih =>
    simpa only [Finset.prod_insert ha] using
      (h a (Finset.mem_insert_self ..)).mul (ih (fun b hb => h b (Finset.mem_insert_of_mem hb)))

variable {I : Type} {J : I → Type}

/-- First coordinate on the path to one marked point. -/
theorem first (i : I) (j : J i) :
    LineTest K (fun x : Block K J => (x i j).1) :=
  fun x v => (ScalarCurve.const (x i j).1).add
    (ScalarCurve.param.mul (ScalarCurve.const (v i j).1))

/-- Second coordinate on the path to one marked point. -/
theorem second (i : I) (j : J i) :
    LineTest K (fun x : Block K J => (x i j).2) :=
  fun x v => (ScalarCurve.const (x i j).2).add
    (ScalarCurve.param.mul (ScalarCurve.const (v i j).2))

/-- A coordinate in a family of scalar rows. -/
theorem entry (i : I) (j : J i) :
    LineTest K (fun x : ∀ k, J k → K => x i j) :=
  fun x v => (ScalarCurve.const (x i j)).add
    (ScalarCurve.param.mul (ScalarCurve.const (v i j)))

end LineTest

end OddZeta.V3.Elliptic

#lint+ docBlameThm
