module

import Batteries.Tactic.Lint
public import OddZeta.V3.EllipticSah
public import Mathlib.Algebra.BigOperators.Pi

/-! # Regular functions of a family of two-by-two matrices · v3.0.0

Matrices are stored by columns. Regularity means the function is a
polynomial in the entries of the matrices. This presentation permits
elementary substitution arguments without a choice of polynomial
representative on the special linear group.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Elliptic

/-- A pair of columns, with the first row taken from first coordinates. -/
abbrev Mat (K : Type) := V K × V K

variable {K I : Type} [Field K]

/-- Determinant in column coordinates. -/
def det (M : Mat K) : K := M.1.1*M.2.2 - M.2.1*M.1.2

/-- Coordinates of a linear equivalence in the marked basis. -/
def point (A : V K ≃ₗ[K] V K) : Mat K := (A (1,0), A (0,1))

/-- Polynomial expressions in the entries of a simultaneous family. -/
inductive Regular : ((I → Mat K) → K) → Prop where
  /-- Scalar constants. -/
  | const (a : K) : Regular (fun _ => a)
  /-- Upper left entry. -/
  | X (i : I) : Regular (fun M => (M i).1.1)
  /-- Upper right entry. -/
  | Y (i : I) : Regular (fun M => (M i).2.1)
  /-- Lower left entry. -/
  | Z (i : I) : Regular (fun M => (M i).1.2)
  /-- Lower right entry. -/
  | W (i : I) : Regular (fun M => (M i).2.2)
  /-- Pointwise sum. -/
  | add {f g : (I → Mat K) → K} : Regular f → Regular g → Regular (fun M => f M + g M)
  /-- Pointwise product. -/
  | mul {f g : (I → Mat K) → K} : Regular f → Regular g → Regular (fun M => f M * g M)

namespace Regular

variable {f g : (I → Mat K) → K}

/-- Pointwise negation. -/
theorem neg (hf : Regular f) : Regular (fun M => - f M) := by
  simpa only [neg_one_mul] using (const (-1)).mul hf

/-- Pointwise difference. -/
theorem sub (hf : Regular f) (hg : Regular g) : Regular (fun M => f M - g M) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Natural powers. -/
theorem pow (hf : Regular f) (n : ℕ) : Regular (fun M => f M ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (const (I := I) (1 : K))
  | succ n ih => simpa only [pow_succ] using ih.mul hf

/-- Finite sums of regular functions. -/
theorem sum {A : Type} (s : Finset A) (u : A → (I → Mat K) → K)
    (h : ∀ a ∈ s, Regular (u a)) : Regular (fun M => ∑ a ∈ s, u a M) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (const (I := I) (0 : K))
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using
      (h a (Finset.mem_insert_self ..)).add (ih (fun b hb => h b (Finset.mem_insert_of_mem hb)))

/-- Finite products of regular functions. -/
theorem prod {A : Type} (s : Finset A) (u : A → (I → Mat K) → K)
    (h : ∀ a ∈ s, Regular (u a)) : Regular (fun M => ∏ a ∈ s, u a M) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (const (I := I) (1 : K))
  | @insert a s ha ih =>
    simpa only [Finset.prod_insert ha] using
      (h a (Finset.mem_insert_self ..)).mul (ih (fun b hb => h b (Finset.mem_insert_of_mem hb)))

end Regular

end OddZeta.V3.Elliptic

#lint+ docBlameThm
