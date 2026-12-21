module

import Batteries.Tactic.Lint
public import OddZeta.V3.CMProbe

import Mathlib.Tactic.ByContra

/-! # Simultaneous CM separation · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.CM

open Period
variable {K Γ I B : Type} [Field K] [Group Γ]

/-- Pure powers of a pair of eigencharacters. -/
theorem line_mul (x y : Γ →* Kˣ) (i : ℤ) (g h : Γ) :
    line (x (g*h)) (y (g*h)) i = line (x g) (y g) i * line (x h) (y h) i := by
  cases i <;> simp [line,mul_pow]

namespace Lines

variable (A : Lines Γ K)

/-- Character in a block of the two CM systems. -/
def chi (l : I → ℤ × ℤ) (i : I) (g : Γ) : K :=
  ↑(line (A.x g) (A.y g) (l i).1 * line (A.u g) (A.v g) (l i).2)

/-- Diagonal entries in a graded Tate coefficient system. -/
def diag (w : B → ℤ) (b : B) (g : Γ) : K := ↑(A.t g ^ w b)

/-- The signed characters are multiplicative. -/
theorem mult (l : I → ℤ × ℤ) (i : I) (g h : Γ) :
    A.chi l i (g*h) = A.chi l i g * A.chi l i h := by
  simp only [chi,line_mul,Units.val_mul]
  exact mul_mul_mul_comm _ _ _ _

variable {A} [CharZero K] {H : Subgroup Γ}

/-- Joint separation, including all diagonal terms of the old system. -/
theorem distinct (P : A.Probe H 5) (Q : A.Probe H 7) {l : I → ℤ × ℤ}
    (hl : Function.Injective l) (w : B → ℤ) :
    Separate H (A.chi l) (A.diag w) := by
  intro i j hij b k
  by_contra! same
  apply hij
  apply hl
  refine P.separate Q (m := w b) (n := w k) fun g hg => ?_
  apply Units.ext
  exact same g hg

variable [Fintype I] [Fintype B] [LinearOrder B] {r : Γ → B → K}

/-- CM twists with every graded piece of the old row, in the order used
by the fixed line test. -/
theorem cyclic (P : A.Probe H 5) (Q : A.Probe H 7) {l : I → ℤ × ℤ}
    (hl : Function.Injective l) {w : B → ℤ} (T : Flag r (A.diag w)) (old : Cyclic H r) :
    Cyclic H (fun g (j : B × I) => r g j.1 * A.chi l j.2 g) := by
  have f := CM.cyclic T old (A.mult l)
    (fun i g => Units.ne_zero _) (distinct P Q hl w)
  rw [Cyclic,total_iff]
  intro c hc j
  apply (total_iff _).mp f (fun k => c (k.2,k.1)) _ (j.2,j.1)
  intro h
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  have e := hc h
  rw [Fintype.sum_prod_type] at e
  simpa only [row,mul_comm] using e

end Lines

end OddZeta.V3.CM

#lint+ docBlameThm
