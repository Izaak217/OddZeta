module

import Batteries.Tactic.Lint
public import OddZeta.V3.CMLine
public import OddZeta.V3.CMLocal
public import OddZeta.V3.CMCyclic

import Mathlib.Tactic.NormNum

/-! # Two good primes on each finite restriction · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.CM


variable {K Γ : Type} [Field K] [Group Γ]

/-- The characters on the two pairs of CM lines and on the Tate line. -/
structure Lines (Γ K : Type) [Field K] [Group Γ] where
  /-- The order-four eigenline. -/
  x : Γ →* Kˣ
  /-- Its conjugate. -/
  y : Γ →* Kˣ
  /-- The order-three eigenline. -/
  u : Γ →* Kˣ
  /-- Its conjugate. -/
  v : Γ →* Kˣ
  /-- Tate character. -/
  t : Γ →* Kˣ

namespace Lines
variable (A : Lines Γ K)

/-- Finite-extension data at one rational prime. Only the CM systems
and the Tate line are required to be unramified at the test prime. -/
structure Probe (H : Subgroup Γ) (p : ℕ) where
  /-- An element over Frobenius. -/
  g : H
  /-- Frobenius data for the first curve. -/
  left : Local p true (A.x g) (A.y g)
  /-- Frobenius data for the second curve. -/
  right : Local p false (A.u g) (A.v g)
  /-- Conjugation of the algebraic eigenvalues, on a common field. -/
  c : Kˣ →* Kˣ
  /-- The first pair is conjugate. -/
  cx : c (A.x g) = A.y g
  /-- Conjugation on the other line. -/
  cy : c (A.y g) = A.x g
  /-- The second pair is conjugate. -/
  cu : c (A.u g) = A.v g
  /-- Conjugation on the remaining line. -/
  cv : c (A.v g) = A.u g
  /-- Tate values are rational. -/
  ct : c (A.t g) = A.t g

/-- The signed character twisted by a graded line. -/
def atPlace (g : Γ) (i : ℤ × ℤ) (w : ℤ) :=
  twist (A.x g) (A.y g) (A.u g) (A.v g) (A.t g) i.1 i.2 w

variable {A} {H : Subgroup Γ} {p : ℕ}

/-- Quotient by the conjugate and square to remove all finite signs. -/
theorem Probe.norm (P : A.Probe H p) {i j : ℤ × ℤ} {m n : ℤ}
    (h : A.atPlace P.g i m = A.atPlace P.g j n) :
    ((A.x P.g / A.y P.g)^2)^i.1 * ((A.u P.g / A.v P.g)^2)^i.2 =
    ((A.x P.g / A.y P.g)^2)^j.1 * ((A.u P.g / A.v P.g)^2)^j.2 := by
  have e := congrArg (fun t : Kˣ => t / P.c t) h
  simp only [atPlace,ratio_twist P.c _ _ _ _ _ P.cx P.cy P.cu P.cv P.ct] at e
  have flip (x : Kˣ) (k : ℤ) : (x^k)^2 = (x^2)^k := by
    calc
      (x^k)^2 = x^(k*(2:ℤ)) := by rw [zpow_mul]; norm_num
      _ = x^((2:ℤ)*k) := by rw [mul_comm]
      _ = _ := by rw [zpow_mul]; norm_num
  rw [← flip,← flip,← flip,← flip,← mul_pow,← mul_pow,e]

/-- Squares of a nontorsion ratio still distinguish all integral exponents. -/
theorem squared (x : Kˣ) (h : Function.Injective (fun i : ℤ => x^i)) :
    Function.Injective (fun i : ℤ => (x^2)^i) := by
  intro i j he
  apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
  apply h
  norm_num [zpow_mul] at he ⊢
  exact he

variable [CharZero K]

/-- The two good places distinguish every pair of signed labels,
independently of any Tate weights. -/
theorem Probe.separate (P : A.Probe H 5) (Q : A.Probe H 7) {i j : ℤ × ℤ} {m n : ℤ}
    (h : ∀ g ∈ H, A.atPlace g i m = A.atPlace g j n) : i = j := by
  have hx := P.norm (h P.g P.g.property)
  have hu := Q.norm (h Q.g Q.g.property)
  rw [P.right.equal traces.2.1, one_zpow,one_zpow,mul_one,mul_one] at hx
  rw [Q.left.equal traces.2.2.1, one_zpow,one_zpow,one_mul,one_mul] at hu
  exact Prod.ext
    (squared _ (P.left.injective (Or.inl ⟨rfl,rfl⟩)) hx)
    (squared _ (Q.right.injective (Or.inr ⟨rfl,rfl⟩)) hu)

end Lines

end OddZeta.V3.CM

#lint+ docBlameThm
