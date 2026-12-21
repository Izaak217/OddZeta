module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientMinorLocal
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientMinorObservation · v3.0.0

Uniform quotients §4.2. The transpose of the observation matrix
evaluates polynomials with the operator X∂ at the three residue nodes.
Its kernel consists exactly of polynomials with the prescribed
multiplicities. The proof works in large positive characteristic.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Minor

open Polynomial

variable {F : Type*} [Field F]

variable {s δ u v ℓ : ℕ}

/-- Logarithmic derivative operator without an index shift. -/
def theta (F : Type*) [Field F] : Module.End F F[X] :=
  (LinearMap.mulLeft F X).comp derivative

/-- A single multiplicity lift at a nonzero node, valid below the characteristic. -/
theorem theta_lift {P : F[X]} {a : F} {m : ℕ} (ha : a ≠ 0)
    (hm : 0 < m) (hc : (m : F) ≠ 0) (hp : (X - C a) ^ m ∣ P)
    (ht : (X - C a) ^ m ∣ theta F P) : (X - C a) ^ (m + 1) ∣ P := by
  obtain ⟨Q, rfl⟩ := hp
  change (X - C a) ^ m ∣ X * derivative ((X - C a) ^ m * Q) at ht
  rw [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero,
    mul_one, mul_add] at ht
  have hz := dvd_sub ht (dvd_mul_of_dvd_right (dvd_mul_right ((X - C a) ^ m) (derivative Q)) X)
  rw [add_sub_cancel_right] at hz
  have hd : X - C a ∣ C (m : F) * X * Q := by
    apply (mul_dvd_mul_iff_left (pow_ne_zero (m - 1) (monic_X_sub_C a).ne_zero)).mp
    rw [← pow_succ, Nat.sub_add_cancel hm,
      show (X - C a) ^ (m - 1) * (C (m : F) * X * Q) =
        X * (C (m : F) * (X - C a) ^ (m - 1) * Q) by ring]
    exact hz
  rw [dvd_iff_isRoot, IsRoot.def, eval_mul, eval_mul, eval_X, eval_C] at hd
  rw [pow_succ]
  exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr
    ((mul_eq_zero.mp hd).resolve_left (mul_ne_zero hc ha)))

/-- Euler-jet conditions are equivalent to an ordinary repeated linear divisor. -/
theorem theta_zero {a : F} (ha : a ≠ 0) {d : ℕ}
    (hc : ∀ m, 0 < m → m < d → (m : F) ≠ 0) (P : F[X]) :
    (∀ r < d, ((theta F ^ r) P).eval a = 0) ↔ (X - C a) ^ d ∣ P := by
  induction d generalizing P with
  | zero => simp
  | succ d ih =>
    have hc' : ∀ m, 0 < m → m < d → (m : F) ≠ 0 :=
      fun m hm hd => hc m hm (Nat.lt_succ_of_lt hd)
    constructor
    · intro h
      by_cases hd : d = 0
      · rw [hd, zero_add, pow_one, dvd_iff_isRoot]
        simpa [IsRoot.def] using h 0 (Nat.succ_pos _)
      apply theta_lift ha (Nat.pos_of_ne_zero hd) (hc d (Nat.pos_of_ne_zero hd) (Nat.lt_succ_self _))
      · exact (ih hc' P).mp (fun r hr => h r (Nat.lt_succ_of_lt hr))
      · apply (ih hc' (theta F P)).mp
        intro r hr
        have hv := h (r + 1) (Nat.succ_lt_succ hr)
        rwa [pow_succ, mul_apply_eq_comp] at hv
    · intro hp r hr
      cases r with
      | zero =>
        rw [pow_zero, one_apply_eq_self]
        exact dvd_iff_isRoot.mp ((dvd_pow_self _ (Nat.succ_ne_zero d)).trans hp)
      | succ r =>
        rw [pow_succ, mul_apply_eq_comp]
        apply (ih hc' (theta F P)).mpr _ r (Nat.lt_of_succ_lt_succ hr)
        exact dvd_mul_of_dvd_right (pow_sub_one_dvd_derivative_of_pow_dvd hp) X

/-- Euler derivatives on a power give the observation weights. -/
theorem theta_pow (n j : ℕ) : (theta F ^ j) (X ^ n) = (n : F) ^ j • (X ^ n : F[X]) := by
  have he : theta F (X ^ n) = (n : F) • (X ^ n : F[X]) := by
    change X * derivative (X ^ n) = _
    cases n with
    | zero => simp
    | succ n =>
      rw [derivative_X_pow_succ, mul_left_comm, ← pow_succ', C_mul', Nat.cast_succ]
  induction j with
  | zero => rw [pow_zero, pow_zero, one_apply_eq_self, one_smul]
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, he, smul_smul, pow_succ]

/-- Pairing a vector with a column a^j j^r gives the corresponding Euler jet. -/
theorem theta_sum {n : ℕ} (w : Fin n → F) (a : F) (r : ℕ) :
    ((theta F ^ r) ((degreeLTEquiv F n).symm w).val).eval a =
      ∑ j : Fin n, w j * (a ^ j.val * (j.val : F) ^ r) := by
  change ((theta F ^ r) (∑ j : Fin n, monomial j.val (w j))).eval a = _
  rw [map_sum, eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← C_mul_X_pow_eq_monomial, C_mul', map_smul, theta_pow, eval_smul, eval_smul,
    eval_pow, eval_X, smul_eq_mul, smul_eq_mul]
  ring

/-- The node and power labeling a given observation column. -/
def node {x y : ℕ} (a b : F) : Row x y δ → F × ℕ
  | .inl r => (a, r.val)
  | .inr (.inl r) => (b, r.val)
  | .inr (.inr r) => (1, r.val)

/-- The columns in the full observation matrix, transposed for convenience. -/
def observe (s u v δ : ℕ) (a b : F) :
    (Fin (s + 2) → F) →ₗ[F] (Row (s - u) (s - v) δ → F) :=
  LinearMap.pi fun i =>
    (leval (node a b i).1).comp ((theta F ^ (node a b i).2).comp
      ((degreeLT F (s + 2)).subtype.comp (degreeLTEquiv F (s + 2)).symm.toLinearMap))

/-- The observation map in ordinary power coordinates. -/
theorem observe_apply (a b : F) (w : Fin (s + 2) → F) (i : Row (s - u) (s - v) δ) :
    observe s u v δ a b w i =
      ∑ j : Fin (s + 2), w j * ((node a b i).1 ^ j.val * (j.val : F) ^ (node a b i).2) :=
  theta_sum w _ _

/-- Two different points induce coprime powers of linear factors. -/
theorem distinct_coprime {a b : F} (hab : a ≠ b) (x y : ℕ) :
    IsCoprime ((X - C a) ^ x) ((X - C b) ^ y) :=
  (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab))).pow

/-- Invertibility of the first minor, including the optional node at one. -/
theorem observe_bijective [CharP F ℓ] (h : Split s δ u v) (hℓ : s < ℓ)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (ha1 : a ≠ 1) (hb1 : b ≠ 1) :
    Function.Bijective (observe s u v δ a b) := by
  apply square_bijective
  · obtain ⟨_, _, _, _, _⟩ := h
    simp [Row]
    omega
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  let P := (degreeLTEquiv F (s + 2)).symm w
  have hc : ∀ m, 0 < m → m < s → (m : F) ≠ 0 := by
    intro m hm hms
    simpa using (cast_ne_below (F := F) (hms.trans hℓ) hm).symm
  have hA : (X - C a) ^ (s - u) ∣ P.val := by
    apply (theta_zero ha (fun m hm hlt => hc m hm (hlt.trans_le (Nat.sub_le _ _))) _).mp
    exact fun r hr => congrFun hw (.inl ⟨r, hr⟩)
  have hB : (X - C b) ^ (s - v) ∣ P.val := by
    apply (theta_zero hb (fun m hm hlt => hc m hm (hlt.trans_le (Nat.sub_le _ _))) _).mp
    exact fun r hr => congrFun hw (.inr (.inl ⟨r, hr⟩))
  have hC : (X - C (1 : F)) ^ δ ∣ P.val := by
    have hd := h.one
    have hs := h.order
    apply (theta_zero one_ne_zero (fun m hm hlt => hc m hm (by omega)) _).mp
    exact fun r hr => congrFun hw (.inr (.inr ⟨r, hr⟩))
  have hd := ((distinct_coprime ha1 (s-u) δ).mul_left
    (distinct_coprime hb1 (s-v) δ)).mul_dvd
      ((distinct_coprime hab _ _).mul_dvd hA hB) hC
  apply (degreeLTEquiv F (s + 2)).symm.injective
  rw [map_zero]
  apply Subtype.ext
  change P.val = 0
  by_contra hp
  have hle := natDegree_le_of_dvd hd hp
  have hlt := (natDegree_lt_iff_degree_lt hp).mpr (mem_degreeLT.mp P.property)
  have hA' := ((monic_X_sub_C a).pow (s - u)).ne_zero
  have hB' := ((monic_X_sub_C b).pow (s - v)).ne_zero
  have hC' := ((monic_X_sub_C (1 : F)).pow δ).ne_zero
  rw [natDegree_mul (mul_ne_zero hA' hB') hC', natDegree_mul hA' hB'] at hle
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one] at hle
  obtain ⟨_, _, _, _, _⟩ := h
  omega

end OddZeta.V3.Quotient.Minor

#lint+ docBlameThm
