module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientExtract
public import OddZeta.V3.QuotientEven
public import OddZeta.V3.QuotientPrimes
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientCritical · v3.0.0

Shift windows §4 and uniform quotients §5.2. For positive rational
points select a largest point. For prime grids select one prime and
use prime divisibility, even when all lengths are even. In both cases
the finite inverse and rational-coordinate separation rule out an
unbounded sequence of successful steps under the indicated jet data.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Obstruction

open Polynomial Finset

variable {F : Type*} [Field F]

variable {ι : Type*} [Fintype ι] {m s : ℕ} {x : ι → ℚ} {r : ι → ℕ} {k : ι}

/-- For rational points of length one, maximal damping gives triangularity
even if products of the damping factors coincide. -/
theorem rational_triangular (hx : ∀ i, 0 < x i) (hk : x k < 1) (hmax : ∀ i, x i ≤ x k) :
    Triangular m x (fun _ => 1) k := by
  intro j p he
  refine ⟨(pow_le_pow_iff_right_of_lt_one₀ (hx k) hk).mp ?_, fun _ _ => rfl⟩
  rw [← he, base, ← prod_pow_eq_pow_sum]
  exact prod_le_prod₀ (fun i _ => pow_nonneg (hx i).le _)
    (fun i _ => pow_le_pow_left₀ (hx i).le (hmax i) _)

/-- Equality to a power of a single reciprocal prime forces every active
factor to belong to that prime. Multiple copies are allowed. -/
theorem prime_triangular {p : ι → ℕ} {N r : ℕ → ℕ}
    (hp : ∀ i, Nat.Prime (p i)) (hn : ∀ i, 0 < N (p i)) (k : ι) :
    Triangular m (fun i => primePoint ℚ N (p i)) (fun i => r (p i)) k := by
  intro j q he
  simp only [base, primePoint, inv_pow, prod_inv_distrib, inv_inj, ← pow_mul] at he
  have hnat : ∏ i, p i ^ (N (p i) * weight (q i)) = p k ^ (N (p k) * j) := by
    exact_mod_cast he
  have hact : ∀ i, 0 < weight (q i) → p i = p k := by
    intro i hi
    apply Nat.prime_eq_prime_of_dvd_pow (m := N (p k) * j) (hp i) (hp k)
    rw [← hnat]
    exact (dvd_pow_self (p i) (Nat.mul_pos (hn i) hi).ne').trans
      (dvd_prod_of_mem _ (mem_univ i))
  refine ⟨?_, fun i hi => congrArg r (hact i hi)⟩
  have hs : ∏ i, p i ^ (N (p i) * weight (q i)) =
      p k ^ (N (p k) * ∑ i, weight (q i)) := by
    rw [mul_sum, ← prod_pow_eq_pow_sum]
    apply prod_congr rfl
    intro i _
    by_cases hi : weight (q i) = 0
    · simp [hi]
    rw [hact i (Nat.pos_of_ne_zero hi)]
  have ht := (pow_right_strictMono₀ (hp k).one_lt).injective (hs.symm.trans hnat)
  exact (Nat.eq_of_mul_eq_mul_left (hn k) ht).le

variable [CharZero F] [DecidableEq ι] {h : ℕ → ℕ} {U : ℕ → F[X]}

open Filter

/-- Separation of finitely many successive shifts at a chosen orbit. -/
theorem extract_product (hh : Tendsto h atTop atTop) (hx : ∀ i, 0 < x i)
    (ht : Triangular m x r k) (hu : Moving h U) {V : F[X]}
    (he : ∀ᶠ n in atTop, ∃ Q ∈ short s (circle F m) V,
      circle F m ∣ product r (fun i => (x i : F) ^ h n) * Q - U n) :
    ∀ᶠ n in atTop, ∀ j < 4 * m, X ^ (r k * j) * U n ∈ short s (circle F m) V :=
  (separate_product hh hx hu V he).mono (fun _ hn => extract ht hn)

/-- No unbounded sequence of steps satisfies the short equations with
an odd length and a unit target. -/
theorem unbounded_odd (hh : Tendsto h atTop atTop) (hs : 4 ≤ s)
    (hx : ∀ i, 0 < x i) (ht : Triangular (s - 1) x r k) (hr : Odd (r k))
    (hu : Moving h U)
    (he : ∀ᶠ n in atTop, (∃ L, circle F (s - 1) ∣ L * U n - 1) ∧
      ∃ Q : F[X], Q.natDegree ≤ s ∧
        circle F (s - 1) ∣ product r (fun i => (x i : F) ^ h n) * Q - U n) : False := by
  have hz : ∀ᶠ n in atTop, ∃ Q ∈ short s (circle F (s - 1)) 0,
      circle F (s - 1) ∣ product r (fun i => (x i : F) ^ h n) * Q - U n := by
    filter_upwards [he] with n hn
    obtain ⟨Q, hq, hd⟩ := hn.2
    exact ⟨Q, ⟨Q, 0, hq, by simp⟩, hd⟩
  obtain ⟨n, ⟨⟨L, hl⟩, _⟩, hm⟩ := (he.and (extract_product hh hx ht hu hz)).exists
  exact odd_impossible hr hs hl (fun j hj => hm j (by omega))

/-- Rational lengths-one case, with arbitrary multiplicative relations
and an arbitrary number of repeated points. -/
theorem unbounded_rational [Nonempty ι] (hh : Tendsto h atTop atTop) (hs : 4 ≤ s)
    (hx : ∀ i, 0 < x i) (hx' : ∀ i, x i < 1) (hu : Moving h U)
    (he : ∀ᶠ n in atTop, (∃ L, circle F (s - 1) ∣ L * U n - 1) ∧
      ∃ Q : F[X], Q.natDegree ≤ s ∧
        circle F (s - 1) ∣ product (fun _ => 1) (fun i => (x i : F) ^ h n) * Q - U n) :
    False := by
  obtain ⟨k, _, hk⟩ := exists_max_image univ x univ_nonempty
  exact unbounded_odd hh hs hx (rational_triangular hx (hx' k) (fun i => hk i (mem_univ _)))
    odd_one hu he

/-- The even orbit contradiction, allowing a single fixed top-layer vector.
The common factor L and normalization scalar may depend on n. -/
theorem unbounded_even (hh : Tendsto h atTop atTop) (hs : 4 ≤ s)
    (hx : ∀ i, 0 < x i) (ht : Triangular s x r k) (hr : Even (r k)) (hr0 : 0 < r k)
    (hu : Moving h U) (B : F[X])
    (he : ∀ᶠ n in atTop, (∃ L : F[X], ∃ a : F, circle F 1 ∣ L * U n - X ∧
        circle F 1 ∣ L * B - C a) ∧
      ∃ Q ∈ short s (circle F s) (circle F (s - 1) * B),
        circle F s ∣ product r (fun i => (x i : F) ^ h n) * Q - U n) : False := by
  have hz := extract_product hh hx ht hu (he.mono (fun _ hn => hn.2))
  obtain ⟨n, ⟨⟨L, a, hl, hb⟩, _⟩, hm⟩ := (he.and hz).exists
  exact even_impossible hr hr0 hs hl hb (fun j hj => hm j (by omega))

end OddZeta.V3.Quotient.Obstruction

#lint+ docBlameThm
