module

import Batteries.Tactic.Lint
public import OddZeta.V3.WindowSharp
import Mathlib.Tactic.Ring

/-! # Finitely many optimal windows for a fixed multiplier · v3.0.0

Every target in the independent list can be a rational function of
the observations with coefficients in the starting field. The exceptional
set bounding all successful windows is independent of that list.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.EulerWindow

open Polynomial Finset IntermediateField Obstruction

variable {K ι τ : Type} [Field K] [CharZero K] [Algebra K ℂ]
  {S : Finset ι} {r d : ι → ℕ} {x : ι → K} {s : ℕ}

local notation "φ₀" => algebraMap K ℂ

/-- Any successful odd-step window of the extremal length. The target list
may even change with the window, provided pi is recovered as well. -/
def optimal (s : ℕ) (S : Finset ι) (r d : ι → ℕ) (x : ι → K) (A B : K[X]) :
    Set (ℕ × ℕ) :=
  {p | Odd p.2 ∧ ∃ v z : Fin (Width s S r d) → ℂ,
    Samples s S r d x A B p.1 p.2 v ∧ AlgebraicIndependent K z ∧
      (∀ i, z i ∈ adjoin K (Set.range v)) ∧ (Real.pi : ℂ) ∈ adjoin K (Set.range v)}

omit [CharZero K] in
/-- The analytic disk condition alone suffices for the finite splitting. -/
theorem split_multiplier (hdisk : ∀ i ∈ S, ‖φ₀ (x i)‖ < 1)
    (s : ℕ) (r d : ι → ℕ) (B : K[X]) :
    ∃ U T : K[X], B = grid S r d x * U + circle K s * T := by
  have he (i) (hi : i ∈ S) : x i ^ 2 ≠ (-1 : K) ^ r i := by
    intro h
    have h1 := congrArg (fun y : K => ‖φ₀ y‖) h
    simp only [map_pow, map_neg, map_one, norm_pow, norm_neg, norm_one, one_pow] at h1
    exact (pow_lt_one₀ (norm_nonneg _) (hdisk i hi) (by decide : 2 ≠ 0)).ne h1
  obtain ⟨T,U,h⟩ := circle_coprime he s d
  refine ⟨U * B,T * B,?_⟩
  calc
    B = (T * circle K s + U * grid S r d x) * B := by rw [h,one_mul]
    _ = _ := by ring

/-- An obstruction valid for all fixed interior and circular multipliers
implies finiteness for any single original quotient. -/
theorem finite_optimal (hr : ∀ i ∈ S, 0 < r i) (hx : ∀ i ∈ S, x i ≠ 0)
    (hsep : Separated S r x 1) (hd : ∀ i ∈ S, d i ≤ s)
    (hdisk : ∀ i ∈ S, ‖φ₀ (x i)‖ < 1) (hs : 1 < s)
    (hfin : ∀ U T, Set.Finite (successes S r d (φ₀ ∘ x) s U T))
    (A B : K[X]) : Set.Finite (optimal s S r d x A B) := by
  obtain ⟨U,T,he⟩ := split_multiplier hdisk s r d B
  apply (hfin (U.map φ₀) (T.map φ₀)).subset
  rintro p ⟨hh,v,z,hv,hz,hzv,hp⟩
  exact ⟨hh, forces hr hx hsep hd hdisk hs he hv hz (Fintype.card_fin _) hzv hp⟩

/-- Prime grids of arbitrary positive lengths and multiplicities. -/
theorem finite_prime_windows {S : Finset ℕ} {r d N : ℕ → ℕ}
    (hs : 4 ≤ s) (hne : S.Nonempty) (hp : ∀ i ∈ S, Nat.Prime i)
    (hn : ∀ i ∈ S, 0 < N i) (hr : ∀ i ∈ S, 0 < r i) (hd : ∀ i ∈ S, 0 < d i)
    (hd' : ∀ i ∈ S, d i ≤ s) (A B : K[X]) :
    Set.Finite (optimal s S r d (primePoint K N) A B) := by
  have hx : φ₀ ∘ primePoint K N = primePoint ℂ N := by funext i; simp [primePoint]
  refine finite_optimal hr (prime_ne_zero hp N) (prime_separated hp hn hr (by decide))
    hd' ?_ (by omega) ?_ A B
  · intro i hi
    simp only [primePoint, map_inv₀, map_pow, map_natCast, norm_inv, norm_pow,
      Complex.norm_natCast]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by exact_mod_cast (hp i hi).one_lt) (hn i hi).ne')
  · rw [hx]
    exact finite_primes hs hne hp hn hr hd

/-- Rational points in the open unit interval with arbitrary multiplicities. -/
theorem finite_point_windows {q : ι → ℚ} (hs : 4 ≤ s) (hne : S.Nonempty)
    (hx : ∀ i ∈ S, 0 < q i) (hx' : ∀ i ∈ S, q i < 1) (hi : Set.InjOn q (S : Set ι))
    (hd : ∀ i ∈ S, 0 < d i) (hd' : ∀ i ∈ S, d i ≤ s) (A B : K[X]) :
    Set.Finite (optimal s S (fun _ => 1) d (fun i => (q i : K)) A B) := by
  have he : φ₀ ∘ (fun i => (q i : K)) = fun i => (q i : ℂ) := by funext i; simp
  have h0 : ∀ i ∈ S, (q i : K) ≠ 0 := fun i h => by exact_mod_cast (hx i h).ne'
  have hsep : Separated S (fun _ => 1) (fun i => (q i : K)) 1 := by
    intro i hi' j hj hij e
    simp only [pow_one] at e
    exact hij (hi hi' hj (by exact_mod_cast e.symm))
  refine finite_optimal (fun _ _ => by decide) h0 hsep hd' ?_ (by omega) ?_ A B
  · intro i h
    rw [map_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by exact_mod_cast hx i h)]
    exact_mod_cast hx' i h
  · rw [he]
    exact finite_rational hs hne hx hx' hi hd

end OddZeta.V3.Quotient.EulerWindow

#lint+ docBlameThm
