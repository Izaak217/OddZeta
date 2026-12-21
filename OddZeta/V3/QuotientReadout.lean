module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientJets
public import OddZeta.V3.QuotientPrimes
public import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientReadout · v3.0.0

Actual coefficient observations, the harmonic and circle subtractions, and the
interior inverse. The inverse is a fixed linear map on d observations. The circle
subtraction is an explicit input, with no assertion here that the circle constants
alone have already been determined from a prescribed number of rows.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient

open Polynomial Finset

variable {F ι : Type*} [Field F] [CharZero F]
variable {S : Finset ι} {r d : ι → ℕ} {c : ι → F} {h : ℕ}

/-- A finite observation vector after the prefix, harmonic and circle corrections. -/
def isolated (H K B U : F[X]) (s M b h : ℕ) (j : Fin H.natDegree) : F :=
  let n := b + j.val * h
  corrected (circle F s * H) K B s M n - K.eval 1 * harmonic F s M -
    residual (circle F s) (U * input F s M) n

/-- A linear operation on the isolated observations, independent of M. -/
def decode (hr : ∀ i ∈ S, 0 < r i) (hc : ∀ i ∈ S, c i ≠ 0)
    (hd : 0 < ∑ i ∈ S, r i * d i) (hh : 0 < h) (hs : Separated S r c h)
    (hcop : ∀ i ∈ S, h.Coprime (r i)) (b : ℕ) (V : F[X]) :
    (Fin (grid S r d c).natDegree → F) →ₗ[F] F[X] :=
  let H := grid S r d c
  (modByMonicHom H).comp ((LinearMap.mulLeft F V).comp
    ((degreeLT F H.natDegree).subtype.comp (gridEquiv hr hc hd hh hs hcop b).symm.toLinearMap))

/-- The d actual corrected samples determine the entire input class. The cutoff
only has to reach the last of those d positions. -/
theorem decode_exact (hr : ∀ i ∈ S, 0 < r i) (hc : ∀ i ∈ S, c i ≠ 0)
    (hd : 0 < ∑ i ∈ S, r i * d i) (hh : 0 < h) (hs : Separated S r c h)
    (hcop : ∀ i ∈ S, h.Coprime (r i)) (b s M : ℕ) {B U T V : F[X]}
    (he : B = grid S r d c * U + circle F s * T) (hv : grid S r d c ∣ V * T - 1)
    (K : F[X]) (hm : b + ((∑ i ∈ S, r i * d i) - 1) * h ≤ M) :
    decode hr hc hd hh hs hcop b V (isolated (grid S r d c) K B U s M b h) =
      input F s M %ₘ grid S r d c := by
  have hvec : isolated (grid S r d c) K B U s M b h =
      (fun j : Fin (grid S r d c).natDegree =>
        residual (grid S r d c) (T * input F s M) (b + j.val * h)) := by
    funext j
    have hj := j.isLt.trans_eq (grid_degree hr d c)
    have hn : b + j.val * h ≤ M :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _).trans hm
    dsimp only [isolated]
    rw [channels (circle_monic s) (grid_monic hr d c) (circle_zero s)
      (grid_nonzero hr hc d) he K s M _ hn]
    ring
  rw [hvec]
  exact recover_class hr hc hd hh hs hcop b hv (input F s M)

/-- Fixed row recovering one truncated Lerch sum from the d interior observations. -/
def lerchRow (hr : ∀ i ∈ S, 0 < r i) (hc : ∀ i ∈ S, c i ≠ 0)
    (hd : 0 < ∑ i ∈ S, r i * d i) (hh : 0 < h) (hs : Separated S r c h)
    (hcop : ∀ i ∈ S, h.Coprime (r i)) (b s : ℕ) (V : F[X]) (i : ι) (t j : ℕ) :
    (Fin (grid S r d c).natDegree → F) →ₗ[F] F :=
  (r i : F) ^ (s - j) • (moment (r i) t j (c i)).comp (decode hr hc hd hh hs hcop b V)

/-- The finite readout identity for every orbit, residue and derivative layer. -/
theorem lerchRow_exact (hr : ∀ i ∈ S, 0 < r i) (hc : ∀ i ∈ S, c i ≠ 0)
    (hd : 0 < ∑ i ∈ S, r i * d i) (hh : 0 < h) (hs : Separated S r c h)
    (hcop : ∀ i ∈ S, h.Coprime (r i)) (b s M : ℕ) {B U T V : F[X]}
    (he : B = grid S r d c * U + circle F s * T) (hv : grid S r d c ∣ V * T - 1)
    (K : F[X]) (hm : b + ((∑ i ∈ S, r i * d i) - 1) * h ≤ M)
    {i : ι} {t j : ℕ} (hi : i ∈ S) (ht : t < r i) (hj : j < d i) (hk : j ≤ s) :
    lerchRow hr hc hd hh hs hcop b s V i t j (isolated (grid S r d c) K B U s M b h) =
      partialPhi (c i) (s - j) (r i) t M := by
  rw [lerchRow, LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply,
    decode_exact hr hc hd hh hs hcop b s M he hv K hm, grid_moment hi ht hj hk]

/-- Channel polynomials and the inverse multiplier exist simultaneously for all
the admissible progressions of the prime grid whenever B is a unit modulo H. -/
theorem prime_channels {S : Finset ℕ} {N : ℕ → ℕ}
    (hp : ∀ p ∈ S, Nat.Prime p) (hn : ∀ p ∈ S, 0 < N p)
    (r d : ℕ → ℕ) (s : ℕ) {B : F[X]} (hb : IsCoprime B (grid S r d (primePoint F N))) :
    let H := grid S r d (primePoint F N)
    ∃ U T V : F[X], B = H * U + circle F s * T ∧ H ∣ V * T - 1 := by
  intro H
  obtain ⟨U, T, he⟩ := channels_exist
    (circle_coprime (prime_circle (F := F) hp hn r) s d) B
  obtain ⟨V, hv⟩ := channel_inverse he hb
  exact ⟨U, T, V, he, hv⟩

end OddZeta.V3.Quotient

#lint+ docBlameThm
