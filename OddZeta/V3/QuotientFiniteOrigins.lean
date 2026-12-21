module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientOrigins
public import OddZeta.V3.QuotientPrescribe
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientFiniteOrigins · v3.0.0

No fixed multiplier succeeds uniformly at width R, even on the
three indicated residue classes inside one block of 4s consecutive
origins. The starting point and the step are both arbitrary.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window.Origins

open Polynomial Finset

open EulerWindow

variable {s b h n : ℕ} {H U T : ℂ[X]} {γ : ℂ}

/-- A common translation of every observation may be transferred
to the multiplier via the inverse of X in the quotient ring. -/
theorem translate (hH : H.Monic) (h₀ : H.coeff 0 ≠ 0)
    {I : ℂ[X]} (hi : H ∣ X*I-1) (A P : ℂ[X]) (a j : ℕ) :
    residual H (A*P) (a+j) = residual H (I^a*A*P) j := by
  have hd := inverse_power hi (A*P) a
  rw [← residual_congr hH hd, mul_assoc (I^a) A P, mul_left_comm (X^a)]
  exact offset hH h₀ (I^a) (A*P) a j

/-- A joint success at an origin shifted by a is a joint success
at the same unshifted origin for the translated pair of multipliers. -/
theorem required_translate (hH : H.Monic) (h₀ : H.coeff 0 ≠ 0)
    {I J : ℂ[X]} (hi : H ∣ X*I-1) (hj : circle ℂ s ∣ X*J-1)
    (a : ℕ) (hb : Required H U T γ s n (a+b) h) :
    Required H (J^a*U) (I^a*T) γ s n b h := by
  constructor
  · intro Q hQ
    apply hb.1
    intro j
    rw [Nat.add_assoc, translate hH h₀ hi]
    exact hQ j
  intro P Q hPQ
  apply hb.2 P Q
  intro j
  rw [Nat.add_assoc, translate (circle_monic s) (circle_zero s) hj, translate hH h₀ hi]
  exact hPQ j

/-- The inverse images of R observations cannot carry R independent
targets together with pi for each of these 3s origins. -/
theorem block (hH : H.Monic) (h₀ : H.coeff 0 ≠ 0) (hs : 1 < s)
    (hn : n < 2*s + H.natDegree) (U T : ℂ[X]) (γ : ℂ) (a h : ℕ) :
    ∃ i : Fin s, ∃ r : Fin 3, ¬Required H U T γ s n (a+(4*i.val+r.val)) h := by
  cases s with
  | zero => omega
  | succ m =>
    obtain ⟨I,hi⟩ := exists_inverse_X h₀
    obtain ⟨J,hj⟩ := exists_inverse_X (circle_zero (F := ℂ) (m+1))
    by_contra! hc
    have hreq := fun i r => required_translate hH h₀ hi hj a (hc i r)
    exact incompatible hH h₀ hn (fun i => hreq i 0) (fun i => hreq i 1) (fun i => hreq i 2)

variable {K ι : Type} [Field K] [CharZero K] [Algebra K ℂ]
  {S : Finset ι} {r d : ι → ℕ} {x : ι → K}

local notation "φ₀" => algebraMap K ℂ

/-- Arbitrary fixed multipliers fail at width R somewhere among the
3s specified origins, for each starting index a and step h. Success
allows rational functions and even a different independent list at
each pair. No lower bound on the number of interior slots is needed. -/
theorem not_all_optimal (hr : ∀ i ∈ S, 0 < r i) (hx : ∀ i ∈ S, x i ≠ 0)
    (hsep : Separated S r x 1) (hd : ∀ i ∈ S, d i ≤ s)
    (hdisk : ∀ i ∈ S, ‖φ₀ (x i)‖ < 1) (hs : 1 < s)
    (A B : K[X]) (a h : ℕ) :
    ∃ i : Fin s, ∃ t : Fin 3, (a+(4*i.val+t.val),h) ∉ optimal s S r d x A B := by
  obtain ⟨U,T,he⟩ := split_multiplier hdisk s r d B
  have hx' (i) (hi : i ∈ S) : (φ₀ ∘ x) i ≠ 0 :=
    (map_ne_zero_iff φ₀ (algebraMap K ℂ).injective).mpr (hx i hi)
  have hn : Width s S r d < 2*s + (grid S r d (φ₀ ∘ x)).natDegree := by
    rw [grid_degree hr, Width]
    omega
  obtain ⟨i,t,ht⟩ := block (grid_monic hr d _) (grid_nonzero hr hx' d) hs hn
    (U.map φ₀) (T.map φ₀) (φ₀ (A.eval 1 * ((ratio s)⁻¹ : ℚ))) a h
  exact ⟨i,t,fun ho => ht (required_of_optimal hr hx hsep hd hdisk hs he ho)⟩


end OddZeta.V3.Quotient.Window.Origins

#lint+ docBlameThm
