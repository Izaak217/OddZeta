module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixFractions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixCertificate · v3.0.0

A common certificate for selected real and integer blocks.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

open Asym.Ray

variable {ι : Type} [Fintype ι] {l : ι → Coordinate}
    {G : Finset (Option ι × Option ι)} {S : Finset Nat.Primes}
    {X ε : ℝ} {D : ℕ} {P : ι → ℕ} {z : ℕ × (ι → ℤ)}

/-- Joint certificate for the actual integer row and its signed corrections,
on a real block with both extremal rates, exact parts and height tests. -/
structure Certificate (G : Finset (Option ι × Option ι)) (S : Finset Nat.Primes)
    (l : ι → Coordinate) (X : ℝ) (D : ℕ) (P : ι → ℕ) (ε : ℝ)
    (z : ℕ × (ι → ℤ)) : Prop where
  /-- Positive row index. -/
  positive : 0 < z.1
  /-- The half-open real block. -/
  block : X ≤ z.1 ∧ (z.1:ℝ) < 2*X
  /-- Exact prescribed part of the index. -/
  part : sPart S z.1 = D
  /-- All requested edges on the same row. -/
  edges : coprimeOn G z.1 (fun i => (z.2 i).natAbs)
  /-- Sharp product bounds. -/
  product :
    localMass D P/X * X^(-ε) < (∏ i, |values l z.1 i 0 - z.2 i|) ∧
      (∏ i, |values l z.1 i 0 - z.2 i|) ≤ localMass D P/X * X^ε
  /-- Each individual coordinate has both bounds, the nearest correction,
  the prescribed part and the denominator tests. -/
  coordinate : ∀ i, z.2 i = round (values l z.1 i 0) ∧ z.2 i ≠ 0 ∧
      sPart S (z.2 i).natAbs = P i ∧
      (localMass D P/X)^(1/(Fintype.card ι:ℝ)) * X^(-ε) < |values l z.1 i 0 - z.2 i| ∧
      |values l z.1 i 0 - z.2 i| ≤ (localMass D P/X)^(1/(Fintype.card ι:ℝ)) * X^ε ∧
      band ⌈X⌉₊ (denominator (l i) z.1 (z.2 i)) (heightCenter (l i) z.1) ∧
      0 < denominator (l i) z.1 (z.2 i) ∧
      |Real.log (denominator (l i) z.1 (z.2 i))/z.1 - heightRate (l i)| < ε

/-- A requested index edge proves reduction for the ordinary fraction. -/
theorem Certificate.ordinary (h : Certificate G S l X D P ε z) {i : ι} {x : ℝ}
    (hi : l i = .inr x) (he : (none,some i) ∈ G ∨ (some i,none) ∈ G) :
    (corrected (l i) z.1 0 (z.2 i)).den = z.1 := by
  rw [hi]
  exact ordinary_den h.positive h.edges he x 0

/-- Read the simultaneous denominator statement directly on the corrected
grid fraction. -/
theorem Certificate.grid (h : Certificate G S l X D P ε z) {i : ι}
    {p : Nat.Primes} {k : {k : ℕ // 0 < k}} (hi : l i = .inl (p,k)) :
    let q := (corrected (l i) z.1 0 (z.2 i)).den
    band ⌈X⌉₊ q (SingleRow.center (k.val+3) p.val z.1) ∧ 0 < q ∧
      |Real.log q/z.1 - (((k.val+3:ℕ):ℝ)*p.val + binRate p.val +
        SingleRow.overlapRate p.val)| < ε := by
  have hc := (h.coordinate i).2.2.2.2.2
  rw [hi] at hc ⊢
  exact hc

/-- The individual bounds are the scaled approximation errors of the
actual corrected fractions. -/
theorem Certificate.normalized (h : Certificate G S l X D P ε z) (i : ι) :
    let E := scale (l i) z.1 * |target (l i) - (corrected (l i) z.1 0 (z.2 i):ℝ)|
    (localMass D P/X)^(1/(Fintype.card ι:ℝ)) * X^(-ε) < E ∧
      E ≤ (localMass D P/X)^(1/(Fintype.card ι:ℝ)) * X^ε := by
  obtain ⟨_,_,_,hl,hu,_⟩ := h.coordinate i
  rw [← error_eq _ h.positive]
  exact ⟨hl,hu⟩

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
