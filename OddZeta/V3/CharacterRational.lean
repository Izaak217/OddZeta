module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterMarked

/-! # Rational Betti marking before the geometric power projector · v3.0.0

Change of coefficients is required on the entire relative localization
sequence. Commutation on the power endomorphism and normalization of
the ordered quotient determine the image of the marked top generator.
The common normalized lift is then determined by the original cube row.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Cube

variable {N d : ℕ} {K : Type} [Field K] [CharZero K]

/-- Change of coefficients on the ordinary singular localization sequence. -/
structure RationalMap (B : Localization ℚ N d) (D : Localization K N d) where
  /-- Change on the original pair. -/
  send : B.E →+ D.E
  /-- Change on the residue term. -/
  quotient : B.tower.V d →+ D.tower.V d
  /-- The volume generator is preserved. -/
  unit : send B.unit = D.unit
  /-- The cube pairing is defined over the rational numbers. -/
  row : ∀ x, D.row (send x) = (B.row x : K)
  /-- Passage to the residue commutes with coefficient change. -/
  res : ∀ x, D.res (send x) = quotient (B.res x)
  /-- Commutation with the power map on the residue pair. -/
  power : ∀ v, D.tower.P d (quotient v) = quotient (B.tower.P d v)
  /-- The ordered torus quotient is marked rationally. -/
  top : ∀ v, D.tower.top d (quotient v) = (B.tower.top d v : K)

namespace RationalMap

variable {B : Localization ℚ N d} {D : Localization K N d} (T : RationalMap B D)

/-- The marked generator is rational in every coefficient field.
The eigenvalue is an integer, so additivity already suffices. -/
theorem generator (hN : 0 < N) :
    T.quotient (B.tower.filtered hN d).generator = (D.tower.filtered hN d).generator := by
  let A := B.tower.filtered hN d
  let C := D.tower.filtered hN d
  have he : B.tower.P d A.generator = ((N+1 : ℕ) : ℚ) ^ d • A.generator := A.eigen _
  have hf : C.P (T.quotient A.generator) = C.val d • T.quotient A.generator := by
    change D.tower.P d (T.quotient A.generator) =
      ((N+1 : ℕ) : K) ^ d • T.quotient A.generator
    rw [T.power, he, ← Nat.cast_pow, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul,
      Nat.cast_smul_eq_nsmul, map_nsmul]
  refine C.unique (C.fixed hf) (C.idempotent _) ?_
  rw [C.generator_top]
  change D.tower.top d (T.quotient A.generator) = 1
  have ht : B.tower.top d A.generator = 1 := A.generator_top
  rw [T.top, ht, Rat.cast_one]

omit [CharZero K] in
include T in
/-- Normalization of the unit is preserved. -/
theorem one (hB : B.row B.unit = 1) : D.row D.unit = 1 := by
  rw [← T.unit, T.row, hB, Rat.cast_one]

/-- The same Betti top lift works simultaneously for the dyadic and
complex coefficient fields, without choosing a section over either one. -/
theorem lift (hN : 0 < N) (hB : B.row B.unit = 1) (hD : D.row D.unit = 1) :
    T.send (B.ambient hN hB).D.lift = (D.ambient hN hD).D.lift := by
  let x : B.E := (B.ambient hN hB).D.lift
  have hr : B.res x = (B.tower.filtered hN d).generator := (B.ambient hN hB).D.res_lift
  have hb : B.row x = 0 := (B.ambient hN hB).D.row_lift
  have hx : (D.ambient hN hD).D.res (T.send x) = (D.ambient hN hD).D.A.generator := by
    change D.res (T.send x) = (D.tower.filtered hN d).generator
    rw [T.res, hr, T.generator]
  have hq : (D.ambient hN hD).D.row (T.send x) = 0 := by
    change D.row (T.send x) = 0
    rw [T.row, hb, Rat.cast_zero]
  have hl := (D.ambient hN hD).D.change_lift _ hx
  rw [hq, zero_smul, zero_add] at hl
  exact hl

end RationalMap

end OddZeta.V3.Character.Cube

#lint+ docBlameThm
