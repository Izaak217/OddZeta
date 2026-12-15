module

import Batteries.Tactic.Lint
public import OddZeta.SearchFactorial
public import OddZeta.SearchIntervals
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchMatrixSearch · v0.3.1

Replacement of all denominator-list row and slope queries by balanced integer matrix products.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

namespace Split

open Kernel PowerSeries Filter

/-- The slope query uses the same matrix as the first two rows. -/
def slopeAt (n u : ℕ) : ℚ :=
  let v := evaluate u n
  v.coeffAt 1 / v.coeffAt 0 - 2/(2*(u:ℚ)+n)

/-- Extract the exact derivative ratio instead of recomputing harmonic sums. -/
theorem slopeAt_eq (n : ℕ) {u : ℕ} (hu : 0 < u) : slopeAt n u = slope n u := by
  have hv := (evaluate_spec hu n).2
  simp only [slopeAt,(hv 1 (by decide)).1,(hv 0 (by decide)).1,slope,
    kernel,coeff_C_mul,first_F n hu]
  have hz := Z_ne n
  have hf := (F_zero_pos n hu).ne'
  field_simp

/-- Both bisections with matrix-produced row and slope values. -/
def trial (b : Box) (x y : ℚ) (s : ℕ) : ℕ × ℕ :=
  Queries.trialWith b s
    (fun n j => 4*(-1:ℚ)^n*((evaluate (j+1) n).rowAt 0-x))
    (fun n j => 12*(-1:ℚ)^n*((evaluate (j+1) n).rowAt 1-y))
    (fun n j => slopeAt n (j+1))

/-- This substitution works on both parities, for arbitrary input values. -/
theorem trial_eq {b : Box} (hb : b.Valid) (x y : ℚ) {s : ℕ} (hs : s < 2) :
    trial b x y s = b.trial x y s := by
  unfold trial
  refine (Queries.trialWith_eq hb hs ?_).1
  intro n j _
  rw [(evaluate_eq (Nat.succ_pos j) n (by decide : 0 ≤ 4)).2,
    (evaluate_eq (Nat.succ_pos j) n (by decide : 1 ≤ 4)).2,slopeAt_eq n (Nat.succ_pos j)]
  exact ⟨rfl,rfl,rfl⟩

/-- Recheck a point using one shared integer matrix. -/
def verify (b : Box) (x y : ℚ) (n u : ℕ) : Bool :=
  if b.Inside n u ∧ n ≤ u ∧ u < 3*n then
    let v := evaluate u n
    let h := ((grid n:ℚ)*v.rowAt 4).den
    decide (((h * sharedMod (grid n) h:ℕ):ℚ) ≤ cutoff n u ∧ v.rowAt 0 = x ∧ v.rowAt 1 = y)
  else false

/-- The full geometric and rational predicates are rechecked exactly. -/
theorem verify_spec {b : Box} (hb : b.Valid) (x y : ℚ) (n u : ℕ) :
    verify b x y n u = true ↔ b.admissible n u = true ∧ row 0 n u = x ∧ row 1 n u = y := by
  rw [verify,Box.admissible,← belowMod_eq,Bool.and_eq_true,decide_eq_true_eq]
  split
  next h =>
    have hu := hb.2.2.1.trans_le h.1.2.2.1
    simp only [h,true_and,belowMod,decide_eq_true_eq,grid_eq,cutoff_eq,
      (evaluate_eq hu n (by decide : 4 ≤ 4)).2,
      (evaluate_eq hu n (by decide : 0 ≤ 4)).2,(evaluate_eq hu n (by decide : 1 ≤ 4)).2]
  next h => simp [h]

/-- Validate the two parity outputs. -/
def inverse (b : Box) (x y : ℚ) : Finset (ℕ × ℕ) :=
  ({trial b x y 0,trial b x y 1} : Finset (ℕ × ℕ)).filter (fun z => verify b x y z.1 z.2)

/-- Both parity outcomes and all rejection tests are preserved. -/
theorem inverse_eq {b : Box} (hb : b.Valid) (x y : ℚ) :
    inverse b x y = b.invert x y := by
  ext z
  rw [inverse,Box.invert,mem_filter,mem_filter,trial_eq hb _ _ (by decide : 0 < 2),
    trial_eq hb _ _ (by decide : 1 < 2),verify_spec hb]

/-- Three complete rational inputs, taken from one corner matrix. -/
def digits (b : Box) (v : Node) : Option (ℤ × ℤ) :=
  let r := 60*v.rowAt 4
  let u := v.coeffAt 4
  let w := v.coeffAt 3
  let D := b.clearing
  readSmall b.primes b.height
    (fun p => ((D:ℤ) % (p:ℤ)^2) * windowResidue p (8+carry b.lo p) r)
    (fun p => windowResidue p (4+carry b.lo p+4) u)
    (fun p => windowResidue p (4+carry b.lo p+3) w)

/-- The same three remainder lists are formed at the corner. -/
theorem digits_eq {b : Box} (hb : b.Valid) :
    digits b (evaluate b.left b.lo) = b.fastDigits := by
  have h := evaluate_eq hb.2.2.1 b.lo (by decide : 4 ≤ 4)
  simp only [digits,Box.fastDigits,h.1,h.2,(evaluate_eq hb.2.2.1 b.lo (by decide : 3 ≤ 4)).1,row]

/-- A single shared matrix for all corner computations, followed by
two-pass recovery and matrix-based rational inversion. -/
def points (b : Box) : Finset (ℕ × ℕ) :=
  let v := evaluate b.left b.lo
  match digits b v with
  | none => ∅
  | some (x,y) =>
    let d := (x:ℚ)/b.clearing
    let e := (y:ℚ)/b.clearing
    inverse b (v.rowAt 0 + v.coeffAt 0*d/4)
      (v.rowAt 1 + (v.coeffAt 1*d + v.coeffAt 0*e)/12)

/-- The integer matrix implementation is extensionally exact for every
valid box, including failed decodings. -/
theorem points_eq {b : Box} (hb : b.Valid) : points b = b.pointsMod := by
  have h := evaluate_eq hb.2.2.1 b.lo (by decide : 0 ≤ 4)
  have g := evaluate_eq hb.2.2.1 b.lo (by decide : 1 ≤ 4)
  simp only [points,Box.pointsMod,digits_eq hb]
  cases b.fastDigits with
  | none => rfl
  | some v =>
    obtain ⟨x,y⟩ := v
    simp only [h.1,h.2,g.1,g.2,inverse_eq hb,Box.invertMod_eq,Box.third,Box.fourth]

/-- Denominator-list implementation using only clipped tiles and balanced
row products. -/
def search (X : ℕ) : Finset (ℕ × ℕ) :=
  (retained X).biUnion fun z => points (cut X z)

/-- Exact equality with the result of the instrumented algorithm for all X. -/
theorem search_eq (X : ℕ) : search X = (Queries.clipped X).1 := by
  simp only [search,Queries.clipped,image_biUnion]
  apply biUnion_congr rfl
  intro z hz
  exact (points_eq (cut_valid hz)).trans (Queries.box_spec _).1.symm

/-- The actual matrix search recovers the exact denominator list in each
sufficiently large block. -/
theorem search_spec :
    ∀ᶠ X : ℕ in atTop, ∀ n N : ℕ, (n,N) ∈ search X ↔
      X ≤ n ∧ n < 2*X ∧ n ≤ N ∧ N < 3*n ∧ (qmin n N:ℚ) ≤ limit n N := by
  simpa only [search_eq] using Queries.clipped_spec

/-- The same matrix and binomial routines compute both corrections for
any supplied anchor. -/
def corrections (n u : ℕ) (m : ℤ) : Finset ℤ :=
  let D := grid n
  let v := evaluate u n
  let W := D * v.rowAt 4
  let L := D / sharedMod D W.den
  candidates L (solve W.num W.den L) m

/-- Exact agreement on every positive start and every signed anchor. -/
theorem corrections_eq (n : ℕ) {u : ℕ} (hu : 0 < u) (m : ℤ) :
    corrections n u m = Search.corrections n u m := by
  rw [← correctionsMod_eq]
  simp only [corrections,correctionsMod,grid_eq,(evaluate_eq hu n (by decide : 4 ≤ 4)).2]

/-- The independent rational anchor evaluated by binary splitting. -/
def rounded (n u : ℕ) : ℤ :=
  round ((grid n:ℚ) * ((evaluate (2*n) n).rowAt 4 - (evaluate u n).rowAt 4))

/-- Exact identification of the independently evaluated rational anchor. -/
theorem rounded_eq {n u : ℕ} (hn : 0 < n) (hu : 0 < u) : rounded n u = anchor n u := by
  rw [rounded,anchor,trialPhase,grid_eq,(evaluate_eq (by omega : 0 < 2*n) n
    (by decide : 4 ≤ 4)).2,(evaluate_eq hu n (by decide : 4 ≤ 4)).2]

/-- At most two outputs, also when the input comes from a false positive. -/
theorem corrections_card (n u : ℕ) (m : ℤ) : (corrections n u m).card ≤ 2 :=
  candidates_card _ _ _

/-- The balanced correction procedure retains all true solutions in the
search wedge using rational arithmetic only. -/
theorem corrections_complete :
    ∀ᶠ n : ℕ in atTop, ∀ u : ℕ, n ≤ u → u < 3*n → ∀ a : ℤ,
      cost n u a ≤ Real.exp ((n:ℝ)/4) → a ∈ corrections n u (rounded n u) := by
  filter_upwards [eventually_gt_atTop (0:ℕ),candidatesAt_complete] with n hn hc
  intro u hu hu' a ha
  rw [corrections_eq n (hn.trans_le hu), rounded_eq hn (hn.trans_le hu)]
  exact hc u hu hu' a ha

end Split

end OddZeta.Search

#lint+ docBlameThm
