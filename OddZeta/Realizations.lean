module

import Batteries.Tactic.Lint
public import OddZeta.TateActions
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Tactic.FunProp

/-! # OddZeta.Realizations · v0.2.0 -/

@[expose] public section

/-! ## Marked radical and root-of-unity towers

The lifts along the positive real interval and the positively oriented
loop are specified by real and complex exponentials. Their second level
is exactly the fourth cover used in the rank calculation.
-/

namespace OddZeta.PrimeLogs

open scoped Real

/-- Endpoint of the positive real lift. -/
noncomputable def posLift (p : Nat.Primes) (n : ℕ) : ℝ :=
  Real.exp (Real.log p.val / ((2 ^ n : ℕ) : ℝ))

/-- The endpoint maps to the prime. -/
theorem posLift_pow (p : Nat.Primes) (n : ℕ) : posLift p n ^ (2 ^ n) = p.val := by
  unfold posLift
  rw [← Real.exp_nat_mul, mul_div_cancel₀ _ (by positivity), Real.exp_log]
  exact_mod_cast p.property.pos

/-- The marked algebraic root of a prime. -/
noncomputable def radical (p : Nat.Primes) (n : ℕ) : AlgNumbers :=
  ⟨(posLift p n : ℂ), mem_algebraicClosure_iff.mpr (by
    apply IsAlgebraic.of_pow (n := 2 ^ n) (by positivity)
    rw [← Complex.ofReal_pow, posLift_pow, Complex.ofReal_natCast]
    exact isAlgebraic_natCast _)⟩

/-- The marked algebraic root of unity. -/
noncomputable def unity (n : ℕ) : AlgNumbers :=
  ⟨Complex.exp (tau / ((2 ^ n : ℕ) : ℂ)), mem_algebraicClosure_iff.mpr (by
    apply IsAlgebraic.of_pow (n := 2 ^ n) (by positivity)
    rw [show Complex.exp (tau / ((2 ^ n : ℕ) : ℂ)) ^ 2 ^ n = 1 from
      (Complex.isPrimitiveRoot_exp _ (by positivity : 2 ^ n ≠ 0)).pow_eq_one]
    exact isAlgebraic_one)⟩

/-- The lifted loop generator is primitive. -/
theorem unity_primitive (n : ℕ) : IsPrimitiveRoot (unity n) (2 ^ n) :=
  IsPrimitiveRoot.of_map_of_injective (f := algebraMap AlgNumbers ℂ)
    (Complex.isPrimitiveRoot_exp _ (by positivity)) (algebraMap AlgNumbers ℂ).injective

/-- Powers of the marked radical. -/
theorem radical_pow (p : Nat.Primes) (n : ℕ) :
    radical p n ^ 2 ^ n = (p.val : AlgNumbers) := by
  apply (algebraMap AlgNumbers ℂ).injective
  rw [map_pow, map_natCast]
  change (posLift p n : ℂ) ^ 2 ^ n = _
  rw [← Complex.ofReal_pow, posLift_pow, Complex.ofReal_natCast]

/-- None of the radicals vanishes. -/
theorem radical_ne (p : Nat.Primes) (n : ℕ) : radical p n ≠ 0 := by
  apply mt (fun h => show (p.val : AlgNumbers) = 0 by
    rw [← radical_pow p n, h, zero_pow (by positivity : 2 ^ n ≠ 0)])
  exact Nat.cast_ne_zero.mpr p.property.ne_zero

/-- Compatibility of successive radical levels. -/
theorem radical_step (p : Nat.Primes) (n : ℕ) :
    radical p (n+1) ^ 2 = radical p n := by
  apply Subtype.ext
  change (posLift p (n+1) : ℂ) ^ 2 = (posLift p n : ℂ)
  rw [← Complex.ofReal_pow]
  apply congrArg Complex.ofReal
  unfold posLift
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  rw [pow_succ]
  field_simp

/-- Compatibility of successive loop generators. -/
theorem unity_step (n : ℕ) : unity (n+1) ^ 2 = unity n := by
  apply Subtype.ext
  change Complex.exp (tau / ((2^(n+1) : ℕ) : ℂ)) ^ 2 =
    Complex.exp (tau / ((2^n : ℕ) : ℂ))
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  rw [pow_succ]
  field_simp

/-- Identification of the positive fourth root, without a sign ambiguity. -/
theorem radical_two (p : Nat.Primes) : radical p 2 = root p := by
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  have he : posLift p 2 = √(√(p.val : ℝ)) := by
    calc
      _ = Real.exp (Real.log (√(√(p.val : ℝ)))) := by
        rw [Real.log_sqrt (by positivity), Real.log_sqrt hp.le]
        unfold posLift
        congr 1
        norm_num
        ring
      _ = _ := Real.exp_log (by positivity)
  apply Subtype.ext
  exact congrArg Complex.ofReal he

/-- Orientation of the fourth-cover deck generator. -/
theorem unity_two : unity 2 = algI := by
  apply Subtype.ext
  change Complex.exp (tau / ((2^2 : ℕ) : ℂ)) = Complex.I
  rw [show tau / ((2^2 : ℕ) : ℂ) = Real.pi / 2 * Complex.I by
    unfold tau
    push_cast
    ring]
  exact Complex.exp_pi_div_two_mul_I

end OddZeta.PrimeLogs

/-! ## Construction of the dyadic path coordinate

Compactness lifts the finite power-cover exponents. Only the level four
action will be used for the rank calculation. -/

namespace OddZeta.PrimeLogs

/-- The deck transformation corresponding to a dyadic exponent. -/
noncomputable def deck (n : ℕ) (a : ℤ_[2]) : AlgNumbers :=
  unity n ^ (PadicInt.toZModPow n a).val

/-- Multiplication of deck transformations adds exponents. -/
theorem deck_add (n : ℕ) (a b : ℤ_[2]) : deck n (a + b) = deck n a * deck n b := by
  unfold deck
  rw [map_add, ZMod.val_add, ← pow_add]
  exact (congrArg (fun m => unity n ^ (_ % m)) (unity_primitive n).eq_orderOf).trans
    (pow_mod_orderOf _ _)

/-- Galois acts on the deck group through the cyclotomic character. -/
theorem deck_galois (n : ℕ) (g : Gamma) (a : ℤ_[2]) :
    g (deck n a) = deck n ((chi g).val * a) := by
  let : IsAlgClosed AlgNumbers := IsAlgClosure.isAlgClosed ℚ
  have hg : g (unity n) = deck n (chi g).val :=
    cyclotomicCharacter.spec 2 (MulSemiringAction.toRingAut Gamma AlgNumbers g) _
      (unity_primitive n).pow_eq_one
  unfold deck at hg ⊢
  rw [map_pow, hg, ← pow_mul, map_mul, ZMod.val_mul]
  symm
  exact (congrArg (fun m => unity n ^ (_ % m)) (unity_primitive n).eq_orderOf).trans
    (pow_mod_orderOf _ _)

/-- Representatives of integral powers reduce to ordinary powers. -/
theorem deck_nat (n k : ℕ) : deck n k = unity n ^ k := by
  unfold deck
  rw [map_natCast, ZMod.val_natCast]
  exact (congrArg (fun m => unity n ^ (k % m)) (unity_primitive n).eq_orderOf).trans
    (pow_mod_orderOf _ _)

/-- Reduction of the deck action along a one-step covering. -/
theorem deck_step (n : ℕ) (a : ℤ_[2]) : deck (n+1) a ^ 2 = deck n a := by
  let j := (PadicInt.toZModPow (n+1) a).val
  have he : (PadicInt.toZModPow n (j : ℤ_[2])) = PadicInt.toZModPow n a := by
    unfold j
    rw [map_natCast, ZMod.natCast_val]
    exact PadicInt.cast_toZModPow n (n+1) (Nat.le_succ n) a
  have hd : deck n j = deck n a := by unfold deck; rw [he]
  rw [← hd, deck_nat]
  change (unity (n+1) ^ j) ^ 2 = _
  rw [← pow_mul, mul_comm, pow_mul, unity_step]

/-- The deck action is faithful modulo the level. -/
theorem deck_eq (n : ℕ) (a b : ℤ_[2]) :
    deck n a = deck n b ↔ PadicInt.toZModPow n a = PadicInt.toZModPow n b := by
  unfold deck
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  exact ZMod.val_injective _ ((unity_primitive n).pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h)

/-- The affine congruence classes are closed in the dyadic integers. -/
theorem deck_closed (n : ℕ) (b : ℤ_[2]) : IsClosed {a | deck n a = deck n b} := by
  have e : {a | deck n a = deck n b} =
      {a : ℤ_[2] | ‖a - b‖ ≤ ((2 : ℕ) : ℝ) ^ (-(n : ℤ))} := by
    ext a
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, PadicInt.norm_le_pow_iff_mem_span_pow,
      ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero, deck_eq]
  rw [e]
  exact isClosed_le (by fun_prop) continuous_const

/-- All lifts of the Galois exponent at one level. -/
def solutions (p : Nat.Primes) (g : Gamma) (n : ℕ) : Set ℤ_[2] :=
  {a | g (radical p n) = deck n a * radical p n}

/-- The ratio of any two conjugate roots is a root of unity. -/
theorem level_nonempty (p : Nat.Primes) (g : Gamma) (n : ℕ) :
    (solutions p g n).Nonempty := by
  have he : (g (radical p n) / radical p n) ^ 2 ^ n = 1 := by
    rw [div_pow, ← map_pow, radical_pow, map_natCast]
    exact div_self (Nat.cast_ne_zero.mpr p.property.ne_zero)
  obtain ⟨k, _, hk⟩ := (unity_primitive n).eq_pow_of_pow_eq_one he
  exact ⟨k, (div_eq_iff (radical_ne p n)).mp (hk.symm.trans (deck_nat n k).symm)⟩

/-- Each solution set is closed. -/
theorem level_closed (p : Nat.Primes) (g : Gamma) (n : ℕ) : IsClosed (solutions p g n) := by
  obtain ⟨b, hb⟩ := level_nonempty p g n
  have e : solutions p g n = {a | deck n a = deck n b} := by
    ext a
    change g (radical p n) = deck n a * radical p n ↔ _
    rw [show g (radical p n) = deck n b * radical p n from hb, Set.mem_ofPred_eq,
      mul_left_inj' (radical_ne p n), eq_comm]
  rw [e]
  exact deck_closed n b

/-- Reduction of the radical equation. -/
theorem level_step (p : Nat.Primes) (g : Gamma) (n : ℕ) :
    solutions p g (n+1) ⊆ solutions p g n := by
  intro a ha
  change g (radical p (n+1)) = deck (n+1) a * radical p (n+1) at ha
  change g (radical p n) = deck n a * radical p n
  rw [← radical_step p n, map_pow, ha, mul_pow, deck_step]

/-- Existence on the full tower. -/
theorem compatible (p : Nat.Primes) (g : Gamma) :
    ∃ a : ℤ_[2], ∀ n, g (radical p n) = deck n a * radical p n := by
  obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (solutions p g) (level_step p g) (level_nonempty p g)
    (level_closed p g 0).isCompact (level_closed p g)
  exact ⟨a, Set.mem_iInter.mp ha⟩

/-- The Kummer coordinate of the positively oriented path. -/
noncomputable def kummer (p : Nat.Primes) (g : Gamma) : ℤ_[2] :=
  Classical.choose (compatible p g)

/-- The defining relation, with no comparison of cohomology assumed. -/
theorem kummer_spec (p : Nat.Primes) (g : Gamma) (n : ℕ) :
    g (radical p n) = deck n (kummer p g) * radical p n :=
  Classical.choose_spec (compatible p g) n

/-- The path coordinate is a dyadic cyclotomic cocycle. -/
theorem kummer_mul (p : Nat.Primes) (g h : Gamma) :
    kummer p (g * h) = kummer p g + (chi g).val * kummer p h := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  apply (deck_eq n _ _).mp
  apply mul_right_cancel₀ (radical_ne p n)
  rw [← kummer_spec, AlgEquiv.mul_apply, kummer_spec p h, map_mul,
    deck_galois, kummer_spec p g, deck_add]
  ac_rfl

end OddZeta.PrimeLogs

/-! ## Passing to the cohomological row

The explicit arithmetic coordinate is computed from the positive radical
tower. Geometry enters only in the admissibility assertion for that row.
The full-rank theorem concerns the tower itself and needs no such assertion.
-/

namespace OddZeta.PrimeLogs

/-- Homology coordinate evaluated at the inverse automorphism. -/
noncomputable def dualEntry (p : Nat.Primes) (g : Gamma) : ℚ_[2] :=
  (kummer p g⁻¹ : ℚ_[2])

/-- The inverse of the character acts on the dual. -/
theorem chi_inv (g : Gamma) : ((chi g⁻¹).val : ℚ_[2]) = tate g := by
  change ((chi g⁻¹).val : ℚ_[2]) = ((chi g).val : ℚ_[2])⁻¹
  apply eq_inv_of_mul_eq_one_left
  rw [← PadicInt.coe_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one]
  exact PadicInt.coe_one

/-- Multiplication in the cohomological coordinates. -/
theorem dual_mul (p : Nat.Primes) (g h : Gamma) :
    dualEntry p (g*h) = dualEntry p h + dualEntry p g * tate h := by
  unfold dualEntry
  rw [mul_inv_rev, kummer_mul, PadicInt.coe_add, PadicInt.coe_mul, chi_inv, mul_comm (tate h)]

/-- The fourth-cover equation follows from the marked towers. -/
theorem dual_fourth (p : Nat.Primes) (a : Gamma) :
    ∃ z : ℤ_[2], dualEntry p a⁻¹ = (z : ℚ_[2]) ∧
      a (root p) = algI ^ (PadicInt.toZModPow 2 z).val * root p := by
  refine ⟨kummer p a, by rw [dualEntry, inv_inv], ?_⟩
  simpa only [radical_two, deck, unity_two] using kummer_spec p a 2

/-- Simultaneous arithmetic matrices on the logarithmic extensions. -/
noncomputable def dualSystem : Triangular Nat.Primes Gamma ℚ_[2] where
  t := tate
  w _ := 1
  b g p := dualEntry p g
  comp g h p := by simpa only [pow_one] using dual_mul p g h

/-- All the power-cover requirements hold, without assuming any geometric
period conjecture or a theorem about the Kummer image. -/
theorem dual_cover (p : Nat.Primes) : FourthCover dualSystem p p :=
  fun a _ => dual_fourth p a

/-- Unconditional full rank of the arithmetic Kummer translations for every
finite list of distinct primes. The rows used here are actual commutators. -/
theorem prime_rank {P : Type} [Fintype P] {p : P → Nat.Primes} (hp : Function.Injective p) :
    Submodule.span ℚ_[2] (Set.range (fun g : Gamma => fun i => dualEntry (p i) (delta g)⁻¹)) =
      ⊤ :=
  log_span p hp (fun i => dual_cover (p i))

/-- The explicit formula for the inverse action on pairs. -/
theorem dual_pairing (p : Nat.Primes) (g : Gamma) (x y u v : ℚ_[2]) :
    (x + dualEntry p g * y) * u + (tate g * y) * v =
      x * u + y * ((kummer p g⁻¹ : ℚ_[2]) * u + ((chi g⁻¹).val : ℚ_[2]) * v) := by
  rw [chi_inv, dualEntry]
  ring

/-- Admissibility of the relative-cohomology calculation for an actual
endpoint. This is the geometric external input for prime logarithms. -/
def AdmitsLog (R : RowTheory Gamma ℚ_[2]) (p : Nat.Primes) : Prop :=
  R.presented Bool (fun g => pairRow (dualEntry p g)) (pairRow (Real.log p.val : ℂ))

/-- Build the earlier interface from the explicit dual action. -/
noncomputable def ofAdmitsLog {R : RowTheory Gamma ℚ_[2]} (p : Nat.Primes)
    (h : AdmitsLog R p) : PrimePair R p where
  b := dualEntry p
  comp := dual_mul p
  row := h
  cover a _ := dual_fourth p a

/-- The rank theorem also applies to a subgroup of any finite index. -/
theorem prime_rank_restricted {P : Type} [Fintype P] {p : P → Nat.Primes}
    (hp : Function.Injective p) (H : Subgroup Gamma) (hH : H.index ≠ 0) :
    ∀ x : P → ℚ_[2], x ∈ (dualSystem.select p).trans H := by
  let T := dualSystem.select p
  intro x
  apply T.trans_le H hH
  have he : Submodule.span ℚ_[2] (Set.range
      (fun g : Gamma => fun i => dualEntry (p i) (delta g)⁻¹)) ≤ T.trans ⊤ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    exact Submodule.subset_span ⟨(delta g)⁻¹, Subgroup.mem_top _, delta_tate T.t g, rfl⟩
  rw [prime_rank hp] at he
  exact he Submodule.mem_top

end OddZeta.PrimeLogs

/-! ## Exact external boundary for the joint theorem

There are three kinds of data in this module. Relative-pair comparison
supplies admissibility for explicitly constructed prime rows. The mixed
Tate input supplies the rank-two realizations and a comparison on Hom
spaces. The uniform fixed-line implication then enters as a hypothesis.
No hypothesis about the rank of a Kummer image occurs.
-/

namespace OddZeta.PrimeLogs

/-- The positive prime two. -/
def two : Nat.Primes := ⟨2, Nat.prime_two⟩

/-- The explicit logarithmic pair supplies the original deck condition. -/
theorem fixes_fourth (g : Gamma) (h : dualEntry two g = 0) :
    g fourthRoot = fourthRoot := by
  have he : kummer two g⁻¹ = 0 :=
    PadicInt.ext (show (kummer two g⁻¹ : ℚ_[2]) = (↑(0 : ℤ_[2]) : ℚ_[2]) from h)
  have hf := kummer_spec two g⁻¹ 2
  rw [radical_two, he] at hf
  have hd : deck 2 0 = 1 := by simp [deck]
  have hr : root two = fourthRoot := by
    apply Subtype.ext
    change ((Real.sqrt (Real.sqrt ((2 : ℕ) : ℝ))) : ℂ) = ((Real.sqrt (Real.sqrt 2)) : ℂ)
    rw [Nat.cast_ofNat]
  rw [hr, hd, one_mul] at hf
  simpa using (congrArg g hf).symm

/-- Scalar extension of a rational Betti row. -/
noncomputable def extendRow (q : Bool → ℚ) (j : Bool) : ℚ_[2] := q j

/-- Externally supplied data of the geometric systems used in the proof.
The Hom-space input separates the Hodge and dyadic realizations. -/
structure GeometricInput (R : RowTheory Gamma ℚ_[2]) where
  /-- The split Tate comparison. -/
  split : R.presented Bool (fun g => pairRow (tate g)) (pairRow tau)
  /-- The relative-pair comparison in the path and loop bases. -/
  relative : ∀ p, AdmitsLog R p
  /-- Upper-right coefficients of the odd extensions. -/
  b : Order → Gamma → ℚ_[2]
  /-- Representation law with the appropriate Tate twists. -/
  comp : ∀ s g h, b s (g*h) = b s h + b s g * tate h ^ s.val
  /-- The selected rows of the geometrically presented odd extensions. -/
  odd : ∀ s, R.presented Bool (fun g => pairRow (b s g)) (pairRow (riemannZeta s.val))
  /-- Rows of morphisms from the extension to the trivial object. -/
  hom : Order → Set (Bool → ℚ)
  /-- Filtered comparison on rational morphisms in the selected Betti basis. -/
  filtered : ∀ s, ∀ q ∈ hom s,
    (q false : ℂ) * riemannZeta s.val + (q true : ℂ) * tau ^ s.val = 0
  /-- Fullness on maps to the trivial object, after dyadic realization.
  This is where the mixed Tate completion theorem is required. -/
  full : ∀ s, ∀ q : Bool → ℚ_[2],
    (∀ g, q false * b s g + q true * tate g ^ s.val = q true) →
    q ∈ Submodule.span ℚ_[2] (extendRow '' hom s)

namespace GeometricInput

variable {R : RowTheory Gamma ℚ_[2]} (E : GeometricInput R)

/-- Assemble the normalized matrices on log 2 and the odd values. -/
noncomputable def matrices : Triangular (Option Order) Gamma ℚ_[2] where
  t := tate
  w := degree
  b g i := i.elim (dualEntry two g) (fun s => E.b s g)
  comp g h i := by
    cases i with
    | none => simpa only [Option.elim_none, degree, pow_one] using dual_mul two g h
    | some s => exact E.comp s g h

/-- Comparison on Hom spaces yields the precise scalar-extension
containment, so there is no arithmetic nonsplitting assumption. -/
theorem transfer (s : Order) : E.matrices.homComparison (some s) := by
  intro x y h
  have he := E.full s (fun j => if j then y else x) h
  suffices Submodule.span ℚ_[2] (extendRow '' E.hom s) ≤ hodgeHomSpan ℚ_[2] s.val from
    this he
  apply Submodule.span_le.mpr
  rintro _ ⟨q, hq, rfl⟩
  apply Submodule.subset_span
  refine ⟨q false, q true, E.filtered s q hq, ?_⟩
  funext j
  cases j <;> rfl

/-- Discharge the primitive-coordinate interface of the rank-two argument. -/
noncomputable def data : Realizations R where
  T := E.matrices
  t_eq := rfl
  w_eq := rfl
  split := E.split
  rows i := by
    cases i with
    | none => simpa only [matrices, Option.elim_none, two, Nat.cast_ofNat, period, AdmitsLog]
        using E.relative two
    | some s => exact E.odd s
  morphisms := E.transfer
  cover g _ hg := fixes_fourth g hg

include E in
/-- Joint prime-log and odd-zeta algebraic independence from the stated
geometric data and the fixed-line test. The rank calculation itself is
unconditional and is independent of this application. -/
theorem joint (test : R.FixedLine) :
    AlgebraicIndependent AlgNumbers (fun i => (realValues i : ℂ)) :=
  pi_prime_logs_odd_zeta E.data (fun p => ofAdmitsLog p (E.relative p)) test

include E in
/-- The joint theorem as a real statement. -/
theorem joint_real (test : R.FixedLine) : AlgebraicIndependent ℚ realValues :=
  real_joint E.data (fun p => ofAdmitsLog p (E.relative p)) test

include E in
/-- The seventh value by the short argument with no use of the joint theorem. -/
theorem seventh (test : R.FixedLine) :
    Transcendental ℚ (riemannZeta 7) ∧ Transcendental ℚ (zetaReal 7) ∧
      Irrational (zetaReal 7) :=
  E.data.seven test

end GeometricInput
end OddZeta.PrimeLogs

/-! ## The prime-logarithm application on its own (§3)

No odd extension, fullness theorem or odd zeta value occurs in the hypotheses.
-/

namespace OddZeta.PrimeLogs

/-- The Tate period together with every prime logarithm. -/
noncomputable def logPeriods : Option Nat.Primes → ℂ
  | none => tau
  | some p => Real.log p.val

/-- The rationally scaled real version. -/
noncomputable def logValues : Option Nat.Primes → ℝ
  | none => Real.pi
  | some p => Real.log p.val

variable {R : RowTheory Gamma ℚ_[2]}

/-- Full translation rank gives polynomial separation for any finite set
of prime endpoints. Only the Tate and relative-pair rows are needed. -/
theorem finite_logs {P : Type} [Fintype P] (p : P → Nat.Primes) (hp : Function.Injective p)
    (split : R.presented Bool (fun g => pairRow (tate g)) (pairRow tau))
    (rel : ∀ q, AdmitsLog R q) (test : R.FixedLine) :
    AlgebraicIndependent AlgNumbers (fun i => logPeriods (Option.map p i)) := by
  have hb : (dualSystem.select p).Blocks := by
    refine ⟨tate_infinite, fun _ x => ⟨x, ?_, fun _ _ => rfl⟩⟩
    exact prime_rank_restricted hp ⊤ (by rw [Subgroup.index_top]; exact one_ne_zero) x
  apply (dualSystem.select p).independent_blocks hb R test
  rintro (_ | i)
  · exact split
  · simp only [Triangular.point, Option.elim_some, Pi.zero_apply, add_zero]
    exact rel (p i)

/-- The full family follows by finite support. -/
theorem all_logs (split : R.presented Bool (fun g => pairRow (tate g)) (pairRow tau))
    (rel : ∀ q, AdmitsLog R q) (test : R.FixedLine) :
    AlgebraicIndependent AlgNumbers logPeriods := by
  classical
  apply algebraicIndependent_of_finite_type
  intro t ht
  let u := ht.toFinset.eraseNone
  let f := fun i : u => i.val
  have hc (i : t) : ∃ a, Option.map f a = i.val := by
    rcases i with ⟨_ | q, hi⟩
    · exact ⟨none, rfl⟩
    · exact ⟨some ⟨q,Finset.mem_eraseNone.mpr (ht.mem_toFinset.mpr hi)⟩, rfl⟩
  choose e he using hc
  have hinj : Function.Injective e := fun i j h =>
    Subtype.ext ((he i).symm.trans ((congrArg (Option.map f) h).trans (he j)))
  simpa only [Function.comp_def, he] using
    (finite_logs f Subtype.val_injective split rel test).comp e hinj

/-- The standalone consequence for π and the real logarithms of all primes. -/
theorem pi_logs (split : R.presented Bool (fun g => pairRow (tate g)) (pairRow tau))
    (rel : ∀ q, AdmitsLog R q) (test : R.FixedLine) :
    AlgebraicIndependent AlgNumbers (fun i => (logValues i : ℂ)) := by
  let a : Option Nat.Primes → AlgNumbers := fun i => i.elim (2 * algI)⁻¹ (fun _ => 1)
  have ha : ∀ i, a i ≠ 0 := by
    rintro (_ | i)
    · exact inv_ne_zero (mul_ne_zero (by norm_num)
        (show algI ≠ 0 from fun e => Complex.I_ne_zero (congrArg Subtype.val e)))
    · exact one_ne_zero
  convert affine_powers (all_logs split rel test) a (fun _ => 0)
    (fun _ => 1) ha (fun _ => one_ne_zero) using 1
  funext i
  rcases i with (_ | p)
  · simp only [logValues, logPeriods, a, Option.elim_none, map_zero, add_zero,
      map_inv₀, map_mul, map_ofNat, pow_one, tau]
    change (Real.pi : ℂ) = (2 * Complex.I)⁻¹ * _
    rw [show 2 * (Real.pi : ℂ) * Complex.I = 2 * Complex.I * Real.pi by ring,
      inv_mul_cancel_left₀ (mul_ne_zero (by norm_num) Complex.I_ne_zero)]
  · simp [logValues, logPeriods, a]

end OddZeta.PrimeLogs

/-! ## Simultaneous affine and power changes in the mixed family -/

namespace OddZeta.PrimeLogs

/-- Optional replacement of the prime-two coordinate by the seventh-order slope. -/
noncomputable def logValue (replaceTwo : Bool) (p : Nat.Primes) : ℝ :=
  if replaceTwo = true ∧ p = two then kappa7 else Real.log p.val

/-- An affine change in each odd zeta value and an optional fourth power
at the prime two preserve the joint conclusion over the algebraic numbers. -/
theorem GeometricInput.change {R : RowTheory Gamma ℚ_[2]} (E : GeometricInput R)
    (test : R.FixedLine) {P S : Type} {p : P → Nat.Primes} {s : S → Order}
    (hp : Function.Injective p) (hs : Function.Injective s)
    (Z r : S → ℚ) (hZ : ∀ i, Z i ≠ 0) (replaceTwo : Bool) :
    AlgebraicIndependent AlgNumbers (fun j : Option (P ⊕ S) =>
      ((j.elim Real.pi (Sum.elim (fun i => logValue replaceTwo (p i))
        (fun i => (Z i : ℝ) * (zetaReal (s i).val - r i)))) : ℂ)) := by
  let changeAt := fun i => replaceTwo = true ∧ p i = two
  let z := fun i : P => if changeAt i then (128 / 225 : ℚ) else 1
  let a : Option (P ⊕ S) → AlgNumbers := fun j =>
    j.elim 1 (Sum.elim (fun i => (z i : AlgNumbers)) (fun i => (Z i : AlgNumbers)))
  let b : Option (P ⊕ S) → AlgNumbers := fun j =>
    j.elim 0 (Sum.elim (fun _ => 0) (fun i => -(Z i : AlgNumbers) * r i))
  let n : Option (P ⊕ S) → ℕ := fun j =>
    j.elim 1 (Sum.elim (fun i => if changeAt i then 4 else 1) (fun _ => 1))
  have ha : ∀ j, a j ≠ 0 := by
    rintro (_ | (i | i))
    · exact one_ne_zero
    · change (z i : AlgNumbers) ≠ 0
      apply Rat.cast_ne_zero.mpr
      unfold z
      split <;> norm_num
    · exact Rat.cast_ne_zero.mpr (hZ i)
  have hn : ∀ j, n j ≠ 0 := by
    rintro (_ | (i | i))
    · exact one_ne_zero
    · change (if changeAt i then 4 else 1) ≠ 0
      split <;> decide
    · exact one_ne_zero
  have hl := (E.joint test).comp _ (Option.map_injective (hp.sumMap hs))
  convert affine_powers hl a b n ha hn using 1
  funext j
  rcases j with (_ | (i | i))
  · simp [realValues, a, n, b]
  · change (logValue replaceTwo (p i) : ℂ) =
      algebraMap AlgNumbers ℂ (z i : AlgNumbers) *
        (Real.log (p i).val : ℂ) ^ (if changeAt i then 4 else 1) +
        algebraMap AlgNumbers ℂ 0
    rw [map_zero, add_zero, map_ratCast]
    unfold z logValue
    by_cases he : changeAt i
    · rw [ite_eq_left he, ite_eq_left he, ite_eq_left he, he.2]
      unfold kappa7 two
      norm_num
    · rw [ite_eq_right he, ite_eq_right he, ite_eq_right he, Rat.cast_one, pow_one, one_mul]
  · simp [realValues, a, n, b]
    ring

end OddZeta.PrimeLogs

/-! ## Passing from row coordinates to the dual left action (§3.8) -/

namespace OddZeta

variable {G K : Type} [Group G] [Field K]

/-- Testing the linear span of the row orbit under the usual dual left action. -/
def RowTheory.DualTest (R : RowTheory G K) : Prop :=
  ∀ (α : Type) [Fintype α] (u : G → α → K) (v : α → ℂ),
    R.presented α u v →
    (∀ H : Subgroup G, H.index ≠ 0 →
      Submodule.span K (Set.range fun g : H => u g.val⁻¹) = ⊤) →
    ∀ c : α → AlgNumbers,
      (∑ i, algebraMap AlgNumbers ℂ (c i) * v i) = 0 → c = 0

/-- Inversion permutes any subgroup, including every subgroup tested in (F). -/
theorem inverse_range {α : Type} (u : G → α) (H : Subgroup G) :
    (Set.range fun g : H => u g.val⁻¹) = (Set.range fun g : H => u g.val) := by
  ext y
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g⁻¹, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g⁻¹, by simp⟩

/-- Equivalence of the coordinate and dual conventions for the fixed-line test. -/
theorem RowTheory.dual_iff (R : RowTheory G K) : R.DualTest ↔ R.FixedLine := by
  simp only [DualTest, FixedLine, inverse_range]

namespace PrimeLogs.GeometricInput

variable {R : RowTheory Gamma ℚ_[2]}

/-- The full joint family with the Tate period as the first coordinate. -/
theorem complex_dual (E : GeometricInput R) (test : R.DualTest) :
    AlgebraicIndependent AlgNumbers allValues :=
  all_joint E.data (fun p => ofAdmitsLog p (E.relative p)) (R.dual_iff.mp test)

/-- The joint conclusion in the dual left-action convention. -/
theorem joint_dual (E : GeometricInput R) (test : R.DualTest) :
    AlgebraicIndependent AlgNumbers (fun i => (realValues i : ℂ)) :=
  E.joint (R.dual_iff.mp test)

/-- The single-column consequence with the same convention. -/
theorem seventh_dual (E : GeometricInput R) (test : R.DualTest) :
    Transcendental ℚ (riemannZeta 7) ∧ Transcendental ℚ (zetaReal 7) ∧
      Irrational (zetaReal 7) :=
  E.seventh (R.dual_iff.mp test)

end PrimeLogs.GeometricInput
end OddZeta

#lint+ docBlameThm
