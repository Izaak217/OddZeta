module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import OddZeta.Arithmetic
public import OddZeta.Fractions
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.FieldSimp

/-! # OddZeta.Residues · v0.2.0 -/

@[expose] public section

/-! ## Reduction of rational coefficients at a fixed prime (§5)

Every congruence records an invertible denominator. In particular there is
no identification of a rational number of negative valuation with zero.
-/

namespace OddZeta.Kernel.Den
open Finset

/-- A rational number with specified residue. -/
def Red (p : ℕ) (x : ℚ) (a : ZMod p) : Prop :=
  ∃ n d : ℤ, (d : ZMod p) ≠ 0 ∧ x * d = n ∧ a * d = n

/-- Two integral rational numbers with the same residue. -/
def Agree (p : ℕ) (x y : ℚ) : Prop :=
  ∃ a : ZMod p, Red p x a ∧ Red p y a

/-- A rational number with a nonzero residue. -/
def Good (p : ℕ) (x : ℚ) : Prop := ∃ a : ZMod p, Red p x a ∧ a ≠ 0

variable {p : ℕ} [hp : Fact p.Prime] {x y z : ℚ} {a b : ZMod p}

namespace Red

/-- Reduction on the graph is single valued. -/
theorem unique (hx : Red p x a) (hy : Red p x b) : a = b := by
  obtain ⟨m,d,hd,hmd,hma⟩ := hx
  obtain ⟨n,e,he,hne,hnb⟩ := hy
  have h : m * e = n * d := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_mul, Int.cast_mul, ← hmd, ← hne]
    ring
  have hr := congrArg (Int.cast : ℤ → ZMod p) h
  rw [Int.cast_mul, Int.cast_mul, ← hma, ← hnb, mul_assoc, mul_assoc, mul_comm (e : ZMod p)] at hr
  exact mul_right_cancel₀ (mul_ne_zero hd he) hr

/-- Reduction of integers. -/
theorem int (n : ℤ) : Red p n n :=
  ⟨n,1,by simp,by simp,by simp⟩

/-- Reduction of natural numbers. -/
theorem nat (n : ℕ) : Red p n n := by simpa only [Int.cast_natCast] using int (p := p) n

/-- Reduction of zero. -/
theorem zero : Red p 0 0 := by simpa only [Nat.cast_zero] using nat (p := p) 0

/-- Reduction of one. -/
theorem one : Red p 1 1 := by simpa only [Nat.cast_one] using nat (p := p) 1

/-- The prime has zero residue. -/
theorem prime : Red p p 0 := by
  have h := nat (p := p) p
  rw [(ZMod.natCast_eq_zero_iff p p).mpr dvd_rfl] at h
  exact h

/-- A nonzero residue implies a nonzero rational number. -/
theorem ne (hx : Red p x a) (ha : a ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact ha (hx.unique zero)

/-- The congruence is closed under addition. -/
theorem add (hx : Red p x a) (hy : Red p y b) : Red p (x+y) (a+b) := by
  obtain ⟨m,d,hd,hmd,hma⟩ := hx
  obtain ⟨n,e,he,hne,hnb⟩ := hy
  refine ⟨m*e+n*d,d*e,by rw [Int.cast_mul]; exact mul_ne_zero hd he,?_,?_⟩
  · rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_mul, ← hmd, ← hne]
    ring
  · rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_mul, ← hma, ← hnb]
    ring

/-- The congruence is closed under multiplication. -/
theorem mul (hx : Red p x a) (hy : Red p y b) : Red p (x*y) (a*b) := by
  obtain ⟨m,d,hd,hmd,hma⟩ := hx
  obtain ⟨n,e,he,hne,hnb⟩ := hy
  refine ⟨m*n,d*e,by rw [Int.cast_mul]; exact mul_ne_zero hd he,?_,?_⟩
  · rw [Int.cast_mul, Int.cast_mul, ← hmd, ← hne]
    ring
  · rw [Int.cast_mul, Int.cast_mul, ← hma, ← hnb]
    ring

/-- Inversion of an element with nonzero residue. -/
theorem inv (hx : Red p x a) (ha : a ≠ 0) : Red p x⁻¹ a⁻¹ := by
  have h := hx.ne ha
  obtain ⟨m,d,hd,hmd,hma⟩ := hx
  exact ⟨d,m,by rw [← hma]; exact mul_ne_zero ha hd, by rw [← hmd, inv_mul_cancel_left₀ h],
    by rw [← hma, inv_mul_cancel_left₀ ha]⟩

/-- Reduction is compatible with natural powers. -/
theorem pow (hx : Red p x a) (j : ℕ) : Red p (x^j) (a^j) := by
  induction j with
  | zero => rw [pow_zero, pow_zero]; exact one
  | succ j ih => rw [pow_succ, pow_succ]; exact ih.mul hx

end Red

namespace Good

omit hp in
/-- Units have well-defined residues. -/
theorem refl (hx : Good p x) : Agree p x x := by
  obtain ⟨a,ha,_⟩ := hx
  exact ⟨a,ha,ha⟩

/-- Units are nonzero. -/
theorem ne (hx : Good p x) : x ≠ 0 := by
  obtain ⟨_,h,ha⟩ := hx
  exact h.ne ha

/-- Natural units at p. -/
theorem nat {m : ℕ} (h : ¬p ∣ m) : Good p m :=
  ⟨_,Red.nat m,(ZMod.natCast_eq_zero_iff m p).not.mpr h⟩

/-- A positive natural number less than p is a unit. -/
theorem small {m : ℕ} (hm : 0 < m) (h : m < p) : Good p m :=
  nat (Nat.not_dvd_of_pos_of_lt hm h)

/-- Units are closed under multiplication. -/
theorem mul (hx : Good p x) (hy : Good p y) : Good p (x*y) := by
  obtain ⟨_,h,ha⟩ := hx
  obtain ⟨_,k,hb⟩ := hy
  exact ⟨_,h.mul k,mul_ne_zero ha hb⟩

/-- Units are closed under powers. -/
theorem pow (hx : Good p x) (j : ℕ) : Good p (x^j) := by
  obtain ⟨_,h,ha⟩ := hx
  exact ⟨_,h.pow j,pow_ne_zero _ ha⟩

/-- Units are closed under inversion. -/
theorem inv (hx : Good p x) : Good p x⁻¹ := by
  obtain ⟨_,h,ha⟩ := hx
  exact ⟨_,h.inv ha,inv_ne_zero ha⟩

/-- Units are closed under division. -/
theorem div (hx : Good p x) (hy : Good p y) : Good p (x/y) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv

/-- A nonzero fixed rational is a unit beyond the displayed explicit threshold. -/
theorem large (hx : x ≠ 0) (hn : x.num.natAbs < p) (hd : x.den < p) : Good p x := by
  have ha : Good p x.num := by
    refine ⟨_,Red.int _,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mpr ?_⟩
    rw [Int.natCast_dvd]
    exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hx)) hn
  simpa only [Rat.num_div_den] using ha.div (small x.den_pos hd)

/-- Valuation zero from a nonzero residue. -/
theorem valuation (hx : Good p x) : padicValRat p x = 0 := by
  have hne := hx.ne
  obtain ⟨a,⟨m,d,hd,he,ha⟩,h⟩ := hx
  have hm : (m : ZMod p) ≠ 0 := by rw [← ha]; exact mul_ne_zero h hd
  have hd' : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (fun hd0 => hd (by rw [hd0, Int.cast_zero]))
  have e := congrArg (padicValRat p) he
  rw [padicValRat.mul hne hd', padicValRat.of_int, padicValRat.of_int,
    padicValInt.eq_zero_of_not_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mp hd),
    padicValInt.eq_zero_of_not_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mp hm),
    Nat.cast_zero, add_zero] at e
  exact e

/-- Exact valuation after scaling by a prime power. -/
theorem scaled {e : ℕ} (hx : Good p ((p : ℚ)^e*x)) : padicValRat p x = -(e : ℤ) := by
  have hz := right_ne_zero_of_mul hx.ne
  have hc := hx.valuation
  rw [padicValRat.mul (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)) hz,
    padicValRat.pow, padicValRat.self hp.out.one_lt, mul_one] at hc
  omega

/-- The resulting prime power is still present in the reduced denominator. -/
theorem denominator {e : ℕ} (hx : Good p ((p : ℚ)^e*x)) : p^e ∣ x.den := by
  have h := hx.scaled
  rw [padicValRat_def] at h
  exact (multiplicity_dvd_iff_le x.den_ne_zero).mpr (by omega)

end Good
end OddZeta.Kernel.Den

/-! ## Finite congruence calculus with explicit integrality (§5) -/

namespace OddZeta.Kernel.Den
open Finset

variable {p : ℕ} {x y z u v : ℚ}

namespace Agree

/-- Symmetry of a valid congruence. -/
theorem symm (h : Agree p x y) : Agree p y x := by
  obtain ⟨a,hx,hy⟩ := h
  exact ⟨a,hy,hx⟩

/-- The left rational is integral at p. -/
theorem left (h : Agree p x y) : Agree p x x := by
  obtain ⟨a,hx,_⟩ := h
  exact ⟨a,hx,hx⟩

variable [hp : Fact p.Prime]

/-- Transitivity through an integral middle term. -/
theorem trans (h : Agree p x y) (k : Agree p y z) : Agree p x z := by
  obtain ⟨a,hx,hy⟩ := h
  obtain ⟨b,hy',hz⟩ := k
  obtain rfl := hy.unique hy'
  exact ⟨_,hx,hz⟩

/-- A rational congruent to a unit is itself a unit. -/
theorem good (h : Agree p x y) (hy : Good p y) : Good p x := by
  obtain ⟨a,hx,hy⟩ := h
  obtain ⟨b,hb,hn⟩ := ‹Good p y›
  exact ⟨a,hx,(hy.unique hb).symm ▸ hn⟩

/-- The constant zero. -/
theorem zero : Agree p 0 0 := ⟨0,Red.zero,Red.zero⟩

/-- The constant one. -/
theorem one : Agree p 1 1 := ⟨1,Red.one,Red.one⟩

/-- The prime vanishes. -/
theorem prime : Agree p p 0 := ⟨0,Red.prime,Red.zero⟩

/-- Every integer is integral. -/
theorem int (n : ℤ) : Agree p n n := ⟨_,Red.int _,Red.int _⟩

/-- Every natural number is integral. -/
theorem nat (n : ℕ) : Agree p n n := ⟨_,Red.nat _,Red.nat _⟩

/-- Convert an elementary congruence to rational coefficients. -/
theorem natMod {m n : ℕ} (h : m ≡ n [MOD p]) : Agree p m n := by
  refine ⟨_,Red.nat _,?_⟩
  rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr h]
  exact Red.nat _

/-- Addition preserves congruences. -/
theorem add (h : Agree p x y) (k : Agree p u v) : Agree p (x+u) (y+v) := by
  obtain ⟨a,hx,hy⟩ := h
  obtain ⟨b,hu,hv⟩ := k
  exact ⟨_,hx.add hu,hy.add hv⟩

/-- Multiplication preserves congruences. -/
theorem mul (h : Agree p x y) (k : Agree p u v) : Agree p (x*u) (y*v) := by
  obtain ⟨a,hx,hy⟩ := h
  obtain ⟨b,hu,hv⟩ := k
  exact ⟨_,hx.mul hu,hy.mul hv⟩

/-- Negation preserves congruences. -/
theorem neg (h : Agree p x y) : Agree p (-x) (-y) := by
  simpa only [Int.cast_neg, Int.cast_one, neg_one_mul] using (int (p := p) (-1)).mul h

/-- Subtraction preserves congruences. -/
theorem sub (h : Agree p x y) (k : Agree p u v) : Agree p (x-u) (y-v) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add k.neg

/-- Natural powers preserve congruences. -/
theorem pow (h : Agree p x y) (n : ℕ) : Agree p (x^n) (y^n) := by
  obtain ⟨a,hx,hy⟩ := h
  exact ⟨_,hx.pow n,hy.pow n⟩

/-- Congruence of inverses, with a single nonvanishing check. -/
theorem inv (h : Agree p x y) (hy : Good p y) : Agree p x⁻¹ y⁻¹ := by
  obtain ⟨a,hx,k⟩ := h
  obtain ⟨b,hb,hn⟩ := hy
  obtain rfl := k.unique hb
  exact ⟨_,hx.inv hn,k.inv hn⟩

/-- Congruence of quotients by units. -/
theorem div (h : Agree p x y) (k : Agree p u v) (hv : Good p v) :
    Agree p (x/u) (y/v) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact h.mul (k.inv hv)

/-- Finite sums preserve valid congruences. -/
theorem sum {ι : Type} {s : Finset ι} {f g : ι → ℚ}
    (h : ∀ i ∈ s, Agree p (f i) (g i)) : Agree p (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- Multiplication by p kills the residue of an integral rational. -/
theorem kill (h : Agree p x x) : Agree p ((p : ℚ)*x) 0 := by
  simpa only [zero_mul] using (prime (p := p)).mul h

/-- Any positive power of p works. -/
theorem kill_pow (h : Agree p x x) {e : ℕ} (he : 0 < e) :
    Agree p ((p : ℚ)^e*x) 0 := by
  simpa only [zero_pow he.ne', zero_mul] using ((prime (p := p)).pow e).mul h

end Agree

variable [hp : Fact p.Prime]

/-- The unit one. -/
theorem Good.one : Good p 1 := ⟨1,Red.one,one_ne_zero⟩

/-- Minus one has nonzero residue, regardless of p. -/
theorem Good.minusOne : Good p (-1) := by
  have h : Good p ((-1 : ℤ) : ℚ) := ⟨_,Red.int _,by simp⟩
  simpa only [Int.cast_neg, Int.cast_one] using h

/-- The coefficient scale at order seven. -/
theorem Good.sixty (h : 7 < p) : Good p 60 := by
  have a := Good.small (by decide : 0 < 2) (by omega : 2 < p)
  have b := Good.small (by decide : 0 < 3) (by omega : 3 < p)
  have c := Good.small (by decide : 0 < 5) (by omega : 5 < p)
  norm_num at a b c
  convert ((a.pow 2).mul b).mul c using 1
  norm_num

end OddZeta.Kernel.Den

/-! ## Reducing power series one coefficient at a time (§5) -/

namespace OddZeta.Kernel.Den
open PowerSeries Finset

/-- Both formal series are integral and agree in each coefficient. -/
def Match (p : ℕ) (f g : ℚ⟦X⟧) : Prop := ∀ j, Agree p (coeff j f) (coeff j g)

namespace Match

variable {p : ℕ} {f g a b : ℚ⟦X⟧}

/-- Left-hand integrality. -/
theorem left (h : Match p f g) : Match p f f :=
  fun j => (h j).left

variable [hp : Fact p.Prime]

/-- Constant terms. -/
theorem const {x y : ℚ} (h : Agree p x y) : Match p (C x) (C y) := by
  intro j
  rw [coeff_C, coeff_C]
  split <;> first | exact h | exact Agree.zero

/-- Zero series. -/
theorem zero : Match p 0 0 := by
  intro j
  rw [map_zero]
  exact Agree.zero

/-- The series one. -/
theorem one : Match p 1 1 := by
  simpa only [map_one] using const (Agree.one (p := p))

/-- Series with natural constant. -/
theorem nat (k : ℕ) : Match p k k := by
  simpa only [map_natCast] using const (Agree.nat (p := p) k)

/-- The formal variable X. -/
theorem var : Match p X X := by
  intro j
  rw [coeff_X]
  split <;> first | exact Agree.one | exact Agree.zero

/-- Addition preserves integral coefficientwise congruences. -/
theorem add (h : Match p f g) (k : Match p a b) : Match p (f+a) (g+b) := by
  intro j
  rw [map_add, map_add]
  exact (h j).add (k j)

/-- Subtraction preserves integral coefficientwise congruences. -/
theorem sub (h : Match p f g) (k : Match p a b) : Match p (f-a) (g-b) := by
  intro j
  rw [map_sub, map_sub]
  exact (h j).sub (k j)

/-- Multiplication preserves integral coefficientwise congruences. -/
theorem mul (h : Match p f g) (k : Match p a b) : Match p (f*a) (g*b) := by
  intro j
  rw [coeff_mul, coeff_mul]
  exact Agree.sum fun c _ => (h c.1).mul (k c.2)

/-- Natural powers. -/
theorem pow (h : Match p f g) (j : ℕ) : Match p (f^j) (g^j) := by
  induction j with
  | zero => rw [pow_zero, pow_zero]; exact one
  | succ j ih => rw [pow_succ, pow_succ]; exact ih.mul h

/-- Finite products. -/
theorem prod {s : Finset ℕ} {f g : ℕ → ℚ⟦X⟧}
    (h : ∀ i ∈ s, Match p (f i) (g i)) : Match p (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, prod_empty]; exact one
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

/-- The geometric series after reduction of its ratio. -/
theorem geometric {x y : ℚ} (h : Agree p x y) : Match p (geom x) (geom y) := by
  intro j
  rw [geom, geom, coeff_mk, coeff_mk]
  exact h.pow j

/-- Ratios congruent to zero produce the series one. -/
theorem disappear {x : ℚ} (h : Agree p x 0) : Match p (geom x) 1 := by
  have he : geom 0 = 1 := by
    ext j
    cases j with
    | zero => rw [geom, coeff_mk, pow_zero, coeff_zero_one]
    | succ j =>
      rw [geom, coeff_mk, zero_pow (Nat.succ_ne_zero _), coeff_one,
        ite_eq_right (Nat.succ_ne_zero _)]
  rw [← he]
  exact geometric h

/-- Substituting a multiple of p for X annihilates all positive powers. -/
theorem scaledX : Match p (C (p : ℚ) * X) 0 := by
  simpa only [map_zero, zero_mul] using (const (Agree.prime (p := p))).mul var

/-- The quadratic certificate evaluated on congruent arguments. -/
theorem cert_match (h : Match p f g) (k : Match p a b) :
    Match p (cert f a) (cert g b) := by
  have two : Match p 2 2 := by simpa only [Nat.cast_ofNat] using nat (p := p) 2
  have four : Match p 4 4 := by simpa only [Nat.cast_ofNat] using nat (p := p) 4
  have five : Match p 5 5 := by simpa only [Nat.cast_ofNat] using nat (p := p) 5
  have six : Match p 6 6 := by simpa only [Nat.cast_ofNat] using nat (p := p) 6
  exact ((two.mul (k.pow 2)).add (((six.mul h).sub four).mul k)).add
    (((five.mul (h.pow 2)).sub (six.mul h)).add two)

end Match
end OddZeta.Kernel.Den

/-! ## One-digit carry and the signed central binomial (§5)

The top summation index is strictly below p². Thus Kummer's formula
contains at most the units digit.
-/

namespace OddZeta.Kernel.Den
open Finset

variable {p n k m : ℕ} [hp : Fact p.Prime]

/-- Unit two for an odd prime. -/
theorem Good.two (h : 2 < p) : Good p 2 := by
  simpa only [Nat.cast_ofNat] using Good.small (by decide : 0 < 2) h

/-- Unit three for a prime larger than three. -/
theorem Good.three (h : 3 < p) : Good p 3 := by
  simpa only [Nat.cast_ofNat] using Good.small (by decide : 0 < 3) h

/-- The only possible carry is at the units digit. -/
theorem binom_value (hs : n+k < p*p) :
    multiplicity p ((n+k).choose k) = if p ≤ k%p+n%p then 1 else 0 := by
  have he : Nat.log p (n+k) < 2 :=
    Nat.log_lt_of_lt_pow' (by decide) (by rw [pow_two]; exact hs)
  rw [multiplicity_choose' he, show Finset.Ico 1 2 = ({1} : Finset ℕ) by decide]
  simp [Finset.filter_singleton]
  split <;> simp

/-- A binomial coefficient with no carry is a unit. -/
theorem binom_good (hs : n+k < p*p) (hc : k%p+n%p < p) :
    Good p ((n+k).choose k) := by
  apply Good.nat
  rw [dvd_iff_multiplicity_ne_zero (Nat.choose_pos (by omega : k ≤ n+k)).ne', binom_value hs,
    ite_eq_right (not_le.mpr hc)]
  exact not_not.mpr rfl

/-- In particular adjoining a multiple of p creates no carry at these sizes. -/
theorem shift_binom_good (hs : p*m+k < p*p) : Good p ((p*m+k).choose k) :=
  binom_good hs (by rw [Nat.mul_mod_right, add_zero]; exact Nat.mod_lt _ hp.out.pos)

/-- The central binomial coefficient at one digit. -/
theorem central_value (hs : 2*n < p*p) :
    multiplicity p n.centralBinom = if p ≤ 2*(n%p) then 1 else 0 := by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, binom_value (by omega), two_mul]

/-- The central binomial is a unit when there is no carry. -/
theorem central_good (hs : 2*n < p*p) (hc : 2*(n%p) < p) : Good p n.centralBinom := by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  exact binom_good (by omega) (by omega)

/-- A natural number of multiplicity one becomes a unit on division by p. -/
theorem good_quotient (hn : n ≠ 0) (h : multiplicity p n = 1) :
    Good p ((n : ℚ)/p) := by
  have hd : p ∣ n := (dvd_iff_multiplicity_ne_zero hn).mpr (by omega)
  obtain ⟨v, hv⟩ := hd
  have hnd : ¬p ∣ v := by
    intro he
    have hpow := pow_succ_multiplicity_not_dvd (p := p) hn
    rw [h, show 1+1=2 by rfl, pow_two, hv] at hpow
    exact hpow (Nat.mul_dvd_mul_left p he)
  rw [hv, Nat.cast_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)]
  exact Good.nat hnd

/-- Removing the carry from the binomial factor. -/
theorem central_quotient (hs : 2*n < p*p) (hc : p ≤ 2*(n%p)) :
    Good p ((n.centralBinom : ℚ)/p) :=
  good_quotient (Nat.centralBinom_ne_zero n) ((central_value hs).trans (ite_eq_left hc))

/-- The endpoint factor in the absence of a carry. -/
theorem Z_unit (h : 2 < p) (hs : 2*n < p*p) (hc : 2*(n%p) < p) : Good p (Z n) := by
  rw [Z]
  exact ((Good.minusOne.pow n).mul (central_good hs hc)).div (Good.two h)

/-- Removal of the single p from the endpoint factor. -/
theorem Z_quotient (h : 2 < p) (hs : 2*n < p*p) (hc : p ≤ 2*(n%p)) :
    Good p (Z n / p) := by
  rw [Z, div_right_comm, mul_div_assoc]
  exact ((Good.minusOne.pow n).mul (central_quotient hs hc)).div (Good.two h)

/-- Even if an intermediate order has a carry, a single p always clears its inverse. -/
theorem inv_Z_integral (h : 2 < p) (hs : 2*n < p*p) :
    Agree p ((p : ℚ) / Z n) ((p : ℚ) / Z n) := by
  rcases lt_or_ge (2*(n%p)) p with hc | hc
  · exact (Agree.nat _).div (Z_unit h hs hc).refl (Z_unit h hs hc)
  · rw [← inv_div]
    exact (Z_quotient h hs hc).inv.refl

/-- Signed central binomial with order divisible by p reduces by Lucas' formula. -/
theorem Z_scale (h : 2 < p) (m : ℕ) : Agree p (Z (p*m)) (Z m) := by
  have hc : Agree p (Nat.centralBinom (p*m)) (Nat.centralBinom m) := by
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose,
      mul_left_comm 2 p m]
    exact Agree.natMod Choose.choose_mul_mul_modEq_choose_nat
  rw [Z, Z, pow_mul, (hp.out.odd_of_ne_two h.ne').neg_one_pow]
  exact ((Good.minusOne.pow m).refl.mul hc).div (Good.two h).refl (Good.two h)

/-- The endpoint is automatically a unit in the small row. -/
theorem Z_small (h : 2 < p) (hm : 2*m < p) : Good p (Z m) := by
  have hpp := Nat.mul_le_mul_left p hp.out.one_le
  rw [Nat.mul_one] at hpp
  exact Z_unit h (by omega) (by rw [Nat.mod_eq_of_lt (by omega : m < p)]; exact hm)

omit hp in
/-- Absolute bound below p² from the two digit conditions. -/
theorem twice_lt_square {a : ℕ} (ha : 2*a < p) (hm : 2*m < p) :
    2*(p*m+a) < p*p := by
  have he := Nat.mul_le_mul_left p (show 2*m+1 ≤ p by omega)
  rw [Nat.mul_add, Nat.mul_one, mul_left_comm p 2 m] at he
  rw [Nat.mul_add]
  omega

end OddZeta.Kernel.Den

/-! ## A single rescaling rule for complete windows (§5)

The index set of multiples of p in [u,u+q) is an arithmetic
progression. Nonmultiples disappear from the normalized product.
-/

namespace OddZeta.Kernel.Den
open Finset PowerSeries

/-- Shape of an interval whose multiples of p are p(m+1),...,p(m+b). -/
structure Cut (p u q m b : ℕ) : Prop where
  /-- Left strict bound. -/
  left : p*m < u
  /-- Left weak bound. -/
  start : u ≤ p*(m+1)
  /-- Right strict bound. -/
  right : p*(m+b) < u+q
  /-- Right weak bound. -/
  stop : u+q ≤ p*(m+b+1)

variable {p u q m b : ℕ}

namespace Cut

/-- Exact product reindexing on the retained multiples, also valid as a sum. -/
@[to_additive /-- Exact sum reindexing on the retained multiples. -/]
theorem prod {M : Type} [CommMonoid M] (hc : Cut p u q m b) (f : ℕ → M) :
    (∏ j ∈ range q with p ∣ u+j, f (u+j)) =
      ∏ i ∈ range b, f (p*(m+1+i)) := by
  have hp : 0 < p := by
    have he := hc.start
    have ha := hc.left
    rw [Nat.mul_add, Nat.mul_one] at he
    omega
  have hu (i : ℕ) : u ≤ p*(m+1+i) :=
    hc.start.trans (Nat.mul_le_mul_left _ (by omega))
  have hq (i : ℕ) (hi : i ∈ range b) : p*(m+1+i) < u+q := by
    rw [mem_range] at hi
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hc.right
  symm
  apply prod_bij (fun i _ => p*(m+1+i) - u)
  · intro i hi
    rw [mem_filter, mem_range, Nat.add_sub_of_le (hu i)]
    exact ⟨by have h₁ := hq i hi; have h₂ := hu i; omega, dvd_mul_right _ _⟩
  · intro i _ j _ he
    have h := congrArg (fun x => u+x) he
    rw [Nat.add_sub_of_le (hu i), Nat.add_sub_of_le (hu j)] at h
    exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left hp h)
  · intro j hj
    obtain ⟨hj, k, hk⟩ := mem_filter.mp hj
    rw [mem_range] at hj
    have hl : m < k := Nat.lt_of_mul_lt_mul_left (hc.left.trans_le
      ((Nat.le_add_right u j).trans_eq hk))
    have hr : k < m+b+1 := by
      apply Nat.lt_of_mul_lt_mul_left (a := p)
      rw [← hk]
      exact lt_of_lt_of_le (by omega) hc.stop
    exact ⟨k-(m+1),mem_range.mpr (by omega),by rw [Nat.add_sub_of_le hl, ← hk,
      Nat.add_sub_cancel_left]⟩
  · intro i _
    rw [Nat.add_sub_of_le (hu i)]

end Cut

variable [hp : Fact p.Prime]

/-- Reciprocal of an abscissa after scaling by p is always integral
below p squared. -/
theorem scaled_ratio {v : ℕ} (hv : 0 < v) (hs : v < p*p) :
    Agree p ((p : ℚ)/v) ((p : ℚ)/v) := by
  by_cases h : p ∣ v
  · obtain ⟨w,rfl⟩ := h
    have hw : 0 < w := Nat.pos_of_mul_pos_left hv
    have ha := Good.small hw (Nat.lt_of_mul_lt_mul_left hs)
    rw [Nat.cast_mul, div_mul_eq_div_div, div_self (Nat.cast_ne_zero.mpr hp.out.ne_zero), one_div]
    exact ha.inv.refl
  · exact (Agree.nat p).div (Good.nat h).refl (Good.nat h)

/-- Nonmultiples have zero residue after scaling. -/
theorem ratio_zero {v : ℕ} (h : ¬p ∣ v) : Agree p ((p : ℚ)/v) 0 := by
  simpa only [zero_div] using Agree.prime.div (Good.nat h).refl (Good.nat h)

/-- Integrality of the complete rescaled normalized band. -/
theorem band_integral (hu : 0 < u) (hs : u+q ≤ p*p) :
    Match p (band p u q) (band p u q) := by
  unfold band
  apply Match.prod
  intro i hi
  rw [mem_range] at hi
  exact (Match.geometric (scaled_ratio (by omega) (by omega))).pow _

/-- Integrality of the lower normalized band. -/
theorem band_small (hu : 0 < u) (hs : u+q ≤ p) :
    Match p (band 1 u q) (band 1 u q) := by
  unfold band
  apply Match.prod
  intro i hi
  rw [mem_range] at hi
  have hg := Good.small (by omega : 0 < u+i) (by omega : u+i < p)
  exact (Match.geometric (Agree.one.div hg.refl hg)).pow _

/-- Coefficientwise reduction of the normalized band to just the multiples of p. -/
theorem band_reduction (hc : Cut p u q m b) (hs : m+b < p) :
    Match p (band p u q) (band 1 (m+1) b) := by
  let f := fun v : ℕ => geom ((p : ℚ) / v) ^ 4
  let s := (range q).filter (fun j => ¬p ∣ u+j)
  have hz : Match p (∏ j ∈ s, f (u+j)) 1 := by
    have hm : Match p (∏ j ∈ s, f (u+j)) (∏ _j ∈ s, (1 : ℚ⟦X⟧)) := by
      apply Match.prod
      intro j hj
      simpa only [one_pow] using (Match.disappear (ratio_zero (mem_filter.mp hj).2)).pow 4
    simpa only [prod_const_one] using hm
  have he : (∏ j ∈ range q with p ∣ u+j, f (u+j)) = band 1 (m+1) b := by
    rw [hc.prod f]
    apply prod_congr rfl
    intro i _
    unfold f
    rw [Nat.cast_mul, div_mul_eq_div_div, div_self (Nat.cast_ne_zero.mpr hp.out.ne_zero)]
  have ht : band p u q = band 1 (m+1) b * ∏ j ∈ s, f (u+j) := by
    rw [← he]
    exact (prod_filter_mul_prod_filter_not (range q) (fun j => p ∣ u+j)
      (fun j => f (u+j))).symm
  rw [ht]
  simpa only [mul_one] using (band_small (u := m+1) (q := b) (by omega)
    (by omega : m+1+b ≤ p)).mul hz

end OddZeta.Kernel.Den

/-! ## Local descent through the order differences (§5)

At the starting point pm+1 the quadratic certificate has an exact
factor p² for orders divisible by p. This gives a first-order
congruence and avoids any second-order expansion of binomial blocks.
-/

namespace OddZeta.Kernel.Den
open PowerSeries Finset

variable {p q n m l : ℕ} [hp : Fact p.Prime]

/-- The certificate stays integral after scaling the variable. -/
theorem cert_integral (u q : ℕ) :
    let s := rescale (p : ℚ) (cert (q : ℚ⟦X⟧) (D u))
    Match p s s := by
  have he : ∀ q x : ℚ⟦X⟧, rescale (p : ℚ) (cert q x) =
      cert (rescale (p : ℚ) q) (rescale (p : ℚ) x) := by
    intros
    simp only [cert, map_add, map_mul, map_pow, map_ofNat, map_sub]
  dsimp only
  rw [he, map_natCast, rescale_D]
  exact (Match.nat _).cert_match ((Match.nat u).sub Match.scaledX.left)

/-- Nonmultiple order at starting point pm+1. -/
theorem step_integral (hq : 0 < q) (hnd : ¬p ∣ q) (hs : p*m+q < p*p) :
    let s := rescale (p : ℚ) (stepSeries (p*m+1) q)
    Match p s s := by
  dsimp only
  rw [stepSeries, map_mul, F_order _ _ _ hq]
  have hc := (((Good.nat hnd).mul (shift_binom_good hs)).inv.pow 4).refl
  exact (cert_integral _ _).mul ((Match.const hc).mul (band_integral (by omega) (by omega)))

/-- Every nonmultiple order makes a zero contribution after multiplication by p⁷. -/
theorem vertical_zero (h : 7 < p) (hq : 0 < q) (hnd : ¬p ∣ q)
    (hs : p*m+q < p*p) (ht : 2*q < p*p) :
    Agree p ((p : ℚ)^7 * vertical (p*m+1) q) 0 := by
  have h4 := step_integral hq hnd hs 4
  have hz := inv_Z_integral (by omega) ht
  have hd := (Good.sixty h).mul (Good.nat hnd)
  have hw := (((h4.neg.mul hz).div hd.refl hd).kill_pow (by decide : 0 < 2))
  rw [coeff_rescale] at hw
  rw [vertical_eq _ hq]
  convert hw using 1
  ring

/-- At a multiple order the rescaled pole product reduces to the shorter one. -/
theorem F_reduce (hl : 0 < l) (hs : m+l < p) :
    Match p (C ((p : ℚ)^4) * rescale (p : ℚ) (F (p*l-1) (p*m+1)))
      (F (l-1) (m+1)) := by
  have hc : Cut p (p*m+1) (p*l) m l := by
    have hp0 := hp.out.pos
    constructor <;> first | omega | (simp only [Nat.mul_add, Nat.mul_one]; omega)
  rw [F_order _ _ _ (Nat.mul_pos hp.out.pos hl), F_order_one l m hl, ← mul_assoc, ← map_mul,
    ← mul_pow, ← Nat.mul_add, Nat.cast_mul p l]
  have he : ∀ x : ℚ, (p : ℚ) * ((p*l : ℚ) * x)⁻¹ = ((l : ℚ) * x)⁻¹ := by
    intro x
    rw [mul_assoc, mul_inv, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero),
      one_mul]
  rw [he]
  have hv : m+l < p*p := lt_of_lt_of_le hs (by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left p hp.out.one_le)
  have hb : Good p ((m+l).choose l) := by
    apply binom_good hv
    rw [Nat.mod_eq_of_lt (by omega : l < p),Nat.mod_eq_of_lt (by omega : m < p)]
    omega
  have ha : Agree p ((p*(m+l)).choose (p*l)) ((m+l).choose l) :=
    Agree.natMod Choose.choose_mul_mul_modEq_choose_nat
  have hL := Good.small hl (by omega : l < p)
  exact (Match.const (((hL.refl.mul ha).inv (hL.mul hb)).pow 4)).mul (band_reduction hc hs)

/-- The exact second-order factor in the certificate compensates two of
the four powers from the kernel normalization. -/
theorem step_reduce (hl : 0 < l) (hs : m+l < p) :
    Match p (C ((p : ℚ)^2) * rescale (p : ℚ) (stepSeries (p*m+1) (p*l)))
      (stepSeries (m+1) l) := by
  rw [stepSeries, stepSeries, map_mul, cert_rescale]
  have he : ∀ a b : ℚ⟦X⟧,
      C ((p : ℚ)^2) * (C ((p : ℚ)^2) * a * b) = a * (C ((p : ℚ)^4) * b) := by
    intros; rw [map_pow, map_pow]; ring
  rw [he]
  have hu : Match p (D (m+1)) (D (m+1)) := by
    rw [D, map_natCast]
    exact (Match.nat _).sub Match.var
  exact ((Match.nat _).cert_match hu).mul (F_reduce hl hs)

/-- At order pl the full vertical difference descends after multiplication by p⁷. -/
theorem vertical_reduce (h : 7 < p) (hl : 0 < l) (hs : m+l < p) (hlp : 2*l < p) :
    Agree p ((p : ℚ)^7 * vertical (p*m+1) (p*l)) (vertical (m+1) l) := by
  have h4 := step_reduce hl hs 4
  rw [coeff_C_mul, coeff_rescale] at h4
  have hg := (Good.sixty h).mul (Good.small hl (by omega : l < p))
  have hw := h4.neg.div (hg.refl.mul (Z_scale (by omega) l))
    (hg.mul (Z_small (by omega) hlp))
  rw [vertical_eq _ (Nat.mul_pos hp.out.pos hl), vertical_eq _ hl, Nat.cast_mul]
  convert hw using 1
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hl' : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  have hz := Z_ne (p*l)
  field_simp

end OddZeta.Kernel.Den

#lint+ docBlameThm
