module

import Batteries.Tactic.Lint
public import OddZeta.SearchSplit
public import OddZeta.SearchBound
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchSplitSize · v0.3.1

Exact bit budgets for integral leaves and internal products of the five-term order matrix.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

namespace Split

open Kernel

/-- Uniform magnitude budget for the eleven stored integer entries. -/
def Fits (v : Node) (w : ℕ) : Prop :=
  (v.d:ℤ) ≤ 2^w ∧ ∀ i ≤ 4, |v.a i| ≤ 2^w ∧ |v.b i| ≤ 2^w

/-- An empty segment has one unit coefficient. -/
theorem fits_unit (w : ℕ) : Fits unit w := by
  have h : (1:ℤ) ≤ 2^w := one_le_pow₀ (by decide)
  refine ⟨by simpa only [unit, Int.natCast_one] using h,?_⟩
  intro i _
  simp only [unit]
  split <;> simp
  omega

/-- Each coefficient of a truncated product is a sum of at most five products. -/
theorem convolution_bound {a b : ℕ → ℤ} {h k : ℕ}
    (ha : ∀ i ≤ 4, |a i| ≤ 2^h) (hb : ∀ i ≤ 4, |b i| ≤ 2^k)
    {i : ℕ} (hi : i ≤ 4) : |convolution a b i| ≤ 5*2^(h+k) := by
  unfold convolution
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => (2:ℤ)^(h+k)) ?_).trans ?_
  · intro j hj
    rw [mem_range] at hj
    rw [abs_mul,pow_add]
    exact mul_le_mul (ha j (by omega)) (hb _ (by omega)) (abs_nonneg _) (by positivity)
  · rw [sum_const,nsmul_eq_mul,card_range]
    exact mul_le_mul_of_nonneg_right (by omega) (by positivity)

/-- Adding three bits to the sum of the child budgets suffices, including
the nonsymmetric correction in the upper right entry. -/
theorem Fits.join {v w : Node} {h k : ℕ} (hv : Fits v h) (hw : Fits w k) :
    Fits (Split.join v w) (h+k+3) := by
  have he : (2:ℤ)^(h+k+3) = 8*2^(h+k) := by rw [pow_add]; ring
  have hp : 0 < (2:ℤ)^(h+k) := by positivity
  constructor
  · have ht := mul_le_mul hv.1 hw.1 (by positivity) (by positivity)
    rw [← pow_add] at ht
    rw [he,Split.join,Int.natCast_mul]
    omega
  intro i hi
  have ha := fun j hj => (hv.2 j hj).1
  have h₁ := convolution_bound ha (fun j hj => (hw.2 j hj).1) hi
  have h₂ := convolution_bound ha (fun j hj => (hw.2 j hj).2) hi
  have h₃ : |v.b i*(w.d:ℤ)| ≤ 2^(h+k) := by
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg w.d),pow_add]
    exact mul_le_mul (hv.2 i hi).2 hw.1 (by positivity) (by positivity)
  simp only [Split.join,trim_eq hi,he]
  exact ⟨h₁.trans (by omega),(abs_add_le _ _).trans ((add_le_add h₃ h₂).trans (by omega))⟩

/-- A larger budget is always allowed. -/
theorem Fits.mono {v : Node} {h k : ℕ} (hv : Fits v h) (hk : h ≤ k) : Fits v k := by
  have ht := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hk
  exact ⟨hv.1.trans ht,fun i hi => ⟨(hv.2 i hi).1.trans ht,(hv.2 i hi).2.trans ht⟩⟩

/-- A common width for the leaves at a given dyadic scale. -/
def baseBits (X : ℕ) : ℕ := 10*(E X+3)+7

/-- The individual integer input bound. -/
def cap (X : ℕ) : ℤ := 2^(E X+3)

/-- The word size covers every input through eight times the scale. -/
theorem cap_bound (X : ℕ) : (8*X:ℤ) ≤ cap X := by
  have h : (X:ℤ) ≤ 2^E X := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) X
  rw [cap,pow_add]
  norm_num
  omega

/-- Every fixed-size input factor is at most 128 times a power of the
common bound of degree at most ten. -/
theorem cap_power (X : ℕ) {t : ℕ} (ht : t ≤ 10) {c : ℤ} (hc : c ≤ 128) :
    c*cap X^t ≤ 2^baseBits X := by
  have hp : 1 ≤ cap X := one_le_pow₀ (by decide)
  have he : (2:ℤ)^baseBits X = 128*cap X^10 := by
    rw [baseBits,cap,pow_add,mul_comm 10,pow_mul]
    ring
  rw [he]
  exact mul_le_mul hc (pow_le_pow_right₀ hp ht) (by positivity) (by decide)

/-- The integer quadratic coefficient has a uniform degree-two budget. -/
theorem poly_bound {j u : ℕ} (hu : 0 < u) {W : ℤ} (hj : ((j+1:ℕ):ℤ) ≤ W)
    (hw : (u:ℤ) ≤ W) (i : ℕ) : |poly j u i| ≤ 25*W^2 := by
  have h₀ : 1 ≤ W := by omega
  have h₁ : |cert ((j+1:ℕ):ℤ) (u:ℤ)| ≤ 13*W^2 := by
    have h := cert_bound (by positivity : (0:ℚ) ≤ ((j+1:ℕ):ℚ))
      (by exact_mod_cast hu : (1:ℚ) ≤ u)
      (by exact_mod_cast hj : ((j+1:ℕ):ℚ) ≤ (W:ℚ)) (by exact_mod_cast hw)
    unfold cert at *
    exact_mod_cast h
  have h₂ : |4*(u:ℤ)+6*((j+1:ℕ):ℤ)-4| ≤ 10*W^2 := by
    rw [abs_of_nonneg (by omega : 0 ≤ 4*(u:ℤ)+6*((j+1:ℕ):ℤ)-4)]
    nlinarith
  have h₃ : |(2:ℤ)| ≤ 2*W^2 := by
    rw [abs_of_pos (by decide : (0:ℤ) < 2)]
    exact le_mul_of_one_le_right (by decide) (one_le_pow₀ h₀)
  unfold poly
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
  have part (q : Prop) [Decidable q] {a b : ℤ} (ha : |a| ≤ b) : |if q then a else 0| ≤ b := by
    split
    · exact ha
    · rw [abs_zero]; exact (abs_nonneg _).trans ha
  exact (add_le_add (add_le_add (part _ h₁) (part _ h₂)) (part _ h₃)).trans_eq (by ring)

/-- All binomial coefficients used in the order tree fit six bits. -/
theorem choose_bound {i : ℕ} (hi : i ≤ 4) : (Nat.choose (3+i) 3:ℤ) ≤ 35 := by
  exact_mod_cast (Nat.choose_le_choose 3 (by omega : 3+i ≤ 7)).trans (by decide)

/-- Exact small-entry bound for each order matrix. -/
theorem leaf_fits {j u X : ℕ} (hu : 0 < u) (hj : j < 2*X) (hw : u ≤ 6*X) :
    Fits (leaf j u) (baseBits X) := by
  have hc := cap_bound X
  have hm : 1 ≤ cap X := one_le_pow₀ (by decide)
  have ha : ((4*j+2:ℕ):ℤ) ≤ cap X := by omega
  have ht : ((u+(j+1):ℕ):ℤ) ≤ cap X := by omega
  have hv : ((j+1:ℕ):ℤ) ≤ cap X := by omega
  constructor
  · simp only [leaf, Int.natCast_mul,Int.natCast_pow]
    calc
      _ ≤ cap X * cap X^8 := by gcongr
      _ = 1*cap X^9 := by ring
      _ ≤ _ := cap_power _ (by decide) (by decide)
  intro i hi
  have h₁ := choose_bound hi
  have h₂ := poly_bound hu hv (by omega) i
  have h₃ := (pow_le_pow_left₀ (by positivity) ht (4-i)).trans
    (pow_le_pow_right₀ hm (show 4-i ≤ 4 by omega))
  simp only [leaf,trim_eq hi,abs_mul,abs_neg,abs_pow,Int.abs_natCast]
  constructor
  · calc
      _ ≤ cap X^5 * 35 * cap X^4 := by gcongr
      _ = 35*cap X^9 := by ring
      _ ≤ _ := cap_power _ (by decide) (by decide)
  · calc
      _ ≤ 25*cap X^2 * cap X^8 := by gcongr
      _ = 25*cap X^10 := by ring
      _ ≤ _ := cap_power _ (by decide) (by decide)

/-- Exact small-entry bound for the harmonic matrices. -/
theorem harmonic_fits {j X : ℕ} (hj : j < 6*X) :
    Fits (harmonic j) (baseBits X) := by
  have hc := cap_bound X
  have ht : ((j+1:ℕ):ℤ) ≤ cap X := by omega
  have hm : 1 ≤ cap X := one_le_pow₀ (by decide)
  have hd : ((j+1:ℕ):ℤ)^7 ≤ 2^baseBits X := by
    refine (pow_le_pow_left₀ (by positivity) ht 7).trans ?_
    simpa only [one_mul] using cap_power X (by decide : 7 ≤ 10) (by decide : (1:ℤ) ≤ 128)
  refine ⟨by simpa only [harmonic,Int.natCast_pow] using hd,?_⟩
  intro i hi
  have h₃ := (pow_le_pow_left₀ (by positivity) ht (4-i)).trans
    (pow_le_pow_right₀ hm (show 4-i ≤ 4 by omega))
  constructor
  · simp only [harmonic]
    split
    · simpa only [abs_of_nonneg (by positivity : 0 ≤ ((j+1:ℕ):ℤ)^7)] using hd
    · rw [abs_zero]; positivity
  · simp only [harmonic,trim_eq hi]
    rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ 2*5*6*cap X^4 := by gcongr <;> omega
      _ = 60*cap X^4 := by ring
      _ ≤ _ := cap_power _ (by decide) (by decide)

/-- Exact small-entry bound for the order-zero kernel. -/
theorem start_fits {u X : ℕ} (hu : u ≤ 6*X) : Fits (start u) (baseBits X) := by
  have hc := cap_bound X
  have ht : (u:ℤ) ≤ cap X := by omega
  have hm : 1 ≤ cap X := one_le_pow₀ (by decide)
  constructor
  · simp only [start,Int.natCast_pow]
    refine (pow_le_pow_left₀ (by positivity) ht 8).trans ?_
    simpa only [one_mul] using cap_power X (by decide : 8 ≤ 10) (by decide : (1:ℤ) ≤ 128)
  intro i hi
  simp only [start,trim_eq hi,abs_zero]
  refine ⟨?_,by positivity⟩
  have h₁ := choose_bound hi
  have h₃ := (pow_le_pow_left₀ (by positivity) ht (4-i)).trans
    (pow_le_pow_right₀ hm (show 4-i ≤ 4 by omega))
  rw [abs_of_nonneg (by positivity)]
  calc
    _ ≤ 2*35*cap X^4 := by gcongr
    _ = 70*cap X^4 := by ring
    _ ≤ _ := cap_power _ (by decide) (by decide)

end Split

end OddZeta.Search

#lint+ docBlameThm
