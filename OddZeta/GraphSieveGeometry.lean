module

import Batteries.Tactic.Lint
public import OddZeta.GraphSieveLocal
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.GraphSieveGeometry · v0.3.1

The affine seed and all its translations stay in a common dyadic
block and inside a strict rounding window. The step bounds control
both the index coordinate and the homogeneous phase error.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Finset


variable {ι ξ : Type} {α β : ι → ℝ} {R E H h : ℝ} {z b : Option ι → ℤ}

/-- A simultaneous homogeneous approximation with bounded index. -/
def Short (α : ι → ℝ) (R E : ℝ) (z : Option ι → ℤ) : Prop :=
  |(z none:ℝ)| ≤ R ∧ ∀ i, |α i * z none - z (some i)| ≤ E

/-- Signed integral coordinates approximating the affine phases. -/
def Near (α β : ι → ℝ) (h : ℝ) (z : Option ι → ℤ) : Prop :=
  ∀ i, |α i * z none + β i - z (some i)| ≤ h

/-- Negation changes neither bound. -/
theorem Short.neg (hz : Short α R E z) : Short α R E (-z) := by
  refine ⟨by simpa using hz.1,fun i => ?_⟩
  simp only [Pi.neg_apply,Int.cast_neg,mul_neg,neg_sub_neg]
  rw [abs_sub_comm]
  exact hz.2 i

/-- Enlarge either bound. -/
theorem Short.mono {R' E' : ℝ} (hz : Short α R E z) (hr : R ≤ R') (he : E ≤ E') :
    Short α R' E' z :=
  ⟨hz.1.trans hr,fun i => (hz.2 i).trans he⟩

variable [Fintype ξ]

/-- Cost of combining finitely many steps with bounded real coefficients. -/
theorem combination_bound {f c : ξ → ℝ} (hf : ∀ j, |f j| ≤ E) (hc : ∀ j, |c j| ≤ H) :
    |∑ j, c j * f j| ≤ (Fintype.card ξ:ℝ) * H * E := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : ξ, H * E := sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul (hc j) (hf j) (abs_nonneg _) ((abs_nonneg _).trans (hc j))
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc]

/-- Both index and error are controlled under real linear combinations. -/
theorem Short.combo {A : ξ → Option ι → ℤ} (hA : ∀ j, Short α R E (A j))
    {c : ξ → ℝ} (hc : ∀ j, |c j| ≤ H)
    (hz : ∀ l, (z l:ℝ) = ∑ j, c j * (A j l:ℝ)) :
    Short α (Fintype.card ξ * H * R) (Fintype.card ξ * H * E) z := by
  constructor
  · rw [hz]
    exact combination_bound (fun j => (hA j).1) hc
  · intro i
    rw [hz,hz,mul_sum,← sum_sub_distrib]
    convert combination_bound (fun j => (hA j).2 i) hc using 2
    refine sum_congr rfl ?_
    intro j _
    ring

variable {A : ξ → Option ι → ℤ} {L : ℕ} {t : ξ → ℕ}

/-- A parameter in the half-open box only produces a small total shift. -/
theorem Short.shift [DecidableEq ξ] (hA : ∀ j, Short α R E (A j)) (ht : t ∈ box ξ L)
    (b : Option ι → ℤ) :
    Short α (Fintype.card ξ * (L:ℝ) * R) (Fintype.card ξ * (L:ℝ) * E)
      (row b A t - b) := by
  refine Short.combo hA (c := fun j => (t j:ℝ)) ?_ ?_
  · intro j
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (mem_box.mp ht j).le
  · intro l
    simp only [Pi.sub_apply,row,add_sub_cancel_left,Int.cast_sum,Int.cast_mul,
      Int.cast_natCast]
    exact sum_congr rfl fun j _ => mul_comm _ _

omit [Fintype ξ] in
/-- An affine seed plus a short shift remains an affine approximation. -/
theorem Near.add (hb : Near α β h b) (hz : Short α R E (z - b)) : Near α β (h + E) z := by
  intro i
  have he := hz.2 i
  simp only [Pi.sub_apply,Int.cast_sub] at he
  rw [show α i*z none + β i - z (some i) = (α i*b none + β i - b (some i)) +
    (α i*((z none:ℝ)-b none) - ((z (some i):ℝ)-b (some i))) by ring]
  exact (abs_add_le _ _).trans (add_le_add (hb i) he)

/-- Orienting towards the middle keeps every translated index in the block. -/
theorem inside {X : ℝ} (hl : X ≤ b none) (hr : (b none:ℝ) < 2*X)
    (hp : (b none:ℝ) < 3*X/2 → ∀ j, 0 ≤ A j none)
    (hn : ¬ (b none:ℝ) < 3*X/2 → ∀ j, A j none ≤ 0)
    (hs : Short α (X/4) E (row b A t - b)) :
    X ≤ row b A t none ∧ (row b A t none:ℝ) < 2*X := by
  have h := abs_le.mp hs.1
  simp only [Pi.sub_apply,Int.cast_sub] at h
  by_cases hm : (b none:ℝ) < 3*X/2
  · have hpos : b none ≤ row b A t none := le_add_of_nonneg_right
      (sum_nonneg fun j _ => mul_nonneg (hp hm j) (by positivity))
    exact ⟨hl.trans (by exact_mod_cast hpos),by linarith⟩
  · have hneg : row b A t none ≤ b none := add_le_of_nonpos_right
      (sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (hn hm j) (by positivity))
    exact ⟨by linarith,lt_of_le_of_lt (by exact_mod_cast hneg) hr⟩

omit [Fintype ξ] in
/-- A simple polynomial height for the two vectors in each determinant. -/
theorem coordinate_size {X : ℕ} (hX : 2 ≤ (X:ℝ))
    (hα : ∀ i, 2*|α i| + |β i| + 1 ≤ X)
    (h₀ : |(z none:ℝ)| ≤ 2*X) (hz : Near α β 1 z) (l : Option ι) :
    (z l).natAbs ≤ X^2 := by
  suffices |(z l:ℝ)| ≤ (X:ℝ)^2 by
    rw [← Int.cast_abs] at this
    have h : |z l| ≤ (X:ℤ)^2 := by exact_mod_cast this
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  cases l with
  | none => exact h₀.trans (by nlinarith)
  | some i =>
    have hβ : |β i| + 1 ≤ (|β i| + 1)*X :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    have h := mul_le_mul_of_nonneg_right (hα i) (Nat.cast_nonneg (α := ℝ) X)
    have h' := mul_le_mul_of_nonneg_left h₀ (abs_nonneg (α i))
    rw [← abs_mul] at h'
    have hr := abs_le.mp (hz i)
    have ha := abs_le.mp h'
    exact abs_le.mpr (by constructor <;> nlinarith [le_abs_self (β i),neg_le_abs (β i)])

end OddZeta.GraphSieve
end

#lint+ docBlameThm
