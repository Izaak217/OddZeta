module

import Batteries.Tactic.Lint
public import OddZeta.V3.PeriodDerivative
public import OddZeta.V3.PeriodColumns

import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Convert

/-! # Resolving the determinant relation on each slot · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Period


open Elliptic Finset Polynomial
variable {F K T : Type} [Field F] [Field K] [Algebra F K]
    {W : Submodule F (T → K)} {M : T → Mat K} {u : T → K}

/-- The use of every homogeneous matrix entry against fixed other factors. -/
def Complete (W : Submodule F (T → K)) (M : T → Mat K) (u : T → K) : Prop :=
  ∀ r s k : ℕ, (fun t => component r s k (M t) * u t) ∈ W

/-- The elementary degree bound for the pencil in one column. -/
theorem pencil_bound (x : K × K) : (pencil x).natDegree ≤ 1 := by
  unfold pencil
  apply natDegree_add_le_of_degree_le
  · simp
  · simpa using (natDegree_mul_le (p := X) (q := C x.2))

/-- Entries outside the homogeneous range vanish. -/
theorem component_zero (r s k : ℕ) (M : Mat K) (h : r+s < k) :
    component r s k M = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  apply lt_of_le_of_lt _ h
  exact natDegree_mul_le_of_le
    (by simpa using natDegree_pow_le_of_le r (pencil_bound M.1))
    (by simpa using natDegree_pow_le_of_le s (pencil_bound M.2))

/-- Bounded slots with a varying bound contain every nonzero component. -/
theorem complete_of_columns
    (h : ∀ N (a : Slot N), (fun t => columns N (M t) a * u t) ∈ W) :
    Complete W M u := by
  intro r s k
  by_cases hk : k ≤ r+s
  · let a : Slot (r+s) := ⟨⟨r+s, Nat.lt_succ_self _⟩,
      ⟨r+s-k, Nat.lt_succ_iff.mpr (Nat.sub_le _ _)⟩,
      ⟨s, Nat.lt_succ_iff.mpr (Nat.le_add_left _ _)⟩⟩
    simpa only [columns, a, harmonic, Nat.add_sub_cancel, Nat.sub_sub_self hk] using h _ a
  · simp only [component_zero r s k _ (lt_of_not_ge hk), zero_mul]
    exact W.zero_mem

/-- Multiplication by the bottom entry of the first column. -/
theorem Complete.lower_left [CharZero F] (h : Complete W M u)
    (δ : F) (hd : ∀ t, det (M t) = algebraMap F K δ) :
    Complete W M (fun t => (M t).1.2 * u t) := by
  intro r s k
  let d : F := (r : F)+1+s
  have h0 : d ≠ 0 := by
    have h' : ((r+1+s : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simpa [d] using h'
  have hc := W.smul_mem (d⁻¹) (W.sub_mem
    (W.smul_mem ((k : F)+1) (h (r+1) s (k+1)))
    (W.smul_mem ((s : F)*δ) (h r (s-1) k)))
  convert hc using 1
  funext t
  simp only [Pi.smul_apply, Pi.sub_apply]
  simp only [Algebra.smul_def, map_inv₀, map_mul, map_add,
    map_natCast, map_one]
  rw [eq_inv_mul_iff_mul_eq₀ (((map_ne_zero (algebraMap F K)).mpr h0))]
  have he := raise_left (M t) r s k
  rw [hd] at he
  simp only [d, map_add, map_natCast, map_one]
  linear_combination -u t * he

/-- Multiplication by the bottom entry of the second column. -/
theorem Complete.lower_right [CharZero F] (h : Complete W M u)
    (δ : F) (hd : ∀ t, det (M t) = algebraMap F K δ) :
    Complete W M (fun t => (M t).2.2 * u t) := by
  intro r s k
  let d : F := (s : F)+1+r
  have h0 : d ≠ 0 := by
    have h' : ((s+1+r : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simpa [d] using h'
  have hc := W.smul_mem (d⁻¹) (W.add_mem
    (W.smul_mem ((k : F)+1) (h r (s+1) (k+1)))
    (W.smul_mem ((r : F)*δ) (h (r-1) s k)))
  convert hc using 1
  funext t
  simp only [Pi.smul_apply, Pi.add_apply]
  simp only [Algebra.smul_def, map_inv₀, map_mul, map_add,
    map_natCast, map_one]
  rw [eq_inv_mul_iff_mul_eq₀ (((map_ne_zero (algebraMap F K)).mpr h0))]
  have he := raise_right (M t) r s k
  rw [hd] at he
  simp only [d, map_add, map_natCast, map_one]
  linear_combination -u t * he

end OddZeta.V3.Period

#lint+ docBlameThm
