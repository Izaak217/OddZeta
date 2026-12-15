module

import Batteries.Tactic.Lint
public import OddZeta.PhaseBisectCenter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseBisectLinear · v0.3.1

Linear bit-length estimates are closed under all fixed rational expressions used by the jets.
-/

@[expose] public section

section
namespace OddZeta.Search.Phase.Bisect

open Finset

open Asym

/-- The two arguments are the logarithmic block size and a legal offset.
Each reduced rational has a linear dyadic exponent throughout this region. -/
def LinearBits (f : ℕ → ℕ → ℚ) : Prop :=
  ∃ C : ℕ, ∀ E e, e ≤ E → Short (C*(E+1)) (f E e)

namespace LinearBits

variable {f g : ℕ → ℕ → ℚ}

/-- Constant rational coefficients have a fixed representation. -/
theorem constant (x : ℚ) : LinearBits (fun _ _ => x) := by
  let k := max ⌈|x|⌉₊ x.den
  have hpow : k ≤ 2^k := k.lt_two_pow_self.le
  have h₁ : |x| ≤ 2^k := by
    have hc := (le_max_left _ _ : ⌈|x|⌉₊ ≤ k).trans hpow
    exact (Nat.le_ceil _).trans (by exact_mod_cast hc)
  have h₂ := (le_max_right _ _ : x.den ≤ k).trans hpow
  have hx : Short k x := ⟨h₁,h₂⟩
  exact ⟨k,fun E _ _ => hx.mono (Nat.le_mul_of_pos_right _ (by omega))⟩

/-- A legal offset itself fits within the linear budget. -/
theorem offset : LinearBits (fun _ e => (e:ℚ)) := by
  refine ⟨1,?_⟩
  intro E e he
  rw [one_mul]
  exact Short.nat (he.trans ((Nat.le_succ E).trans (E+1).lt_two_pow_self.le))

/-- Every block uses the stated four-times precision in the logarithm center. -/
theorem center : LinearBits (fun E _ => rationalCenter (4*E)) :=
  ⟨128,fun E _ _ => (center_bits (4*E)).mono (by omega)⟩

/-- Addition, allowing a single extra bit. -/
theorem add (hf : LinearBits f) (hg : LinearBits g) :
    LinearBits (fun E e => f E e+g E e) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a+b+1,fun E e h => ((ha E e h).add (hb E e h)).mono ?_⟩
  rw [add_mul,add_mul,one_mul]
  omega

/-- Subtraction, with the same estimate as addition. -/
theorem sub (hf : LinearBits f) (hg : LinearBits g) :
    LinearBits (fun E e => f E e-g E e) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a+b+1,fun E e h => ((ha E e h).sub (hb E e h)).mono ?_⟩
  rw [add_mul,add_mul,one_mul]
  omega

/-- A sign change preserves linear growth. -/
theorem neg (hf : LinearBits f) : LinearBits (fun E e => -f E e) := by
  simpa only [zero_sub] using (constant 0).sub hf

/-- Multiplication adds the corresponding height constants. -/
theorem mul (hf : LinearBits f) (hg : LinearBits g) :
    LinearBits (fun E e => f E e*g E e) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a+b,fun E e h => ?_⟩
  rw [add_mul]
  exact (ha E e h).mul (hb E e h)

/-- Dividing by a fixed rational needs only its fixed reciprocal. -/
theorem div_const (hf : LinearBits f) (c : ℚ) :
    LinearBits (fun E e => f E e/c) := by
  simpa only [div_eq_mul_inv] using hf.mul (constant c⁻¹)

/-- Every fixed power preserves linear growth. -/
theorem pow (hf : LinearBits f) (j : ℕ) :
    LinearBits (fun E e => (f E e)^j) := by
  induction j with
  | zero => simpa only [pow_zero] using constant 1
  | succ j ih => simpa only [pow_succ] using ih.mul hf

/-- Fixed finite sums preserve linear growth, with no restriction on the index type. -/
theorem sum {ι : Type} (L : Finset ι) (u : ι → ℕ → ℕ → ℚ)
    (h : ∀ i ∈ L, LinearBits (u i)) :
    LinearBits (fun E e => ∑ i ∈ L, u i E e) := by
  classical
  induction L using Finset.induction_on with
  | empty => simpa only [sum_empty] using constant 0
  | @insert i L hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

end LinearBits

end OddZeta.Search.Phase.Bisect
end

#lint+ docBlameThm
