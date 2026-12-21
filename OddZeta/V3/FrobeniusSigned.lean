module

import Batteries.Tactic.Lint
public import OddZeta.V3.FrobeniusWeights
import Mathlib.Tactic.Abel

/-! # Evaluation of scalar identities at the parity element · v3.0.0

A signed reading records a finite sum of generalized eigenvectors
and its evaluation at the signs of their weights. It respects
addition and multiplication. An identically vanishing sequence
has zero reading by the directness of its two parity components.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

namespace Frobenius

variable {K : Type} [Field K] {W : Scale K}

/-- Finite combinations of generalized waves and their signed readings. -/
inductive Signed (W : Scale K) : (ℕ → K) → K → Prop where
  /-- On one generalized eigenvector only the constant term is needed. -/
  | wave {a s : K} {x : ℕ → K} :
      a ∈ band W s → x ∈ waves a → Signed W x (s * x 0)
  /-- Addition assembles any finite expression. -/
  | add {x y : ℕ → K} {a b : K} :
      Signed W x a → Signed W y b → Signed W (x+y) (a+b)

namespace Signed

variable {a b : K} {x y : ℕ → K}

/-- A constant keeps its value at the parity element. -/
theorem const (c : K) : Signed W (fun _ => c) c := by
  have hc : (fun _ : ℕ => c) ∈ waves (1 : K) := by
    refine mem_waves.mpr ⟨1,?_⟩
    rw [pow_one]
    funext n
    change c-1*c = 0
    rw [one_mul,sub_self]
  simpa only [one_mul] using wave W.unit hc

/-- A geometric sequence at an eigenvalue reads its sign. -/
theorem geometric (h : a ∈ band W b) : Signed W (fun n => a^n) b := by
  have ha : (fun n : ℕ => a^n) ∈ waves a := by
    refine mem_waves.mpr ⟨1,?_⟩
    rw [pow_one]
    funext n
    change a^(n+1) - a*a^n = 0
    rw [pow_succ',sub_self]
  simpa only [pow_zero,mul_one] using wave h ha

/-- Multiplication of signed readings, including repeated eigenvalues. -/
theorem mul (hx : Signed W x a) (hy : Signed W y b) : Signed W (x*y) (a*b) := by
  induction hx with
  | @wave u s x hu hx =>
    induction hy with
    | @wave v t y hv hy =>
      rw [mul_mul_mul_comm]
      exact wave (Scale.mul hu hv) (product hx hy)
    | add _ _ ih ik =>
      rw [mul_add,mul_add]
      exact ih.add ik
  | add _ _ ih ik =>
    rw [add_mul,add_mul]
    exact ih.add ik

/-- Split a reading into its positive and negative sign parts. -/
theorem parts (hx : Signed W x a) :
    ∃ u ∈ W.part 1, ∃ v ∈ W.part (-1), x = u+v ∧ a = u 0-v 0 := by
  induction hx with
  | @wave b s x hb hx =>
    rcases W.dichotomy hb with rfl|rfl
    · exact ⟨x,W.contains hb hx,0,Submodule.zero_mem _,by simp⟩
    · exact ⟨0,Submodule.zero_mem _,x,W.contains hb hx,by simp⟩
  | add _ _ ih ik =>
    obtain ⟨u,hu,v,hv,rfl,rfl⟩ := ih
    obtain ⟨p,hp,q,hq,rfl,rfl⟩ := ik
    refine ⟨u+p,Submodule.add_mem _ hu hp,v+q,Submodule.add_mem _ hv hq,?_,?_⟩
    · abel
    · simp only [Pi.add_apply]
      abel

/-- A vanishing sequence still vanishes after evaluating at the signs. -/
theorem zero [CharZero K] (hx : Signed W x a) (h : ∀ n, x n = 0) : a = 0 := by
  obtain ⟨u,hu,v,hv,he,rfl⟩ := hx.parts
  have hn : u = -v := eq_neg_of_add_eq_zero_left (he.symm.trans (funext h))
  have hh : u ∈ W.part (-1) := hn.symm ▸ (W.part (-1)).neg_mem hv
  have hz : u = 0 := (Submodule.disjoint_def.mp W.disjoint) u hu hh
  have hp : v = 0 := neg_eq_zero.mp (hn.symm.trans hz)
  rw [hz,hp,sub_self]

end Signed

end Frobenius
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
