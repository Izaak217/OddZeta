module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaMotionField
public import OddZeta.V3.BetaMotionRotation
import Mathlib.Tactic.Abel

/-! # Comparing division choices on the full pure kernel · v3.0.0

Faithful torsion markings give the crossed law on the entire group.
On the kernel of the rational representation, complete torsion
markings also remove the ambiguity in the division points. The
same argument compares endpoints differing by any torsion class.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta

open Elliptic (rationalPoints)

namespace TateModule

variable {Γ R J : Type} [Group Γ] [Fintype R] (T : TateModule Γ R)
    {K : Type} [Field K] [Algebra ℚ_[2] K]

/-- Each finite torsion marking is faithful and includes every
geometric point killed by the indicated power of two. -/
structure Full : Prop where
  /-- Different residue vectors give different geometric points. -/
  faithful : ∀ a, Function.Injective (T.torsion a)
  /-- All torsion at this level occurs. -/
  onto : ∀ a : ℕ, ∀ y : T.A, (2^a : ℕ) • y = 0 → ∃ v, T.deck a v = y

/-- The entire system of marked deck transformations detects each vector. -/
theorem deck_ext (h : T.Full) {x y : R → ℤ_[2]}
    (he : ∀ a, T.deck a x = T.deck a y) : x = y := by
  funext i
  exact PadicInt.ext_of_toZModPow.mp fun a => congrFun (h.faithful a (he a)) i

/-- The division formula implies the crossed law without assumptions
on the choice of roots at different levels. -/
theorem crossed (h : T.Full) {p : J → rationalPoints T.τ} {z : Γ → J → R → ℤ_[2]}
    (hz : T.Lifts p z) (g k : Γ) (j : J) :
    z (g*k) j = z g j + T.lattice g (z k j) := by
  apply T.deck_ext h
  intro a
  obtain ⟨v,_,hv⟩ := hz a j
  have he := hv (g*k)
  rw [map_mul, mul_apply_eq_comp, hv, map_add, T.action, hv] at he
  rw [map_add]
  apply add_right_cancel (b := v)
  rw [← he]
  abel

omit [Fintype R] in
/-- Lattice addition agrees with addition after changing the coefficient field. -/
theorem embed_add (x y : R → ℤ_[2]) : embed K (x + y) = embed K x + embed K y := by
  funext i
  simp [embed]

omit [Fintype R] in
/-- Lattice multiplication by an integer commutes with changing coefficients. -/
theorem embed_nsmul (m : ℕ) (x : R → ℤ_[2]) : embed K (m • x) = m • embed K x := by
  funext i
  simp [embed,nsmul_eq_mul]

/-- Extending coefficients carries the lattice action to the rational matrix action. -/
theorem embed_lattice (g : Γ) (x : R → ℤ_[2]) :
    embed K (T.lattice g x) = T.act K g (embed K x) := by
  funext i
  simp [embed,T.rational,act]

/-- Acting trivially over a splitting field fixes every marked torsion point. -/
theorem torsion_fixed (h : T.Full) {g : Γ} (hg : ∀ v, T.act K g v = v) (a : ℕ)
    (y : T.A) (hy : (2^a : ℕ) • y = 0) : T.τ g y = y := by
  obtain ⟨v,rfl⟩ := h.onto a y hy
  rw [T.action]
  congr 1
  have he : embed K (T.lattice g v) = embed K v := (T.embed_lattice g v).trans (hg _)
  funext i
  exact PadicInt.ext ((algebraMap ℚ_[2] K).injective (congrFun he i))

/-- Displacements of torsion-equivalent multiples coincide on the
pure kernel, even when the chosen division points are unrelated. -/
theorem multiple (h : T.Full) {L : Type}
    {p : J → rationalPoints T.τ} {q : L → rationalPoints T.τ}
    {x : Γ → J → R → ℤ_[2]} {y : Γ → L → R → ℤ_[2]}
    (hx : T.Lifts p x) (hy : T.Lifts q y) {g : Γ} (hg : ∀ v, T.act K g v = v)
    (j : J) (l : L) (n m : ℕ) (hm : m ≠ 0)
    (he : m • (q l).val = m • (n • (p j).val)) : y g l = n • x g j := by
  have hh : m • y g l = m • (n • x g j) := by
    apply T.deck_ext h
    intro a
    obtain ⟨r,hr,er⟩ := hx a j
    obtain ⟨s,hs,es⟩ := hy a l
    have hk : (2^a : ℕ) • (m • s - m • (n • r)) = 0 := by
      rw [smul_sub, smul_comm _ m s, smul_comm _ m (n • r), smul_comm _ n r, hr, hs,
        he, sub_self]
    have hf := T.torsion_fixed h hg a _ hk
    rw [map_sub, map_nsmul, map_nsmul, map_nsmul, es, er, smul_add, smul_add,
      smul_add] at hf
    rw [map_nsmul, map_nsmul, map_nsmul]
    calc
      _ = (m • T.deck a (y g l) + m • s -
          (m • (n • T.deck a (x g j)) + m • (n • r))) -
          (m • s - m • (n • r)) + m • (n • T.deck a (x g j)) := by abel
      _ = _ := by rw [hf, sub_self, zero_add]
  funext i
  have hi := congrFun hh i
  simp only [Pi.smul_apply, nsmul_eq_mul] at hi ⊢
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm) hi

end TateModule
end OddZeta.V3.Beta

#lint+ docBlameThm
