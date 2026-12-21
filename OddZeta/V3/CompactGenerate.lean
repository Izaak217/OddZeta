module

import Batteries.Tactic.Lint
public import OddZeta.V3.CompactBridge

import Mathlib.Tactic.Abel

/-! # Generation by elementary symplectic motions · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Compact

open Module Symplectic
variable {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
variable {P : Form K V} {M : End K V} [FiniteDimensional K V]
variable {p : End K V → Prop} (step : ∀ x a N, p N → p (slide P x a * N))

omit [FiniteDimensional K V] in
include step in
/-- A successful final transvection can be reversed without leaving
a multiplicatively closed test. -/
theorem undo (x : V) (a : K) {N : End K V} (h : p (slide P x a * N)) : p N := by
  have e := step x (-a) _ h
  rwa [← mul_assoc,slide_inv,one_mul] at e

include step in
/-- Successively fix a specified vector, keeping every earlier fixed vector. -/
theorem fix_one (nd : Perfect P) (m : M ∈ Sp P) (v : V) :
    ∃ N ∈ Sp P, N v = v ∧ (∀ z, M z = z → N z = z) ∧ (p N → p M) := by
  by_cases e : M v = v
  · exact ⟨M,m,e,fun _ => id,id⟩
  by_cases h : P.ψ v (M v) = 0
  · obtain ⟨w,hw,hx,hy⟩ := bridge nd m e
    let u := M v + w
    have hu : P.ψ u (M v) ≠ 0 := by
      unfold u
      rwa [map_add,LinearMap.add_apply,alt,zero_add]
    have hk : P.ψ v u ≠ 0 := by
      unfold u
      rw [map_add,h,zero_add,P.skew]
      exact neg_ne_zero.mpr hy
    refine ⟨_,sp_mul (slide_mem P (v-u) (P.ψ v u)⁻¹)
      (sp_mul (slide_mem P (u-M v) (P.ψ u (M v))⁻¹) m),?_,?_,?_⟩
    · rw [mul_apply_eq_comp,mul_apply_eq_comp,move hu,move hk]
    · intro z hz
      have ha : P.ψ (u-M v) z = 0 := by rw [show u-M v = w by unfold u; abel,hw z hz]
      have hb : P.ψ (v-u) z = 0 := by
        rw [show v-u = -(M v-v)-w by unfold u; abel,map_sub,LinearMap.sub_apply,
          map_neg,LinearMap.neg_apply,shift_orthogonal m v hz,hw z hz,neg_zero,sub_zero]
      rw [mul_apply_eq_comp,mul_apply_eq_comp,hz,slide_fixed ha,slide_fixed hb]
    · intro hn
      exact undo step _ _ (undo step _ _ hn)
  · refine ⟨_,sp_mul (slide_mem P (v-M v) (P.ψ v (M v))⁻¹) m,?_,?_,undo step _ _⟩
    · rw [mul_apply_eq_comp,move h]
    · intro z hz
      have ha : P.ψ (v-M v) z = 0 := by
        rw [← neg_sub,map_neg,LinearMap.neg_apply,shift_orthogonal m v hz,neg_zero]
      rw [mul_apply_eq_comp,hz,slide_fixed ha]

include step in
/-- Transvections generate the entire symplectic group. -/
theorem generated (nd : Perfect P) (one : p 1) (m : M ∈ Sp P) : p M := by
  classical
  let b := finBasis K V
  have h (s : Finset (Fin (finrank K V))) :
      ∃ N ∈ Sp P, (∀ i ∈ s, N (b i) = b i) ∧ (p N → p M) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨M,m,by simp,id⟩
    | @insert i s _ ih =>
      obtain ⟨N,hN,hb,hp⟩ := ih
      obtain ⟨R,hR,hf,hh,hr⟩ := fix_one step nd hN (b i)
      refine ⟨R,hR,?_,fun t => hp (hr t)⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hs
      · exact hf
      · exact hh _ (hb j hs)
  obtain ⟨N,_,hn,hp⟩ := h Finset.univ
  have e : N = 1 := b.ext (fun i => hn i (Finset.mem_univ _))
  exact hp (e.symm ▸ one)

end OddZeta.V3.Compact

#lint+ docBlameThm
