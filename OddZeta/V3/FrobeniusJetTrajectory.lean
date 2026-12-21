module

import Batteries.Tactic.Lint
public import OddZeta.V3.FrobeniusJetCalculus
public import OddZeta.V3.FrobeniusSpectrum

/-! # A polynomial reading for every finite-dimensional action · v3.0.0

Use generalized eigenspaces of the operator itself. Injectivity
removes the zero eigenvalue, with no diagonalizability hypothesis.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

namespace Frobenius

open Polynomial

variable {K : Type} [Field K]

open Module

variable [IsAlgClosed K] [CharZero K] {U : Type} [AddCommGroup U] [Module K U]
    [FiniteDimensional K U]

/-- Every scalar coordinate of an invertible linear action admits a
polynomial reading over an algebraically closed field. -/
theorem track_jet (T : End K U) (hi : Function.Injective T) (v : U) (f : U →ₗ[K] K) :
    ∃ p : K[X], Jet (track T f v) p := by
  have hv : v ∈ ⨆ a, T.maxGenEigenspace a := by
    rw [T.iSup_maxGenEigenspace_eq_top]
    exact Submodule.mem_top
  have h0 : track T f 0 = (fun _ => 0) := by
    funext n
    simp only [track,map_zero]
  induction hv using Submodule.iSup_induction' with
  | zero =>
    refine ⟨C 0,?_⟩
    rw [h0]
    exact Jet.const 0
  | add v w _ _ ih ik =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := ik
    have he : track T f (v+w) = track T f v + track T f w := by
      funext n
      simp only [track,map_add,Pi.add_apply]
    exact ⟨p+q,he.symm ▸ hp.add hq⟩
  | mem a v hv =>
    by_cases ha : a = 0
    · obtain ⟨m,hm⟩ := (End.mem_maxGenEigenspace T a v).mp hv
      rw [ha,zero_smul,sub_zero] at hm
      have hn : ∀ n : ℕ, (T^n) v = 0 → v = 0 := by
        intro n
        induction n with
        | zero => rw [pow_zero,one_apply_eq_self]; exact id
        | succ n ih =>
          rw [pow_succ',mul_apply_eq_comp]
          exact fun e => ih (hi (e.trans (map_zero T).symm))
      refine ⟨C 0,?_⟩
      rw [hn m hm,h0]
      exact Jet.const 0
    let u : Kˣ := Units.mk0 a ha
    obtain ⟨p,hp⟩ := wave_packet (a := u) (track_wave f hv)
    exact ⟨p,hp.symm ▸ Jet.wave u p⟩

variable {A G : Type} [Ring A] [Algebra K A] [FiniteDimensional K A] [Group G]

/-- Scalar coordinates of the powers in an arbitrary old finite
representation may be read over the polynomial ring. -/
theorem powers_jet (σ : G →* A) (s : G) (f : A →ₗ[K] K) :
    ∃ p : K[X], Jet (fun n : ℕ => f (σ (s^n))) p := by
  let T := LinearMap.mul K A (σ s)
  have hi : Function.Injective T := by
    have he (v : A) : σ s⁻¹ * T v = v := by
      change σ s⁻¹ * (σ s * v) = v
      rw [← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
    exact fun v w h => (he v).symm.trans ((congrArg _ h).trans (he w))
  have ht (n : ℕ) : (T^n) (1:A) = σ (s^n) := by
    induction n with
    | zero => rw [pow_zero,pow_zero,one_apply_eq_self,map_one]
    | succ n ih =>
      rw [pow_succ',pow_succ',mul_apply_eq_comp,ih,map_mul]
      rfl
  have he : track T f 1 = (fun n : ℕ => f (σ (s^n))) := by
    funext n
    rw [track,ht]
  rw [← he]
  exact track_jet T hi 1 f

end Frobenius

end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
