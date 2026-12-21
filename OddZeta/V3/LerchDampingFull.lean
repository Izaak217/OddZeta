module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDampingLarge
public import OddZeta.V3.LerchDampingReduced
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Large-base rank on every finite set of root-of-unity phases · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Damping

open Finset
open scoped Classical

open ZMod

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {d e N M Q : ℕ} [NeZero e] [NeZero Q] [NeZero N]
variable {A : ℝ} {t : ℂ} {v : ℂ → V} {U : Submodule ℂ V}

/-- The arithmetic data at one level, at the actual complementary classes.
The rotation fixes U. Only the primitive places are required to vanish on U. -/
structure LevelData (d e M Q : ℕ) [NeZero e] [NeZero Q]
    (A : ℝ) (t : ℂ) (v : ℂ → V) (U : Submodule ℂ V) where
  /-- One generating rotation. -/
  turn : V →ₗ[ℂ] V
  /-- Classes of units in the fixed field are fixed by the rotation. -/
  fixed : ∀ y ∈ U, turn y = y
  /-- Rotation on the actual complementary classes. -/
  action : ∀ b : ZMod Q, turn (v (1 - t * stdAddChar b)) =
    v (1 - t * stdAddChar (b + (M : ZMod Q)))
  /-- The finite orbit and norm tables on any prospective support.
  No assumption of a relation is made here. -/
  tables : ∀ w : ZMod Q → ℂ, w ≠ 0 → supportLCM e w = M →
    ∃ C : Table d e A t w (fun b => v (1 - t * stdAddChar b)) U, C.Large
  /-- Extensions of phase embeddings and all their rotations. -/
  logOrbits : ∀ u : (ZMod Q)ˣ, ∃ (s : ℂ) (a : ℝ),
    LogOrbit e (fun b => v (1 - t * stdAddChar b)) u s ∧ ‖s‖ ^ e = a⁻¹ ∧ A ≤ a

/-- Arithmetic inputs on the original level and on the levels after kernel
compression. Each level may use its own compatible places and rotations. -/
def Levels (d N : ℕ) (A : ℝ) (t : ℂ) (v : ℂ → V) (U : Submodule ℂ V) : Prop :=
  ∀ (e h M Q : ℕ) [NeZero e] [NeZero Q], N = e * h → Q = e * M →
    Nonempty (LevelData d e M Q A (t ^ h) v U)

/-- No compressed relation can survive under the norm and rotation inputs. -/
theorem no_reduced (hd : 0 < d) (ht : Radical t) (H : Levels d N A t v U)
    {m : ℕ} (R : Reduced N e m v t U) : False := by
  have hh : 0 < R.h := Nat.pos_of_ne_zero fun h =>
    NeZero.ne N (by rw [R.level, h, mul_zero])
  obtain ⟨D⟩ := H e R.h R.M R.Q R.level R.full
  obtain ⟨C, hC⟩ := D.tables R.w R.nonzero R.minimal
  exact C.rank R.full hd hC (ht.pow hh) R.χ R.faithful R.nonzero R.shift
    R.minimal D.turn D.fixed D.action D.logOrbits R.relation

/-- Independence modulo U at the original level, with no restriction on the
coefficients. The proof extracts an active frequency and compresses its kernel. -/
theorem full_rank (hd : 0 < d) (hv : IsBracket v) (ht : Radical t)
    (ha : t ∈ algebraicClosure ℚ ℂ) (H : Levels d N A t v U)
    (hQ : Q = N * M) :
    LinearIndependent ℂ (fun b : ZMod Q => U.mkQ (v (1 - t * stdAddChar b))) := by
  obtain ⟨D⟩ := H N 1 M Q (by rw [mul_one]) hQ
  rw [pow_one] at D
  rw [Fintype.linearIndependent_iff]
  intro w hw b
  by_contra hb
  have hu : (∑ j, w j • v (1 - t * stdAddChar j)) ∈ U := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change U.mkQ _ = 0
    simpa only [map_sum, _root_.map_smul] using hw
  obtain ⟨s, hs⟩ := component_exists N M w hb
  have : NeZero (frequencyOrder s) := ⟨(frequency_pos s).ne'⟩
  obtain ⟨R⟩ := reduce_component hQ hv ht ha w U hu D.turn D.fixed D.action s b hs
  exact no_reduced hd ht H R

omit [NeZero Q] in
/-- Any finite list of distinct root-of-unity phases, including phases outside
the group of N-th roots. The common denominator of the radical is kept fixed. -/
theorem phases_rank {I : Type*} [Fintype I] (hd : 0 < d) (hv : IsBracket v)
    (ht : Radical t) (ha : t ∈ algebraicClosure ℚ ℂ) (H : Levels d N A t v U)
    (η : I → ℂ) (hi : Function.Injective η) (hη : ∀ i, ∃ m : ℕ, 0 < m ∧ η i ^ m = 1) :
    LinearIndependent ℂ (fun i => U.mkQ (v (1 - t * η i))) := by
  choose n hn hpow using hη
  let m := ∏ i, n i
  have hm : 0 < m := prod_pos fun i _ => hn i
  have : NeZero (N * m) := ⟨(Nat.mul_pos (NeZero.pos _) hm).ne'⟩
  have hh (i) : η i ^ (N * m) = 1 := by
    obtain ⟨k, hk⟩ := show n i ∣ N * m from
      dvd_mul_of_dvd_right (dvd_prod_of_mem n (mem_univ i)) _
    rw [hk, pow_mul, hpow, one_pow]
  choose j hj using fun i => (phase_unique (hh i)).exists
  have hinj : Function.Injective j := fun i k h => hi (by rw [← hj i, ← hj k, h])
  have hr := (full_rank hd hv ht ha H (show N * m = N * m from rfl)).comp j hinj
  simpa only [Function.comp_def, hj] using hr


end OddZeta.V3.Lerch.Damping
end

#lint+ docBlameThm
