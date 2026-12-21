module

import Batteries.Tactic.Lint
public import OddZeta.V3.DepthRestriction
public import OddZeta.V3.SymbolRows



/-! # Exterior columns isolate one marked point without prescribing the coefficient paths · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Binary


variable {K V W U : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]
    {I O T : Type} {S : Set (Module.Dual K V)}

/-- Finite path data before any Lie brackets are taken. The auxiliary
blocks consist of sorted columns and the full regularized path to one. -/
structure Paths (K V W U I O T : Type) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U] where
  /-- Target blocks in traversed word coordinates. -/
  target : I → W →ₗ[K] V
  /-- Retained columns of older coefficient paths. -/
  old : O → U →ₗ[K] V
  /-- The regularized path between the two unit tangents. -/
  regular : W →ₗ[K] V
  /-- First shift on full words. -/
  F : Module.End K W
  /-- Second shift on full words. -/
  Z : Module.End K W
  /-- First shift on retained sorted words. -/
  f : Module.End K U
  /-- Second shift on retained sorted words. -/
  z : Module.End K U
  /-- A sorted word cannot contain Z followed by F. -/
  sorted : z*f = 0
  /-- Global homogeneous first jumps. -/
  move : T → Module.End K V
  /-- Kummer value at the pole one. -/
  a : I → T → K
  /-- Kummer value at the pole zero. -/
  b : I → T → K
  /-- The two adjacent entries on any selected endpoint. -/
  first : ∀ i u, Acts (target i) (move u) (jump F Z (a i u) (b i u))
  /-- The two adjacent entries on old endpoints need no rank assumption. -/
  earlier : ∀ j u, ∃ c e, Acts (old j) (move u) (jump f z c e)
  /-- Both weight-one coefficients of the regularized straight path vanish. -/
  mzv : ∀ u, Acts regular (move u) 0

namespace Paths

variable (P : Paths K V W U I O T)

/-- The exterior class evaluated on a pair of Kummer functionals. -/
def wedge (i : I) (v : T × T) : K := P.a i v.1 * P.b i v.2 - P.a i v.2 * P.b i v.1

/-- A simultaneous second jump and its prescribed targeted restrictions.
On a sorted block it may be any multiple of the sibling commutator. -/
def Supported (S : Set (Module.Dual K V)) (c : I → K) (D : Module.End K V) : Prop :=
  D ∈ TensorRow.stable S ∧
  (∀ i, Acts (P.target i) D (c i • (P.F * P.Z - P.Z * P.F))) ∧
  (∀ j, ∃ r : K, Acts (P.old j) D (r • (P.f * P.z - P.z * P.f))) ∧
  Acts P.regular D 0

/-- A single pair of first jumps realizes an exterior evaluation. -/
theorem sibling (hs : ∀ u, P.move u ∈ TensorRow.stable S) (v : T × T) :
    P.Supported S (flip P.wedge v) (P.move v.1 * P.move v.2 - P.move v.2 * P.move v.1) := by
  refine ⟨TensorRow.bracket (hs _) (hs _), ?_, ?_, ?_⟩
  · intro i
    simp only [flip, wedge, ← jump_comm]
    exact (P.first i v.1).comm (P.first i v.2)
  · intro j
    obtain ⟨a,b,h⟩ := P.earlier j v.1
    obtain ⟨c,d,h'⟩ := P.earlier j v.2
    exact ⟨a*d-c*b, by rw [← jump_comm]; exact h.comm h'⟩
  · simpa using (P.mzv v.1).comm (P.mzv v.2)

/-- Arbitrary sums of these restricted operators are realizable. -/
theorem combine (hs : ∀ u, P.move u ∈ TensorRow.stable S) {c : I → K}
    (hc : c ∈ Submodule.span K (Set.range (flip P.wedge))) :
    ∃ D, P.Supported S c D := by
  induction hc using Submodule.span_induction with
  | mem _ h => obtain ⟨v,rfl⟩ := h; exact ⟨_, P.sibling hs v⟩
  | zero =>
    refine ⟨0, Submodule.zero_mem _, fun _ _ => by simp, ?_, fun _ => by simp⟩
    exact fun _ => ⟨0, fun _ => by simp⟩
  | add c d _ _ hc hd =>
    obtain ⟨A,hA,tA,oA,mA⟩ := hc
    obtain ⟨B,hB,tB,oB,mB⟩ := hd
    refine ⟨A+B, Submodule.add_mem _ hA hB, fun i => ?_, fun j => ?_, ?_⟩
    · rw [Pi.add_apply, add_smul]; exact (tA i).add (tB i)
    · obtain ⟨a,ha⟩ := oA j
      obtain ⟨b,hb⟩ := oB j
      exact ⟨a+b, by rw [add_smul]; exact ha.add hb⟩
    · simpa using mA.add mB
  | smul r c _ hc =>
    obtain ⟨A,hA,tA,oA,mA⟩ := hc
    refine ⟨r • A, Submodule.smul_mem _ _ hA, fun i => ?_, fun j => ?_, ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, ← smul_smul]; exact (tA i).smul r
    · obtain ⟨a,ha⟩ := oA j
      exact ⟨r*a, by rw [← smul_smul]; exact ha.smul r⟩
    · simpa using mA.smul r

variable [Fintype I]

/-- The exterior rank hypothesis in the dual coordinates on finite tests. -/
def Separated : Prop :=
  ∀ c : I → K, (∀ v, ∑ i, c i * P.wedge i v = 0) → ∀ i, c i = 0

/-- Joint prescription of the sibling shifts over all selected points. -/
theorem prescribe (hs : ∀ u, P.move u ∈ TensorRow.stable S) (hw : P.Separated) (c : I → K) :
    ∃ D, P.Supported S c D := by
  apply P.combine hs
  apply Symbols.evaluation
  intro a h
  simp [hw a h]

/-- The exterior hypothesis ensures that each individual coordinate
pair admits at least one nonsingular test. -/
theorem nonsingular (hw : P.Separated) (i : I) : ∃ v, P.wedge i v ≠ 0 := by
  classical
  by_contra! h
  have hs := hw (Pi.single i 1) (by intro v; simp [Pi.single_apply, h]) i
  simp at hs

end Paths

end OddZeta.V3.Binary

#lint+ docBlameThm
