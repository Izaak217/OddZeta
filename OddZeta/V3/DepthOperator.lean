module

import Batteries.Tactic.Lint
public import OddZeta.V3.DepthMarking
public import OddZeta.V3.TensorTriangular

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # An inverted word at one point with all old readings fixed · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Binary


variable {K V W U : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]
    {I O T : Type} {S : Set (Module.Dual K V)}

namespace Paths

variable (P : Paths K V W U I O T)

/-- A first jump with specified restriction at one endpoint. -/
def LetterAt (S : Set (Module.Dual K V)) (i : I) (L : Module.End K W)
    (X : Module.End K V) : Prop :=
  X ∈ TensorRow.stable S ∧ Acts (P.target i) X L ∧
  (∀ j, ∃ a b, Acts (P.old j) X (jump P.f P.z a b)) ∧
  (∀ j, ∃ Y, Acts (P.target j) X Y) ∧ Acts P.regular X 0

/-- The same coefficients are used in every block. -/
theorem assemble (hs : ∀ u, P.move u ∈ TensorRow.stable S) (i : I)
    (u v : T) (a b : K) :
    P.LetterAt S i (jump P.F P.Z (a * P.a i u + b * P.a i v) (a * P.b i u + b * P.b i v))
      (a • P.move u + b • P.move v) := by
  have e (F Z : Module.End K W) (s t c d : K) :
      jump F Z (a*s + b*c) (a*t + b*d) = a • jump F Z s t + b • jump F Z c d := by
    simp only [jump, add_smul, smul_add, smul_smul]
    exact add_add_add_comm _ _ _ _
  refine ⟨Submodule.add_mem _ (Submodule.smul_mem _ _ (hs u)) (Submodule.smul_mem _ _ (hs v)),
    ?_, ?_, ?_, ?_⟩
  · rw [e]; exact ((P.first i u).smul a).add ((P.first i v).smul b)
  · intro j
    obtain ⟨s,t,hu⟩ := P.earlier j u
    obtain ⟨c,d,hv⟩ := P.earlier j v
    refine ⟨a*s+b*c, a*t+b*d, ?_⟩
    have hh := (hu.smul a).add (hv.smul b)
    convert hh using 1
    simp only [jump, add_smul, smul_add, smul_smul]
    exact add_add_add_comm _ _ _ _
  · exact fun j => ⟨_, ((P.first j u).smul a).add ((P.first j v).smul b)⟩
  · simpa using ((P.mzv u).smul a).add ((P.mzv v).smul b)

variable [Fintype I]

/-- Inverting the two-by-two weight-one matrix, separately at each point. -/
theorem letters (hs : ∀ u, P.move u ∈ TensorRow.stable S) (hw : P.Separated) (i : I) :
    (∃ X, P.LetterAt S i P.F X) ∧ (∃ Y, P.LetterAt S i P.Z Y) := by
  obtain ⟨⟨u,v⟩,h⟩ := P.nonsingular hw i
  simp only [wedge] at h
  let d := P.a i u * P.b i v - P.a i v * P.b i u
  have hd : d ≠ 0 := h
  constructor
  · have hi := P.assemble hs i u v (P.b i v / d) (-(P.b i u) / d)
    have e : P.b i v / d * P.a i u + -(P.b i u) / d * P.a i v = 1 := by
      field_simp; unfold d; ring
    have z : P.b i v / d * P.b i u + -(P.b i u) / d * P.b i v = 0 := by ring
    rw [e,z,jump,one_smul,zero_smul,add_zero] at hi
    exact ⟨_,hi⟩
  · have hi := P.assemble hs i u v (-(P.a i v) / d) (P.a i u / d)
    have z : -(P.a i v) / d * P.a i u + P.a i u / d * P.a i v = 0 := by ring
    have e : -(P.a i v) / d * P.b i u + P.a i u / d * P.b i v = 1 := by
      field_simp; unfold d; ring
    rw [z,e,jump,zero_smul,one_smul,zero_add] at hi
    exact ⟨_,hi⟩

/-- The unmodified binary Lie polynomial on the designated path. -/
def standard (t : Tree) : Module.End K W := t.act P.F P.Z (P.F * P.Z - P.Z * P.F)

/-- The restrictions required of a localized homogeneous operator. -/
structure Localized (S : Set (Module.Dual K V)) (i : I) (t : Tree) (D : Module.End K V) :
    Prop where
  /-- Every original polynomial relation is stable. -/
  mem : D ∈ TensorRow.stable S
  /-- Standard Lyndon operator at this point. -/
  here : Acts (P.target i) D (P.standard t)
  /-- Other selected points remain fixed. -/
  away : ∀ j, j ≠ i → ∀ v, D (P.target j v) = 0
  /-- Old sorted coefficients remain fixed even at high weights. -/
  older : ∀ j w, D (P.old j w) = 0
  /-- All ordinary multiple zeta columns remain fixed. -/
  ordinary : ∀ v, D (P.regular v) = 0

/-- Substitute the supported second jump at every sibling pair. -/
theorem locate (hs : ∀ u, P.move u ∈ TensorRow.stable S)
    (hw : P.Separated) (i : I) (t : Tree) (ht : ¬Sorted t.read) :
    ∃ A, P.Localized S i t A := by
  classical
  obtain ⟨⟨X,hx,tx,ox,ax,mx⟩,⟨Y,hy,ty,oy,ay,my⟩⟩ := P.letters hs hw i
  obtain ⟨D,hd,td,od,md⟩ := P.prescribe hs hw (Pi.single i 1)
  refine ⟨_,t.stable hx hy hd, ?_, ?_, ?_, ?_⟩
  · have h := td i
    rw [Pi.single_eq_same, one_smul] at h
    exact t.restrict tx ty h
  · intro j hj v
    obtain ⟨_, ha⟩ := ax j
    obtain ⟨_, hb⟩ := ay j
    have h := td j
    rw [Pi.single_eq_of_ne hj, zero_smul] at h
    rw [t.restrict ha hb h v, t.off]; exact map_zero _
  · intro j w
    obtain ⟨a,b,ha⟩ := ox j
    obtain ⟨c,e,hb⟩ := oy j
    obtain ⟨k,hk⟩ := od j
    exact t.sorted_fixed ht P.sorted ha hb hk w
  · intro v
    rw [t.restrict mx my md v, t.off]; exact map_zero _

end Paths

end OddZeta.V3.Binary

#lint+ docBlameThm
