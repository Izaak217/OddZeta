module

import Batteries.Tactic.Lint
public import OddZeta.V3.TensorDerivation



/-! # Vanishing of supported Lyndon brackets on every sorted coefficient path · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Binary


/-- Traversal order with F smaller than Z. -/
abbrev Letter := Bool

/-- The logarithmic form at one. -/
def Letter.F : Letter := false

/-- The logarithmic form at zero. -/
def Letter.Z : Letter := true

/-- Nontrivial standard bracket trees on the two letters. Any left
singleton is F and any right singleton is Z. Distinct orders or heights
of the two branches need not be specified for the vanishing argument. -/
inductive Tree where
  | pair
  | pre (t : Tree)
  | post (t : Tree)
  | join (s t : Tree)
  deriving Repr

/-- Underlying word. -/
def Tree.read : Tree → List Letter
  | .pair => [.F, .Z]
  | .pre t => .F :: t.read
  | .post t => t.read ++ [.Z]
  | .join s t => s.read ++ t.read

/-- The retained coefficient columns are F to a power followed by Z to a power. -/
def Sorted (w : List Letter) : Prop :=
  ∃ a b : ℕ, w = List.replicate a Letter.F ++ List.replicate b Letter.Z

/-- The shortest bracket is retained on a sorted path. -/
theorem sorted_pair : Sorted Tree.pair.read := ⟨1,1,rfl⟩

/-- Peeling the leading singleton does not remove an inversion. -/
theorem sorted_pre {t : Tree} (ht : Sorted t.read) : Sorted (Tree.pre t).read := by
  obtain ⟨a,b,h⟩ := ht
  exact ⟨a+1,b,by simp [Tree.read, h, List.replicate_succ]⟩

/-- Peeling the terminal singleton does not remove an inversion. -/
theorem sorted_post {t : Tree} (ht : Sorted t.read) : Sorted (Tree.post t).read := by
  obtain ⟨a,b,h⟩ := ht
  refine ⟨a,b+1,?_⟩
  rw [Tree.read, h, List.append_assoc, ← List.replicate_one (a := Letter.Z),
    ← List.replicate_add]

variable {A : Type} [Ring A]

/-- Evaluate after replacing every sibling pair by the same supported operator. -/
def Tree.act (X Y D : A) : Tree → A
  | .pair => D
  | .pre t => X * t.act X Y D - t.act X Y D * X
  | .post t => t.act X Y D * Y - Y * t.act X Y D
  | .join s t => s.act X Y D * t.act X Y D - t.act X Y D * s.act X Y D

/-- On the other marked points every nontrivial tree is killed. -/
theorem Tree.off (t : Tree) (X Y : A) : t.act X Y 0 = 0 := by
  induction t <;> simp_all [Tree.act]

/-- The subspace of products beginning with F and ending with Z. -/
def Corner (F Z W : A) : Prop := ∃ B : A, W = F * B * Z

/-- Left and right multiplication preserve the relevant one-sided ideals. -/
def Preserves (F Z X : A) : Prop :=
  (∃ L, X * F = F * L) ∧ (∃ R, Z * X = R * Z)

variable {F Z W U X Y D : A}

/-- The corner has zero product in the sorted representation. -/
theorem Corner.mul (h : Z * F = 0) (a : Corner F Z W) (b : Corner F Z U) : W * U = 0 := by
  obtain ⟨B,rfl⟩ := a
  obtain ⟨C,rfl⟩ := b
  simp only [mul_assoc, ← mul_assoc Z F, h, zero_mul, mul_zero]

/-- Left bracket with a first jump. -/
theorem Corner.left (h : Preserves F Z X) (a : Corner F Z W) :
    Corner F Z (X * W - W * X) := by
  obtain ⟨B,rfl⟩ := a
  obtain ⟨⟨L,hL⟩,⟨R,hR⟩⟩ := h
  refine ⟨L * B - B * R,?_⟩
  rw [mul_sub, sub_mul, ← mul_assoc X, ← mul_assoc X, hL, mul_assoc (F * B), hR]
  simp only [mul_assoc]

/-- Right bracket with a first jump. -/
theorem Corner.right (h : Preserves F Z X) (a : Corner F Z W) :
    Corner F Z (W * X - X * W) := by
  obtain ⟨B,hB⟩ := a.left h
  exact ⟨-B, by rw [mul_neg, neg_mul, ← hB, neg_sub]⟩

/-- Every nontrivial subtree takes its values in the corner. -/
theorem Tree.corner (t : Tree) (h : Z * F = 0) (hx : Preserves F Z X)
    (hy : Preserves F Z Y) (hd : Corner F Z D) : Corner F Z (t.act X Y D) := by
  induction t with
  | pair => exact hd
  | pre _ ih => exact ih.left hx
  | post _ ih => exact ih.right hy
  | join s t a b =>
    exact ⟨0, by rw [act, a.mul h b, b.mul h a, sub_zero, mul_zero, zero_mul]⟩

/-- An inverted Lyndon bracket kills sorted coefficients in every weight,
including coefficient paths on which the substituted pair is nonzero. -/
theorem Tree.inverted (t : Tree) (ht : ¬Sorted t.read)
    (h : Z * F = 0) (hx : Preserves F Z X) (hy : Preserves F Z Y)
    (hd : Corner F Z D) : t.act X Y D = 0 := by
  induction t with
  | pair => exact (ht sorted_pair).elim
  | pre t ih => simp [act, ih (fun hw => ht (sorted_pre hw))]
  | post t ih => simp [act, ih (fun hw => ht (sorted_post hw))]
  | join s t _ _ =>
    have a := s.corner h hx hy hd
    have b := t.corner h hx hy hd
    rw [act, a.mul h b, b.mul h a, sub_zero]

end OddZeta.V3.Binary

#lint+ docBlameThm
