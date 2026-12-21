module

import Batteries.Tactic.Lint
public import OddZeta.V3.DepthTruncation
public import Mathlib.Data.List.Pairwise

import Mathlib.Tactic.Linarith

/-! # The inverted double series words and all their local inequalities · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Binary


/-- This tree produces F followed by n+1 copies of Z. -/
def block : ℕ → Tree
  | 0 => .pair
  | n+1 => .post (block n)

/-- The word for a single block of weight n+2. -/
theorem block_read (n : ℕ) :
    (block n).read = .F :: List.replicate (n+1) Letter.Z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [block, Tree.read, ih, List.cons_append, ← List.replicate_one (a := Letter.Z),
      ← List.replicate_add]

/-- The degree of the depth-one block. -/
theorem block_length (n : ℕ) : (block n).read.length = n + 2 := by
  simp [block_read]

/-- A formula without truncated subtraction for its binary code. -/
theorem block_code (n : ℕ) : code (block n).read + 1 = 2 ^ (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [block, Tree.read, code_append, pow_succ _ (n+1), ← ih]
    change code (block n).read * 2 + 1 + 1 = _
    omega

/-- Each cut of a single block has the prescribed order. -/
theorem block_ordered (n : ℕ) : (block n).ordered := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih,by simp [block_length],?_⟩
    rw [code_append, code_append, block_length, pow_succ _ (n+1), ← block_code]
    change code (block n).read * 2 + 1 < 1 * _ + _
    omega

/-- The full two-block cut is increasing precisely in the chosen direction. -/
theorem two_ordered {a b : ℕ} (h : b < a) :
    (Tree.join (block b) (block a)).ordered := by
  refine ⟨block_ordered _, block_ordered _, by simp [block_length, Nat.add_comm], ?_⟩
  have hp := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.succ_lt_succ h)
  rw [← block_code, ← block_code] at hp
  rw [code_append, code_append, block_length, block_length, pow_succ _ (a+1), pow_succ _ (b+1),
    ← block_code, ← block_code]
  nlinarith

/-- A sorted word is increasing in the order F, Z. -/
theorem Sorted.pairwise {w : List Letter} (h : Sorted w) : w.Pairwise (· ≤ ·) := by
  obtain ⟨a,b,rfl⟩ := h
  refine List.pairwise_append.mpr
    ⟨List.pairwise_replicate_of_refl, List.pairwise_replicate_of_refl, ?_⟩
  intro x hx y hy
  rw [(List.mem_replicate.mp hx).2,(List.mem_replicate.mp hy).2]
  decide

/-- The end of the first block and the start of the second give a ZF inversion. -/
theorem two_inverted (a b : ℕ) : ¬Sorted (Tree.join (block b) (block a)).read := by
  intro h
  have hp := (List.pairwise_append.mp h.pairwise).2.2
  have hz : Letter.Z ∈ (block b).read := by simp [block_read, List.replicate_succ]
  have hf : Letter.F ∈ (block a).read := by simp [block_read]
  exact (by decide : ¬Letter.Z ≤ Letter.F) (hp _ hz _ hf)

/-- The concrete word with summation orders a+2 and b+2. -/
theorem depth_two (a b : ℕ) (h : b < a) :
    ∃ t : Tree, t.read = (Letter.F :: List.replicate (b+1) Letter.Z) ++
      (Letter.F :: List.replicate (a+1) Letter.Z) ∧ t.ordered ∧ ¬Sorted t.read :=
  ⟨.join (block b) (block a),by simp [Tree.read, block_read], two_ordered h, two_inverted a b⟩

end OddZeta.V3.Binary

#lint+ docBlameThm
