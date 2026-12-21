module

import Batteries.Tactic.Lint
public import OddZeta.V3.DepthWords



/-! # Truncation bounds and exact diagonal coefficients for the binary shifts · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Binary


variable {K W : Type} [Field K] [AddCommGroup W] [Module K W]
    {F Z A : Module.End K W} {u v : List Letter} {N : ℕ}

/-- A finite list of word columns in dual concatenation coordinates. -/
structure Truncation (F Z : Module.End K W) (N : ℕ) where
  /-- Columns up to the cut, extended arbitrarily above it. -/
  col : List Letter → W
  /-- The constant column is killed by both shifts. -/
  zero : ∀ b : Letter, (if b then Z else F) (col []) = 0
  /-- Removing the final letter in the column convention. -/
  step : ∀ (b c : Letter) (t : List Letter), t.length < N →
    (if b then Z else F) (col (t ++ [c])) = if b = c then col t else 0

namespace Truncation

variable (L : Truncation F Z N)

/-- At equal lengths a monomial reads its own column. Beyond that length it
annihilates the column. -/
theorem read (u v : List Letter) (h : v.length ≤ u.length) (hv : v.length ≤ N) :
    word F Z u (L.col v) = if u = v then L.col [] else 0 := by
  induction u using List.reverseRecOn generalizing v with
  | nil =>
    have he := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)
    subst v
    simp [word]
  | append_singleton t b ih =>
    rw [word_append, mul_apply_eq_comp]
    have hs : word F Z [b] = if b then Z else F := by simp [word]
    rw [hs]
    cases v using List.reverseRecOn with
    | nil => simp [L.zero]
    | append_singleton s c =>
      simp only [List.length_append, List.length_singleton, Nat.add_le_add_iff_right] at h hv
      rw [L.step b c s hv]
      by_cases hb : b = c
      · subst c
        rw [ite_eq_left rfl, ih s h (Nat.le_of_succ_le hv)]
        simp
      · have he : t ++ [b] ≠ s ++ [c] := by
          intro he
          have ha := congrArg List.getLast? he
          simp [hb] at ha
        simp [hb, he]

/-- Later monomials cannot affect an earlier reading. -/
theorem tail (h : Tail F Z u A) (hv : v.length ≤ N)
    (e : v.length < u.length ∨ (v.length = u.length ∧ code v ≤ code u)) :
    A (L.col v) = 0 := by
  induction h with
  | zero => rfl
  | higher w hw =>
    have hs : v.length ≤ w.length := by rw [← hw.1]; exact e.elim (·.le) (·.1.le)
    have he : w ≠ v := by
      rintro rfl
      exact e.elim (fun hl => (Nat.ne_of_lt hl) hw.1.symm)
        (fun he => (Nat.not_le_of_lt hw.2) he.2)
    rw [L.read _ _ hs hv, ite_eq_right he]
  | plus _ _ a b => rw [LinearMap.add_apply, a, b, add_zero]
  | minus _ _ a b => rw [LinearMap.sub_apply, a, b, sub_zero]

/-- On its pivot the leading word returns the unit column. -/
theorem pivot (h : Monic F Z u A) (hu : u.length ≤ N) : A (L.col u) = L.col [] := by
  have he := L.tail h hu (.inr ⟨rfl,le_rfl⟩)
  rw [LinearMap.sub_apply, L.read _ _ le_rfl hu, ite_eq_left rfl, sub_eq_zero] at he
  exact he

/-- A monic homogeneous operator kills all strictly earlier columns. -/
theorem earlier (h : Monic F Z u A) (hv : v.length ≤ N)
    (e : v.length < u.length ∨ Before v u) : A (L.col v) = 0 := by
  have he := L.tail h hv (e.imp_right fun hb => ⟨hb.1,hb.2.le⟩)
  have hl : v.length ≤ u.length := e.elim (·.le) (·.1.le)
  have hn : u ≠ v := by
    rintro rfl
    exact e.elim (Nat.lt_irrefl _) (fun hb => Nat.lt_irrefl _ hb.2)
  rw [LinearMap.sub_apply, L.read _ _ hl hv, ite_eq_right hn, sub_zero] at he
  exact he

/-- Every power beyond the truncation length kills all represented words. -/
theorem nil (h : Monic F Z u A) (hu : 0 < u.length) (hv : v.length ≤ N) :
    (A ^ (N+1)) (L.col v) = 0 := by
  have hp (d : ℕ) : ∃ w, d ≤ w.length ∧ Monic F Z w (A^d) := by
    induction d with
    | zero => exact ⟨[],le_rfl,by simp [Monic,word]; exact .zero⟩
    | succ d ih =>
      obtain ⟨s,hs,hm⟩ := ih
      rw [pow_succ]
      exact ⟨s++u,by rw [List.length_append]; exact Nat.add_le_add hs hu,hm.mul h⟩
  obtain ⟨s,hs,hm⟩ := hp (N+1)
  exact L.earlier hm hv (.inl (Nat.lt_of_le_of_lt hv hs))

end Truncation

/-- The empty word cannot occur as the first word of a bracket. -/
theorem Tree.positive (t : Tree) : 0 < t.read.length := by
  induction t <;> simp [read]; omega

end OddZeta.V3.Binary

#lint+ docBlameThm
