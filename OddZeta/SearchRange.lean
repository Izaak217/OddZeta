module

import Batteries.Tactic.Lint
public import OddZeta.SearchQueries
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchRange · v0.3.1

Both bisections use only the indicated finite range even with inconsistent comparisons.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

namespace Queries

/-- A search outcome stays between its lower endpoint and the larger
endpoint. This form covers empty subintervals after the final comparison. -/
theorem seek_bounds (f : ℕ → Ordering) (d l r : ℕ) :
    l ≤ seek f d l r ∧ seek f d l r ≤ max l r := by
  induction d generalizing l r with
  | zero => simp [seek]
  | succ d ih =>
    rw [seek]
    split
    · dsimp only
      cases f ((l+r)/2) <;> dsimp only
      · have h := ih l ((l+r)/2-1)
        omega
      · omega
      · have h := ih ((l+r)/2+1) r
        omega
    · omega

/-- No response outside the closed interval can affect the outcome. -/
theorem seek_agree {f g : ℕ → Ordering} (d l r : ℕ)
    (h : ∀ i, l ≤ i → i ≤ r → f i = g i) : seek f d l r = seek g d l r := by
  induction d generalizing l r with
  | zero => rfl
  | succ d ih =>
    rw [seek,seek]
    split
    · dsimp only
      rw [h _ (by omega) (by omega)]
      cases g ((l+r)/2)
      · exact ih _ _ (fun i hi hj => h i hi (by omega))
      · rfl
      · exact ih _ _ (fun i hi hj => h i (by omega) hj)
    · rfl

/-- Even an inconsistent sign pair leads to a start in the closed interval. -/
theorem bracket_bounds (f : ℕ → ℚ) (d l r : ℕ) (hl : l ≤ r) :
    l ≤ bracket f d l r ∧ bracket f d l r ≤ r := by
  induction d generalizing l r with
  | zero => simp [bracket,hl]
  | succ d ih =>
    rw [bracket]
    split
    · dsimp only
      split
      · have h := ih ((l+r)/2) r (by omega)
        omega
      · have h := ih l ((l+r)/2) (by omega)
        omega
    · omega

/-- The bracketing search only inspects signs from the closed interval. -/
theorem bracket_agree {f g : ℕ → ℚ} (d l r : ℕ)
    (h : ∀ i, l ≤ i → i ≤ r → f i = g i) : bracket f d l r = bracket g d l r := by
  induction d generalizing l r with
  | zero => rfl
  | succ d ih =>
    rw [bracket,bracket]
    split
    · dsimp only
      rw [h _ (by omega) (by omega)]
      split
      · exact ih _ _ (fun i hi hj => h i (by omega) hj)
      · exact ih _ _ (fun i hi hj => h i hi (by omega))
    · rfl

/-- A rational order test with replaceable mass differences, first
moment differences and slopes. The second index is the start minus one. -/
def orderWith (a c g : ℕ → ℕ → ℚ) (l r n : ℕ) : Ordering :=
  if 0 < a n l then .lt
  else if a n r < 0 then .gt
  else if l = r then .eq
  else
    let j := adjacent (a n) l r
    sign (c n j - g n j * a n j)

/-- An arbitrary oracle extension preserves the exact order decision. -/
theorem orderWith_eq {a c g : ℕ → ℕ → ℚ} {l r n : ℕ} (hl : l ≤ r) {x y : ℚ}
    (h : ∀ j, l ≤ j → j ≤ r →
      a n j = diffA x n j ∧ c n j = diffC y n j ∧ g n j = slope n (j+1)) :
    orderWith a c g l r n = orderChoice x y l r n := by
  have he : adjacent (a n) l r = adjacent (diffA x n) l r :=
    bracket_agree _ _ _ (fun j hj hk => (h j hj hk).1)
  have ht : l ≤ adjacent (diffA x n) l r ∧ adjacent (diffA x n) l r ≤ r :=
    bracket_bounds _ _ _ _ hl
  obtain ⟨ha,hc,hg⟩ := h _ ht.1 ht.2
  simp only [orderWith, orderChoice, chord, (h l le_rfl hl).1, (h r hl le_rfl).1,
    he,ha,hc,hg]

/-- Introduce both exact row oracles and the slope oracle explicitly. -/
def trialWith (b : Box) (s : ℕ) (a c g : ℕ → ℕ → ℚ) : ℕ × ℕ :=
  let n := 2 * bisect (fun i => orderWith a c g (b.left-1) (b.right-1) (2*i+s))
    (b.lo/2) (b.hi/2) + s
  (n,bisect (fun j => sign (-a n j)) (b.left-1) (b.right-1) + 1)

/-- Both parities use orders within one of the given order interval,
and all tested starts stay in the original closed start interval. -/
def near (b : Box) (n N : ℕ) : Prop :=
  b.lo ≤ n+1 ∧ n ≤ b.hi+1 ∧ b.left ≤ N ∧ N ≤ b.right

/-- Range and oracle agreement for both levels of the search, without
any condition on the rational targets. -/
theorem trialWith_eq {b : Box} (hb : b.Valid) {s : ℕ} (hs : s < 2)
    {a c g : ℕ → ℕ → ℚ} {x y : ℚ}
    (h : ∀ n j, near b n (j+1) →
      a n j = diffA x n j ∧ c n j = diffC y n j ∧ g n j = slope n (j+1)) :
    trialWith b s a c g = b.trial x y s ∧ near b (b.trial x y s).1 (b.trial x y s).2 := by
  have h₁ : b.lo/2 ≤ b.hi/2 := Nat.div_le_div_right hb.2.1
  have h₂ : b.left-1 ≤ b.right-1 := Nat.sub_le_sub_right hb.2.2.2 _
  have h₃ := hb.2.2.1
  have h₄ := hb.2.2.2
  let f := fun i => orderChoice x y (b.left-1) (b.right-1) (2*i+s)
  have he : bisect (fun i => orderWith a c g (b.left-1) (b.right-1) (2*i+s))
      (b.lo/2) (b.hi/2) = bisect f (b.lo/2) (b.hi/2) := by
    apply seek_agree
    intro i hi hj
    exact orderWith_eq (n := 2*i+s) h₂ (fun j hl hr => h (2*i+s) j (by unfold near; omega))
  let n := 2*bisect f (b.lo/2) (b.hi/2)+s
  have hn : b.lo ≤ n+1 ∧ n ≤ b.hi+1 := by
    have ht := seek_bounds f (E (b.hi/2-b.lo/2+1)) (b.lo/2) (b.hi/2)
    unfold n bisect
    unfold E at ht
    omega
  have ht : bisect (fun j => sign (-a n j)) (b.left-1) (b.right-1) =
      bisect (fun j => sign (-diffA x n j)) (b.left-1) (b.right-1) := by
    apply seek_agree
    intro j hl hr
    rw [(h n j ⟨hn.1,hn.2,by omega,by omega⟩).1]
  constructor
  · simp only [trialWith, he]
    exact congrArg (fun j => (n,j+1)) ht
  · have hu := seek_bounds (fun j => sign (-diffA x n j)) (E (b.right-1-(b.left-1)+1))
      (b.left-1) (b.right-1)
    unfold E at hu
    refine ⟨hn.1,hn.2,?_⟩
    change b.left ≤ bisect (fun j => sign (-diffA x n j)) (b.left-1) (b.right-1)+1 ∧
      bisect (fun j => sign (-diffA x n j)) (b.left-1) (b.right-1)+1 ≤ b.right
    unfold bisect
    omega

end Queries

end OddZeta.Search

#lint+ docBlameThm
