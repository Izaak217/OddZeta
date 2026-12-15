module

import Batteries.Tactic.Lint
public import OddZeta.PhaseBisectExpand
public import OddZeta.PhaseCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseBisectFour · v0.3.1

A uniform power-window exclusion controls the size of the expanded search output.
-/

@[expose] public section

section
namespace OddZeta.Search.Phase.Bisect

open Finset

open Filter

namespace Signal

variable {f : Signal} {X n : ℕ} {m r : ℤ}

/-- In a positive dyadic window every candidate has distance strictly below one half. -/
theorem passes_half (hn : 2 ≤ n) (h : f.passes n m) : |f.value n-m| < 1/2 := by
  by_contra! h'
  have hp : (2:ℚ)^7 ≤ (n:ℚ)^7 :=
    pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hn) 7
  have hs : (1/2:ℚ)^2 ≤ (f.value n-m)^2 := by
    rw [← sq_abs (f.value n-m)]
    exact pow_le_pow_left₀ (by norm_num) h' _
  have := (mul_le_mul hp hs (by norm_num) (by positivity)).trans h
  norm_num at this

/-- Thus the integer is determined by the order, including threshold equality. -/
theorem passes_unique (hn : 2 ≤ n) (hm : f.passes n m) (hr : f.passes n r) : m = r := by
  obtain ⟨hm₁,hm₂⟩ := abs_lt.mp (passes_half hn hm)
  obtain ⟨hr₁,hr₂⟩ := abs_lt.mp (passes_half hn hr)
  have h₁ : m < r+1 := by exact_mod_cast (show (m:ℚ) < r+1 by linarith)
  have h₂ : r < m+1 := by exact_mod_cast (show (r:ℚ) < m+1 by linarith)
  omega

/-- In the expanded output the orders alone never repeat. -/
theorem orders_nodup (f : Signal) (hx : 0 < X) :
    ((f.enumerate X).map Prod.fst).Nodup := by
  refine List.Nodup.map_on ?_ (f.enumerate_nodup hx)
  rintro ⟨n,m⟩ hm ⟨r,k⟩ hk he
  change n = r at he
  subst r
  have ha := (f.enumerate_spec hx n m).mp hm
  have hb := (f.enumerate_spec hx n k).mp hk
  exact Prod.ext rfl (passes_unique (by omega) ha.2.2 hb.2.2)

/-- The local no-five theorem bounds the number of decoded pairs, not only
the number of distinct orders in a set. -/
theorem enumerate_four (f : Signal) (hx : 0 < X)
    (h : ∀ g : Fin 5 → ℕ, (∀ i, X < g i ∧ g i ≤ 2*X ∧ ∃ m, f.passes (g i) m) →
      ¬ Function.Injective g) : (f.enumerate X).length ≤ 4 := by
  let L := (f.enumerate X).map Prod.fst
  have hd : L.Nodup := f.orders_nodup hx
  by_contra! ht
  have hl : 5 ≤ L.length := by simp only [L,List.length_map];omega
  let g := fun i : Fin 5 => L.get (Fin.castLE hl i)
  have hh (i : Fin 5) : X < g i ∧ g i ≤ 2*X ∧ ∃ m, f.passes (g i) m := by
    have hi : g i ∈ L := L.get_mem _
    obtain ⟨⟨n,m⟩,hm,he⟩ := List.mem_map.mp hi
    rw [← he]
    obtain ⟨h₁,h₂,h₃⟩ := (f.enumerate_spec hx n m).mp hm
    exact ⟨h₁,h₂,m,h₃⟩
  refine h g hh ?_
  intro i j he
  have hi : Fin.castLE hl i = Fin.castLE hl j := hd.get_inj_iff.mp he
  exact Fin.ext (congrArg (fun k : Fin L.length => k.val) hi)

/-- Power-window exclusion, in the exact form used by the logarithmic counting
lemma, gives a uniform four-pair bound for every subordinate dyadic search. -/
theorem eventual_four {P : ℕ → ℕ → Prop}
    (h : ∃ M : ℕ, 0 < M ∧ ∀ᶠ Z : ℝ in atTop, ∀ e : ℕ, ∀ g : Fin 5 → ℕ,
      (∀ i, Z^M ≤ (g i:ℝ) ∧ (g i:ℝ) ≤ Z^(M+1) ∧ P (g i) e) → ¬ Function.Injective g) :
    ∀ᶠ X : ℕ in atTop, ∀ (e : ℕ) (f : Signal),
      (∀ n m, X < n → n ≤ 2*X → f.passes n m → P n e) → (f.enumerate X).length ≤ 4 := by
  obtain ⟨M,hM,hs⟩ := h
  obtain ⟨T,hT⟩ := eventually_atTop.mp hs
  let L := max T 2
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop ⌈L^(M+1)⌉₊] with X hx hx' e f hf
  have hy : L^(M+1) ≤ ((2*X:ℕ):ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
  obtain ⟨Z,hz,he,_,_⟩ := PowerWindows.choose_root hM (le_max_right _ _ : 2 ≤ L) hy
  have hz₂ := (le_max_right T 2).trans hz
  have hlow : Z^M ≤ (X:ℝ) := by
    rw [pow_succ'] at he
    push_cast at he
    nlinarith only [he,mul_le_mul_of_nonneg_right hz₂ (pow_nonneg (by linarith : 0 ≤ Z) M)]
  apply f.enumerate_four hx
  intro g hg
  refine hT Z ((le_max_left _ _).trans hz) e g ?_
  intro i
  obtain ⟨hl,hr,m,hm⟩ := hg i
  exact ⟨hlow.trans (Nat.cast_le.mpr hl.le),(Nat.cast_le.mpr hr).trans_eq he,hf _ _ hl hr hm⟩

end Signal

end OddZeta.Search.Phase.Bisect
end

#lint+ docBlameThm
