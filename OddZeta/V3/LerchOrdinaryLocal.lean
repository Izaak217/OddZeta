module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchOrdinaryPair
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Removing the local logarithmic rank input on the ordinary table · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open Finset
open scoped Classical


namespace Ordinary

variable {V P I : Type} [AddCommGroup V] [Module ℂ V] {D : Places V P}
    {J : Finset Index} {N k e : ℕ} [NeZero N] {q : Nat.Primes}

/-- On ordinary indices the prime, weight, level and shift label determine the
entire index. The equality is independent of proofs of reducedness. -/
theorem index_ext (i j : Index) (hi : i.f = 1) (hj : j.f = 1)
    (hp : i.prime = j.prime) (hk : i.k = j.k) (hl : i.level = j.level)
    (hh : i.h = j.h) : i = j := by
  have ha : i.a = j.a := by
    apply (Rat.cast_inj (α := ℝ)).mp
    rw [i.shift_eq, j.shift_eq, hh, hl]
  have hn : i.p = j.p := congrArg Subtype.val hp
  clear hp hl hh
  rcases i with ⟨pi, ki, ai, fi, χi, _, _, _, _, _, _⟩
  rcases j with ⟨pj, kj, aj, fj, χj, _, _, _, _, _, _⟩
  change pi = pj at hn
  change ki = kj at hk
  change ai = aj at ha
  change fi = 1 at hi
  change fj = 1 at hj
  subst pj kj aj fi fj
  have hc := Subsingleton.elim χi χj
  subst χj
  rfl

/-- The same frequency displayed using a specified common modulus. -/
theorem frequency_eq (i : Index) (h : i.level = N) :
    i.frequency = ZMod.stdAddChar (2 : ZMod N) ^ i.h := by
  subst N
  rfl

/-- The same ordinary class on a specified circle. -/
theorem circle_eq (v : ℂ → V) (i : Index) (hf : i.f = 1) (hp : i.prime = q)
    (h : i.level = N) : i.baseClass v = circle v q.val N i.h := by
  subst q N
  exact base_circle v i hf

/-- Every ordinary frequency fiber embeds in the explicit pair whose two
archimedean evaluations have opposite signs. -/
theorem fiber (H : Archimedean D) (x : I → Index) (hx : Function.Injective x)
    (hf : ∀ i, (x i).f = 1) (hp : ∀ i, (x i).prime = q) (hk : ∀ i, (x i).k = k)
    (hl : ∀ i, (x i).level = N) (hN : N = 2 * e) (u : I)
    (he : ∀ i, (x i).frequency = (x u).frequency) :
    LinearIndependent ℂ (fun i => (x i).baseClass D.v) := by
  obtain ⟨s, hs, hs', hu⟩ := representative hN (x u).h_pos
    ((x u).h_le.trans_eq (hl u))
  have hh (i) : (x i).h = s ∨ (x i).h = s + e := by
    apply pair_cases hN hs hs' (x i).h_pos ((x i).h_le.trans_eq (hl i))
    rw [hu, ← frequency_eq _ (hl u), ← frequency_eq _ (hl i), he i]
  let f := fun i => if (x i).h = s then (0 : Fin 2) else 1
  have hfi (i) : (x i).h = s + e * (f i).val := by
    unfold f
    split
    · simp [show (x i).h = s by assumption]
    · simpa only [Fin.val_one, Nat.mul_one] using (hh i).resolve_left (by assumption)
  have hinj : Function.Injective f := by
    intro i j hij
    exact hx (index_ext _ _ (hf i) (hf j) ((hp i).trans (hp j).symm)
      ((hk i).trans (hk j).symm) ((hl i).trans (hl j).symm)
      (by rw [hfi i, hfi j, hij]))
  have ht : (fun i => (x i).baseClass D.v) =
      ![circle D.v q.val N s, circle D.v q.val N (s + e)] ∘ f := by
    funext i
    rw [circle_eq D.v (x i) (hf i) (hp i) (hl i), Function.comp_apply]
    have hs₀ := hfi i
    rw [hs₀]
    generalize f i = j
    fin_cases j <;> simp
  rw [ht]
  exact (H.independent q hN s).comp f hinj

/-- The ordinary version of (L) is now a theorem. No primitive-prime estimates
are needed at conductor one. Only the rotation action and norm evaluation remain. -/
theorem Table.local_rank (S : Table J) (H : Archimedean D) (T : Rotation.Action J D) :
    Rotation.Local J D := by
  intro I _ x hx hJ hn k hk q hp e he
  have ht (i) : T.T q ((x i).baseClass D.v) =
      (x i).frequency • (x i).baseClass D.v := by
    rw [T.class_eigen q (x i) (hJ i) (hn i), Rotation.eigen, ite_eq_left (hp i)]
  rw [Fintype.linearIndependent_iff]
  intro c h i
  apply Rotation.coefficient (fun j => (x j).baseClass D.v) (T.T q)
    (fun j => (x j).frequency) ht c (by rw [h, map_zero]) i ((x i).frequency_ne (hn i))
  have hl (j) : (x j).level = (x i).level := by
    change 2 * (x j).period = 2 * (x i).period
    rw [he, he]
  exact fiber H (fun j : {j // (x j).frequency = (x i).frequency} => x j.val)
    (hx.comp Subtype.val_injective) (fun j => (S _ (hJ j.val)).1)
    (fun j => hp j.val) (fun j => hk j.val) (fun j => hl j.val)
    (show (x i).level = 2 * (x i).period by rfl) ⟨i, rfl⟩ (fun j => j.property)

end Ordinary

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
