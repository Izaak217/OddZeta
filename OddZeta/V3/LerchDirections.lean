module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPhaseRows
public import OddZeta.V3.LerchMarked

/-! # Actual alternating rows with the additional marked direction · v3.0.0

A marked increment may move other observations in its grade. The ordinary rows force
their coefficients to vanish first, so no assumption on those additional entries is needed.
-/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open scoped Classical
open Symbols

/-- At most one exceptional half-argument tower enters a given weight. -/
theorem Index.special_unique {i j : Index} (hi : i.Special) (hj : j.Special) (h : i.k = j.k) :
    i = j := by
  rcases i with ⟨p, k, a, f, χ, hp, hk, ha, ha1, hf, hχ⟩
  rcases j with ⟨q, l, b, g, ψ, hq, hl, hb, hb1, hg, hψ⟩
  simp only [Index.Special] at hi hj
  change k = l at h
  obtain ⟨rfl, _, rfl, rfl⟩ := hi
  obtain ⟨rfl, _, rfl, rfl⟩ := hj
  subst l
  have he := Subsingleton.elim χ ψ
  subst ψ
  rfl

variable {I O V : Type} [Fintype I] [Fintype O] [AddCommGroup V] [Module ℂ V]

/-- The ordinary symbol of the observed analytic row before any supplementary direction. -/
def regularSymbol (v : ℂ → V) (i : Index) {r : ℕ} (t : Test V ℂ r) : ℂ :=
  i.sample (fun x => symbol (-v (1 - x)) (v x) t)

/-- The unmarked observations of a fixed weight. -/
abbrev Unmarked (x : I → Index) (r : ℕ) :=
  {j : Grade (fun i => (x i).k) r // ¬(x j.val).Special}

/-- Rows to which the ordinary rank calculation applies. -/
def regularRows (v : ℂ → V) (x : I → Index) (r : ℕ) (j : Unmarked x r)
    (t : Test V ℂ (r - 2)) : ℂ := regularSymbol v (x j.val.val) t

/-- Add one potential marked direction in each grade. Its required coefficient at
the exceptional index is fixed and the other coefficients may be arbitrary. -/
def observedRows (v : ℂ → V) (x : I → Index) (other : I → ℂ) :
    Observed (fun i => (x i).k) where
  T r := Test V ℂ (r - 2) ⊕ Unit
  X r j := Sum.elim (regularSymbol v (x j.val))
    (fun _ => if (x j.val).Special then Half.increment ℂ r else other j.val)

/-- All unmarked coefficients vanish by the ordinary rank assumption. The remaining
one is detected by the nonzero raised cubic entry. -/
theorem observed_free (v : ℂ → V) (x : I → Index) (hx : Function.Injective x)
    (other : I → ℂ) (r : ℕ) (old : O → Test V ℂ (r - 2) ⊕ Unit → ℂ)
    (base : ∀ o, old o (.inr ()) = 0)
    (rank : FreeMod (regularRows v x r) (fun o t => old o (.inl t))) :
    FreeMod ((observedRows v x other).X r) old := by
  intro c d h
  let P := fun j : Grade (fun i => (x i).k) r => ¬(x j.val).Special
  have hc : ∀ j : Unmarked x r, c j.val = 0 := by
    apply rank (fun j => c j.val) d
    intro t
    have ht := h (.inl t)
    rw [← Fintype.sum_subtype_add_sum_subtype P] at ht
    have hz : (∑ j : {j // ¬P j}, c j.val *
        (observedRows v x other).X r j.val (.inl t)) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have hj : (x j.val.val).Special := not_not.mp j.property
      change c j.val * regularSymbol v _ t = 0
      rw [regularSymbol, Index.special_symbol _ _ hj, mul_zero]
    rw [hz, add_zero] at ht
    exact ht
  intro j
  by_cases hj : (x j.val).Special
  · have ht := h (.inr ())
    have ho : (∑ o, d o * old o (.inr ())) = 0 := by simp only [base, mul_zero, Finset.sum_const_zero]
    rw [ho, add_zero, Finset.sum_eq_single j] at ht
    · change c j * (if (x j.val).Special then Half.increment ℂ r else other j.val) = 0 at ht
      rw [ite_eq_left hj] at ht
      exact (mul_eq_zero.mp ht).resolve_right (Half.increment_ne_zero r)
    · intro k _ hk
      have hne : ¬(x k.val).Special := fun hs =>
        hk (Subtype.ext (hx (Index.special_unique hs hj (k.property.trans j.property.symm))))
      rw [hc ⟨k, hne⟩, zero_mul]
    · simp
  · exact hc ⟨j, hj⟩

/-- The selected entries are distinct before any numerical independence is used. -/
theorem selected_injective {J : Finset Index} {U W : Type}
    [AddCommGroup U] [Module AlgNumbers U] [AddCommGroup W] [Module AlgNumbers W]
    {M₁ : lowPart J 1 → U} {M₂ : lowPart J 2 → W}
    (A : Selection M₁) (B : Selection M₂) : Function.Injective (selected A B) := by
  have join {S T : Type} {f : S → J} {g : T → J}
      (hf : Function.Injective f) (hg : Function.Injective g) (hne : ∀ s t, f s ≠ g t) :
      Function.Injective (Sum.elim f g) := by
    rintro (s | t) (s' | t') h
    · exact congrArg Sum.inl (hf h)
    · exact (hne s t' h).elim
    · exact (hne s' t h.symm).elim
    · exact congrArg Sum.inr (hg h)
  have h1 (s : lowPart J 1) : s.val.Low 1 := (Finset.mem_filter.mp s.property).2
  have h2 (s : lowPart J 2) : s.val.Low 2 := (Finset.mem_filter.mp s.property).2
  have hr (s : regularPart J) : s.val.Regular := (Finset.mem_filter.mp s.property).2
  unfold selected
  refine join (fun _ _ h => Subtype.ext (congrArg (fun i : J => i.val) h)) ?_ ?_
  · apply join
    · intro s t he
      apply A.independent.injective
      exact congrArg M₁ (Subtype.ext (congrArg (fun i : J => i.val) he))
    · intro s t he
      apply B.independent.injective
      exact congrArg M₂ (Subtype.ext (congrArg (fun i : J => i.val) he))
    · intro s t he
      have hk : (A.pick s).val.k = (B.pick t).val.k :=
        congrArg (fun i : J => i.val.k) he
      have ha := (h1 (A.pick s)).2
      have hb := (h2 (B.pick t)).2
      omega
  · rintro s (t | t) he
    · have h : s.val = (A.pick t).val := congrArg (fun i : J => i.val) he
      exact (hr s).1 (h.symm ▸ h1 (A.pick t))
    · have h : s.val = (B.pick t).val := congrArg (fun i : J => i.val) he
      exact (hr s).2.1 (h.symm ▸ h2 (B.pick t))

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
