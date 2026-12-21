module

import Batteries.Tactic.Lint
public import OddZeta.V3.PeriodBox



/-! # Tensoring with the preceding coefficient row · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Period


open Finset
variable {Γ K A B : Type} [Group Γ] [Field K] [Fintype A] [Fintype B]

/-- Values of a row on a subgroup. -/
def Cyclic (L : Subgroup Γ) (u : Γ → A → K) : Prop :=
  Submodule.span K (Set.range fun g : L => u g.val) = ⊤

/-- The change of row under right multiplication is invertible. This
is supplied by the linear representation on the marked columns. -/
def Transport (v : Γ → B → K) : Prop :=
  ∀ g : Γ, ∃ e : (B → K) ≃ₗ[K] (B → K), ∀ h : Γ, v (h * g) = e (v h)

/-- A coefficient row spans on a subgroup and the second row spans on
the part acting trivially on the coefficients. This suffices for the
tensor row to span on the whole subgroup. -/
theorem cyclic_pair {L H : Subgroup Γ} {u : Γ → A → K} {v : Γ → B → K}
    (sub : L ≤ H) (hu : Cyclic H u) (hv : Cyclic L v)
    (fix : ∀ h ∈ L, ∀ g ∈ H, u (h * g) = u g) (tr : Transport v) :
    Cyclic H (fun g (j : A × B) => u g j.1 * v g j.2) := by
  classical
  rw [Cyclic, total_iff]
  intro d hd j
  apply (total_iff _).mp hu (fun a => d (a,j.2)) _ j.1
  intro g
  obtain ⟨e,he⟩ := tr g.val
  have hsp : Submodule.span K (Set.range fun h : L => v (h.val * g.val)) = ⊤ := by
    have hmap : (fun h : L => v (h.val * g.val)) = e.toLinearMap ∘ (fun h : L => v h.val) :=
      funext (fun h => he h.val)
    rw [hmap, Set.range_comp, ← Submodule.map_span]
    unfold Cyclic at hv
    rw [hv, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr e.surjective
  apply (total_iff _).mp hsp (fun b => ∑ a, d (a,b) * u g.val a) _ j.2
  intro h
  have ht : (∑ i : A × B, d i * (u (h.val * g.val) i.1 * v (h.val * g.val) i.2)) = 0 :=
    hd ⟨h.val * g.val, H.mul_mem (sub h.property) g.property⟩
  rw [fix _ h.property _ g.property, Fintype.sum_prod_type, Finset.sum_comm] at ht
  simpa only [Finset.sum_mul, mul_assoc] using ht

end OddZeta.V3.Period

#lint+ docBlameThm
