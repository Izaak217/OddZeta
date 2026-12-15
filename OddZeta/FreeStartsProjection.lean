module

import Batteries.Tactic.Lint
public import OddZeta.FreeStartsSingle
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.FreeStartsProjection · v0.3.1

Coordinate projection of possibly dependent delayed offsets on an ultrafilter.
-/

@[expose] public section

noncomputable section
namespace OddZeta.FreeStarts

open Filter Finset Curve Topology


variable {v : Ultrafilter ℕ} {ι : Type} [Fintype ι]

/-- Extract actual coordinate projections, without imposing any independence
condition on the proposed family of integer rows. Every discarded coordinate
is eventually a fixed rational combination of the retained coordinates. -/
theorem projections (v : Ultrafilter ℕ) (g : ι → ℕ → ℤ) :
    ∃ (κ : Type) (_ : Fintype κ) (b : κ → ι) (c : ι → κ → ℚ),
      Free v (fun n j => (g (b j) n:ℚ)) ∧
      ∀ᶠ n in (v:Filter ℕ), ∀ i, (g i n:ℝ) = ∑ j, (c i j:ℝ) * (g (b j) n:ℝ) := by
  classical
  let f : ι → ℕ → ℝ := fun i n => g i n
  let x : ι → Germ (v:Filter ℕ) ℝ := fun i => (f i : Germ (v:Filter ℕ) ℝ)
  obtain ⟨κ,b,hb,hspan,hind⟩ := exists_linearIndependent' ℚ x
  let : Fintype κ := Fintype.ofInjective b hb
  have hs (i : ι) : ∃ a : κ → ℚ, ∑ j, a j • (x ∘ b) j = x i := by
    apply (Submodule.mem_span_range_iff_exists_fun ℚ).mp
    rw [hspan]
    exact Submodule.subset_span (Set.mem_range_self _)
  choose c hc using hs
  have hcst (a : κ → ℚ) :
      ((fun n => ∑ j, (a j:ℝ) * (g (b j) n:ℝ)) : Germ (v:Filter ℕ) ℝ) =
        ∑ j, a j • (x ∘ b) j := by
    have he : (fun n => ∑ j, (a j:ℝ) * (g (b j) n:ℝ)) =
        ∑ j, a j • f (b j) := by
      funext n
      simp only [Finset.sum_apply, Pi.smul_apply, Rat.smul_def, f]
    rw [he]
    change Germ.coeRingHom (v:Filter ℕ) (∑ j, a j • f (b j)) = _
    rw [map_sum]
    rfl
  refine ⟨κ,inferInstance,b,c,?_,?_⟩
  · apply free_of_relations
    intro a h
    have hzero : ∑ j, a j • (x ∘ b) j = 0 := by
      rw [← hcst]
      apply (Germ.coe_eq (g := fun _ => (0:ℝ))).mpr
      filter_upwards [h] with n he
      simpa only [Rat.cast_intCast] using he
    exact funext (Fintype.linearIndependent_iff.mp hind a hzero)
  · apply eventually_all.mpr
    intro i
    have he := ((hcst (c i)).trans (hc i)).symm
    exact Germ.coe_eq.mp he

/-- Simultaneous offsets represented by an independent subfamily of the
original unit, delay and delay-square coordinates. -/
theorem project_offsets (J : ι → Jet) (e : ι → ℕ → ℕ) (hu : (v:Filter ℕ) ≤ atTop)
    (he : ∀ i, Slow v (fun n => (e i n:ℝ))) :
    ∃ (κ : Type) (_ : Fintype κ) (g : κ → ℕ → ℤ) (B : ι → κ → ℝ),
      Free v (fun n j => (g j n:ℚ)) ∧
      (∀ j, Slow v (fun n => (g j n:ℝ))) ∧ (∀ i j, (B i j:ℂ) ∈ curvePeriodField) ∧
      ∀ᶠ n in (v:Filter ℕ), ∀ i, (J i).offset (e i n) = ∑ j, B i j * (g j n:ℝ) := by
  let a : ι × Fin 3 → ℕ → ℤ := fun t n => (e t.1 n:ℤ)^t.2.val
  obtain ⟨κ,f,b,c,hfree,hc⟩ := projections v a
  let g : κ → ℕ → ℤ := fun j => a (b j)
  let B : ι → κ → ℝ := fun i j => (J i).b 0 * c (i,0) j + (J i).b 1 * c (i,1) j +
    (J i).b 2 * c (i,2) j
  refine ⟨κ,f,g,B,hfree,?_,?_,?_⟩
  · intro j
    simpa only [g,a,Int.cast_pow,Int.cast_natCast] using
      (he (b j).1).pow hu (b j).2.val
  · intro i j
    simp only [B, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ratCast]
    have hm (k : Fin 3) : ((J i).b k:ℂ) * (c (i,k) j:ℂ) ∈ curvePeriodField :=
      curvePeriodField.mul_mem ((J i).hb k) (SubfieldClass.ratCast_mem _ _)
    exact curvePeriodField.add_mem (curvePeriodField.add_mem (hm 0) (hm 1)) (hm 2)
  filter_upwards [hc] with n hn
  intro i
  have h0 : (1:ℝ) = ∑ j, (c (i,0) j:ℝ) * (g j n:ℝ) := by
    simpa [g,a] using hn (i,0)
  have h1 : (e i n:ℝ) = ∑ j, (c (i,1) j:ℝ) * (g j n:ℝ) := by
    simpa [g,a] using hn (i,1)
  have h2 : (e i n:ℝ)^2 = ∑ j, (c (i,2) j:ℝ) * (g j n:ℝ) := by
    simpa [g,a] using hn (i,2)
  simp only [B, add_mul, sum_add_distrib, mul_assoc, ← Finset.mul_sum,
    ← h0, ← h1, ← h2, mul_one, Jet.offset]

end OddZeta.FreeStarts
end

#lint+ docBlameThm
