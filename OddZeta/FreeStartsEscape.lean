module

import Batteries.Tactic.Lint
public import OddZeta.FreeStartsForms
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.FreeStartsEscape · v0.3.1

Escape of the weighted rational coordinates from recurring rational relations.
-/

@[expose] public section

noncomputable section
namespace OddZeta.FreeStarts

open Filter Finset Curve Topology


variable {u : Filter ℕ} {f g s : ℕ → ℝ} {P Q : Prop}

/-- Every convergent function is subpolynomial on unbounded rows. -/
theorem slow_of_limit (hu : u ≤ atTop) {a : ℝ} (hf : Tendsto f u (𝓝 a)) :
    Slow u f := by
  apply (Slow.const hu (|a| + 1)).mono
  filter_upwards [hf.abs.eventually (gt_mem_nhds (lt_add_one |a|))] with n hn
  exact hn.le.trans (le_abs_self _)

/-- If a function tends to zero, the named coefficients vanish and so
does the function itself on the selected rows. -/
def Detect (u : Filter ℕ) (f : ℕ → ℝ) (P : Prop) : Prop :=
  Tendsto f u (𝓝 0) → P ∧ ∀ᶠ n in u, f n = 0

/-- Peel one leading scale. This applies both to the row index and to
the delay within a coefficient polynomial. -/
theorem Detect.step (hf : Detect u f P) (hg : Detect u g Q)
    (hs : Tendsto s u atTop) (hl : Tendsto (fun n => f n / s n) u (𝓝 0)) :
    Detect u (fun n => f n + s n * g n) (P ∧ Q) := by
  intro ht
  have hdiv : Tendsto g u (𝓝 0) := by
    have h0 := (ht.div_atTop hs).sub hl
    rw [sub_zero] at h0
    refine h0.congr' ?_
    filter_upwards [hs.eventually (eventually_gt_atTop 0)] with n hn
    field_simp
    ring
  obtain ⟨hq,hgz⟩ := hg hdiv
  have hf0 : Tendsto f u (𝓝 0) := by
    refine ht.congr' ?_
    filter_upwards [hgz] with n hn
    simp [hn]
  obtain ⟨hp,hfz⟩ := hf hf0
  refine ⟨⟨hp,hq⟩,?_⟩
  filter_upwards [hfz,hgz] with n h1 h2
  simp [h1,h2]

/-- Horner expansion in the delay when the current coefficient converges. -/
theorem Detect.delay (hf : Detect u f P) (hg : Detect u g Q)
    (hs : Tendsto s u atTop) {a : ℝ} (hl : Tendsto f u (𝓝 a)) :
    Detect u (fun n => f n + s n * g n) (P ∧ Q) :=
  hf.step hg hs (hl.div_atTop hs)

/-- Horner expansion in the index when the lower block is subpolynomial. -/
theorem Detect.row (hf : Detect u f P) (hg : Detect u g Q)
    (hu : u ≤ atTop) (hl : Slow u f) :
    Detect u (fun n => f n + n * g n) (P ∧ Q) :=
  hf.step hg (tendsto_natCast_atTop_atTop.mono_left hu) ((hl.over_index hu).limit hu)

/-- A recurring zero identity forces all detected coefficients to vanish. -/
theorem Detect.vanish (hf : Detect u f P) (h : ∀ᶠ n in u, f n = 0) : P :=
  (hf (tendsto_const_nhds.congr' (h.mono fun _ he => he.symm))).1

/-- Convert a rigidity theorem for an ultrafilter into the separation
condition needed by the coordinate subspace theorem. -/
theorem free_of_relations {ι : Type} [Fintype ι] {v : Ultrafilter ℕ}
    {q : ℕ → ι → ℚ} (h : ∀ a : ι → ℚ,
      (∀ᶠ n in (v:Filter ℕ), (∑ i, (a i:ℝ) * (q n i:ℝ)) = 0) → a = 0) :
    Free v q := by
  intro a ha
  exact Ultrafilter.eventually_not.mpr (fun he => ha (h a he))

variable [u.NeBot]

/-- A rational constant detects its own coefficient. -/
theorem detect_const (a : ℚ) : Detect u (fun _ => (a:ℝ)) (a = 0) := by
  intro h
  have he : (a:ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h
  exact ⟨by exact_mod_cast he,.of_forall fun _ => he⟩

/-- A convergent direction with transcendental limit detects both linear coefficients. -/
theorem detect_linear {α : ℝ} (ht : Transcendental ℚ α) (hf : Tendsto f u (𝓝 α))
    (a b : ℚ) : Detect u (fun n => (a:ℝ) + b * f n) (a = 0 ∧ b = 0) := by
  intro h
  have he : (a:ℝ) + b*α = 0 := tendsto_nhds_unique ((hf.const_mul (b:ℝ)).const_add _) h
  obtain ⟨ha,hb,_⟩ := Approx.quad_coeffs ht (a := a) (b := b) (c := 0) (by simpa using he)
  exact ⟨⟨ha,hb⟩,.of_forall fun _ => by simp [ha,hb]⟩

/-- The top homogeneous form has no nonzero rational coefficients. -/
theorem detect_quadratic {α : ℝ} (ht : Transcendental ℚ α) (hf : Tendsto f u (𝓝 α))
    (a b c : ℚ) : Detect u (fun n => (a:ℝ) + b * f n + c * f n ^ 2)
      (a = 0 ∧ b = 0 ∧ c = 0) := by
  intro h
  have he : (a:ℝ) + b*α + c*α^2 = 0 :=
    tendsto_nhds_unique (((hf.const_mul (b:ℝ)).const_add _).add ((hf.pow 2).const_mul _)) h
  obtain ⟨ha,hb,hc⟩ := Approx.quad_coeffs ht he
  exact ⟨⟨ha,hb,hc⟩,.of_forall fun _ => by simp [ha,hb,hc]⟩

namespace Jet

variable {v : Ultrafilter ℕ} {m : ℕ → ℚ} {α : ℝ}

/-- Rational corrections on any filtered sequence have the same six-coordinate
escape argument as the integral, unfiltered quadratic approximation lemma. -/
theorem fixed_free (hu : (v:Filter ℕ) ≤ atTop) (ht : Transcendental ℚ α)
    (hm : Tendsto (fun n : ℕ => (m n:ℝ) / n) (v:Filter ℕ) (𝓝 α)) :
    Free v (fun n => fixed n (m n)) := by
  apply free_of_relations
  intro a h
  have t := detect_const (u := (v:Filter ℕ)) (a 0)
  have l := detect_linear ht hm (a 1) (a 2)
  have q := detect_quadratic ht hm (a 3) (a 4) (a 5)
  have hslow := slow_of_limit hu ((hm.const_mul (a 2:ℝ)).const_add (a 1:ℝ))
  have d := t.row (l.row q hu hslow) hu (Slow.const hu _)
  have hv := d.vanish (by
    filter_upwards [h,index_ge hu] with n he hn
    simp [fixed, Fin.sum_univ_succ] at he
    have hpos : (n:ℝ) ≠ 0 := by linarith
    refine Eq.trans ?_ he
    field_simp
    ring)
  obtain ⟨h0,⟨h1,h2⟩,h3,h4,h5⟩ := hv
  funext i
  fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5

set_option maxHeartbeats 1200000 in
/-- The full weighted vector avoids recurring rational hyperplanes for
subpolynomial delays tending to infinity. This detects all fourteen
coefficients, even when the delay varies arbitrarily between rows. -/
theorem weighted_free (hu : (v:Filter ℕ) ≤ atTop) (ht : Transcendental ℚ α)
    (hm : Tendsto (fun n : ℕ => (m n:ℝ) / n) (v:Filter ℕ) (𝓝 α))
    {e : ℕ → ℕ} (he : Slow v (fun n => (e n:ℝ)))
    (htop : Tendsto (fun n => (e n:ℝ)) (v:Filter ℕ) atTop) :
    Free v (fun n => weighted n (e n) (m n)) := by
  apply free_of_relations
  intro a h
  let b : Fin 9 → ℚ := fun i => a (.inl i)
  let c : Fin 5 → ℚ := fun i => a (.inr i)
  have t (i : Fin 9) := detect_const (u := (v:Filter ℕ)) (b i)
  have l (i : Fin 9) (j : Fin 5) := detect_linear ht hm (b i) (c j)
  have q := detect_quadratic ht hm (b 8) (c 3) (c 4)
  have ll (i : Fin 9) (j : Fin 5) := (hm.const_mul (c j:ℝ)).const_add (b i:ℝ)
  have lt (i : Fin 9) : Tendsto (fun _ : ℕ => (b i:ℝ)) (v:Filter ℕ) (𝓝 (b i:ℝ)) :=
    tendsto_const_nhds
  have t3 := (t 3).delay (t 4) htop (lt 3)
  have t2 := (t 2).delay t3 htop (lt 2)
  have t1 := (t 1).delay t2 htop (lt 1)
  have t0 := (t 0).delay t1 htop (lt 0)
  have l1 := (l 6 1).delay (l 7 2) htop (ll 6 1)
  have l0 := (l 5 0).delay l1 htop (ll 5 0)
  have st (i : Fin 9) := Slow.const hu (b i:ℝ)
  have sl (i : Fin 9) (j : Fin 5) := slow_of_limit hu (ll i j)
  have st3 := (st 3).add (he.mul (st 4) hu) hu
  have st2 := (st 2).add (he.mul st3 hu) hu
  have st1 := (st 1).add (he.mul st2 hu) hu
  have st0 := (st 0).add (he.mul st1 hu) hu
  have sl1 := (sl 6 1).add (he.mul (sl 7 2) hu) hu
  have sl0 := (sl 5 0).add (he.mul sl1 hu) hu
  have d := t0.row (l0.row q hu sl0) hu st0
  have hv := d.vanish (by
    filter_upwards [h,index_ge hu] with n hzero hn
    simp [weighted, Fintype.sum_sum_type, Fin.sum_univ_succ] at hzero
    have hpos : (n:ℝ) ≠ 0 := by linarith
    refine Eq.trans ?_ hzero
    dsimp [b,c]
    field_simp
    ring)
  obtain ⟨⟨b0,b1,b2,b3,b4⟩,⟨⟨b5,c0⟩,⟨b6,c1⟩,b7,c2⟩,b8,c3,c4⟩ := hv
  funext i
  rcases i with i | i
  · fin_cases i <;> first | exact b0 | exact b1 | exact b2 | exact b3 | exact b4 | exact b5 | exact b6 | exact b7 | exact b8
  · fin_cases i <;> first | exact c0 | exact c1 | exact c2 | exact c3 | exact c4

/-- Every integral delay is constant or divergent on an ultrafilter.
No monotonicity of the choices of delays is needed. -/
theorem delay_dichotomy (v : Ultrafilter ℕ) (e : ℕ → ℕ) :
    (∃ k, ∀ᶠ n in (v:Filter ℕ), e n = k) ∨
      Tendsto (fun n => (e n:ℝ)) (v:Filter ℕ) atTop := by
  refine or_iff_not_imp_left.mpr fun h => ?_
  apply tendsto_natCast_atTop_atTop.comp (f := e)
  rw [tendsto_atTop]
  intro k
  have ha : ∀ᶠ n in (v:Filter ℕ), ∀ i ∈ range k, e n ≠ i :=
    (eventually_all_finset _).mpr fun i _ => Ultrafilter.eventually_not.mpr fun he => h ⟨i,he⟩
  filter_upwards [ha] with n hn
  exact le_of_not_gt fun hl => hn (e n) (mem_range.mpr hl) rfl

end Jet

end OddZeta.FreeStarts
end

#lint+ docBlameThm

