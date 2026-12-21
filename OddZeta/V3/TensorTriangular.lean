module

import Batteries.Tactic.Lint
public import OddZeta.V3.TensorNilpotent



/-! # One-column increments and simultaneous variation of a triangular array · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.TensorRow


open Polynomial

variable {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  {S : Set (Module.Dual K V)} {M : Module.End K V} {d : ℕ}

private theorem ode (P Q : K[X]) (hd : derivative P = derivative Q)
    (hs : P.eval 0 = Q.eval 0) : P = Q := by
  have he : derivative (P - Q) = 0 := by rw [map_sub, hd, sub_self]
  apply sub_eq_zero.mp
  rw [eq_C_of_derivative_eq_zero he, coeff_zero_eq_eval_zero, eval_sub, hs, sub_self, map_zero]

/-- A killed column stays fixed at every time, even for long operators. -/
theorem fixed_orbitPoly (h : M ^ (d+1) = 0) (f : Module.Dual K V) {v : V} (hv : M v = 0) :
    orbitPoly M f d v = C (f v) := by
  apply ode
  · rw [orbitPoly_deriv h, hv, derivative_C]; simp [orbitPoly]
  · rw [orbitPoly_zero, eval_C]

/-- At the current weight only the linear increment is visible. -/
theorem step_read (h : M ^ (d+1) = 0) (f : Module.Dual K V) {v : V}
    (hv : M (M v) = 0) (t : K) :
    orbitRow M f d t v = f v + t * f (M v) := by
  have hs : orbitPoly M f d v = C (f v) + X * C (f (M v)) := by
    apply ode
    · rw [orbitPoly_deriv h, fixed_orbitPoly h f hv]; simp [derivative_mul]
    · rw [orbitPoly_zero]; simp
  change (orbitPoly M f d v).eval t = _
  rw [hs, Polynomial.eval_add, eval_C, eval_mul, eval_X, eval_C]

/-- Evaluation of all invariant coefficients. -/
theorem fixed_read (h : M ^ (d+1) = 0) (f : Module.Dual K V) {v : V}
    (hv : M v = 0) (t : K) :
    orbitRow M f d t v = f v := by
  change (orbitPoly M f d v).eval t = _
  rw [fixed_orbitPoly h f hv, eval_C]

/-- An ordered family of stable raising operators. The diagonal image of
each target is a fixed column, with no requirement on later entries. -/
structure Steps (S : Set (Module.Dual K V)) {n : ℕ} (z : Fin n → V) where
  /-- The infinitesimal changes. -/
  jump : Fin n → Module.End K V
  /-- Each one preserves the relations of the arithmetic orbit. -/
  mem : ∀ i, jump i ∈ stable S
  /-- A finite nilpotence bound for each jump. -/
  nil : ∀ i, ∃ d : ℕ, jump i ^ (d+1) = 0
  /-- Earlier columns are unchanged. -/
  lower : ∀ i j, j < i → jump i (z j) = 0
  /-- The new diagonal reading is fixed by every jump. -/
  diag : ∀ i j, jump i (jump j (z j)) = 0

/-- Joint prescription of all designated readings, with no change on any
column killed by the jumps. -/
theorem Steps.prescribe {n : ℕ} {z : Fin n → V} (A : Steps S z)
    {f : Module.Dual K V} (hf : f ∈ envelope S)
    (hne : ∀ i, f (A.jump i (z i)) ≠ 0) (b : Fin n → K) :
    ∃ g ∈ envelope S, (∀ i, g (z i) = b i) ∧
      ∀ v, (∀ i, A.jump i v = 0) → g v = f v := by
  have h (m : ℕ) (hm : m ≤ n) :
      ∃ g ∈ envelope S, (∀ i : Fin n, i.val < m → g (z i) = b i) ∧
        ∀ v, (∀ i, A.jump i v = 0) → g v = f v := by
    induction m with
    | zero => exact ⟨f, hf, fun i hi => (Nat.not_lt_zero _ hi).elim, fun _ _ => rfl⟩
    | succ m ih =>
      obtain ⟨g, hg, hb, ho⟩ := ih (Nat.le_of_succ_le hm)
      let i : Fin n := ⟨m,hm⟩
      obtain ⟨d, hd⟩ := A.nil i
      let t := (b i - g (z i)) / f (A.jump i (z i))
      refine ⟨_, move_nilpotent (A.mem i) hd hg t, ?_, ?_⟩
      · intro j hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj|hj
        · exact (fixed_read hd g (A.lower i j hj) t).trans (hb j hj)
        · have hij : j = i := Fin.ext hj
          subst j
          rw [step_read hd g (A.diag i i), ho _ (fun j => A.diag j i)]
          dsimp only [t]
          rw [div_mul_cancel₀ _ (hne i), add_sub_cancel]
      · exact fun v hv => (fixed_read hd g (hv i) t).trans (ho v hv)
  obtain ⟨g, hg, hc, ho⟩ := h n le_rfl
  exact ⟨g, hg, fun i => hc i i.isLt, ho⟩

end OddZeta.V3.TensorRow

#lint+ docBlameThm
