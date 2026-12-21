module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaJacobiSplit



/-! # One split Frobenius controls all finite extensions · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GammaToric

open GammaWeight
open scoped Classical

variable {N p m : ℕ} [NeZero N] [Fact p.Prime] {A : Type} [CommGroup A]
  {Γ K I B : Type} [Group Γ] [Field K]
  {d : I → Num N → ℤ} {M : ℤ}
  {χ : I × (ZMod N)ˣ → Γ → K} {diag : B → Γ → K}

namespace Split

/-- Only the values at one prime are supplied. The use of an
arbitrary finite-index subgroup is derived, not an arithmetic input. -/
structure Witness (P : Split A N p m) (d : I → Num N → ℤ) (M : ℤ)
    (χ : I × (ZMod N)ˣ → Γ → K) (diag : B → Γ → K) where
  /-- Embedding of the spectrum. -/
  ι : A →* K
  /-- Distinct values stay distinct. -/
  inj : Function.Injective ι
  /-- Geometric Frobenius. -/
  g : Γ
  /-- Tate exponents of the old row. -/
  weight : B → ℤ
  /-- Jacobi formula at the chosen element, with the old Tate twist. -/
  frob : ∀ x b, χ x g * diag b g =
    ι (P.value (fun j => M + d x.1 j) x.2 (weight b))
  /-- The eigenvalues respect multiplication. -/
  mult : ∀ x b g h, χ x (g*h) * diag b (g*h) =
    (χ x g * diag b g) * (χ x h * diag b h)

variable {P : Split A N p m}

/-- The projected eigenvalue formula persists on all positive powers. -/
theorem Witness.powers (W : Witness P d M χ diag) (x : I × (ZMod N)ˣ)
    (b : B) {n : ℕ} (hn : 0 < n) :
    χ x (W.g^n) * diag b (W.g^n) =
      W.ι (P.value (fun j => M + d x.1 j) x.2 (W.weight b) ^ n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · subst n
      simpa using W.frob x b
    rw [pow_succ,pow_succ,W.mult,ih (by omega),W.frob,map_mul]

/-- A single algebraic Frobenius formula produces all the
open-subgroup profiles required by the cyclicity test. -/
def Witness.profile (W : Witness P d M χ diag) (H : Subgroup Γ)
    (h : H.index ≠ 0) : Profile H d M χ diag := by
  let n := Classical.choose (H.exists_pow_mem_of_index_ne_zero h W.g)
  have hn := Classical.choose_spec (H.exists_pow_mem_of_index_ne_zero h W.g)
  change 0 < n ∧ _ ∧ W.g ^ n ∈ H at hn
  refine ⟨W.g ^ n, hn.2.2, n, by exact_mod_cast hn.1.ne',
    fun v => Function.extend W.ι (fun a => (P.ord v a).toAdd) 0,
    W.weight, ?_⟩
  intro x b v
  rw [W.powers x b hn.1,W.inj.extend_apply]
  exact P.value_order _ _ _ _ _

end Split

end OddZeta.V3.GammaToric

#lint+ docBlameThm
