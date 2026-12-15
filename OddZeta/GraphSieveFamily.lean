module

import Batteries.Tactic.Lint
public import OddZeta.GraphSieveScale
public import OddZeta.GraphSieveResidue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.GraphSieveFamily · v0.3.1

An affine seed and one homogeneous vector in each indicated parity
class suffice to realize every coprimality on one translated row,
outside the given exceptional set.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Finset


open Asym Curve Witness Filter

variable {ι : Type} [Fintype ι]

/-- Fixed factor in the contraction of each homogeneous window. -/
def factor (ι : Type) [Fintype ι] : ℝ :=
  8 * (Fintype.card (Option ι):ℝ) * Fintype.card (Directions ι)

/-- There is always at least the common index among the coordinates. -/
theorem factor_ge_one (ι : Type) [Fintype ι] : 1 ≤ factor ι := by
  unfold factor
  refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (by norm_num) ?_) ?_
  · exact_mod_cast Fintype.card_pos (α := Option ι)
  · exact_mod_cast Fintype.card_pos (α := Directions ι)

variable {L : ℕ} {X w : ℝ}

/-- Both a single generator and the whole shift obey the indicated
bounds. This includes the supplementary generators. -/
theorem contraction (ι : Type) [Fintype ι] (hL : 0 < L) (hx : 0 < X) (hw : 0 < w) :
    let H := factor ι * L
    let R := Fintype.card (Option ι) * (1:ℝ) * (2*(X/H))
    let E := Fintype.card (Option ι) * (1:ℝ) * (w/(8*H))
    R ≤ 2*X ∧ E ≤ w ∧
    Fintype.card (Directions ι) * (L:ℝ) * R ≤ X/4 ∧
    Fintype.card (Directions ι) * (L:ℝ) * E ≤ w/8 := by
  let r := (Fintype.card (Option ι):ℝ)
  let s := (Fintype.card (Directions ι):ℝ)
  have hr : 0 < r := by unfold r; positivity
  have hs : 0 < s := by unfold s; positivity
  have h : 1 ≤ s*L := one_le_mul_of_one_le_of_one_le
    (by unfold s; exact_mod_cast Fintype.card_pos (α := Directions ι)) (by exact_mod_cast hL)
  let H := 8*r*s*L
  let R := r*1*(2*(X/H))
  let E := r*1*(w/(8*H))
  have hR : s*L*R ≤ X/4 := by unfold R H; field_simp; linarith
  have hE : s*L*E ≤ w/8 := by unfold E H; field_simp; linarith
  have hr' : R ≤ s*L*R := le_mul_of_one_le_left (by unfold R H; positivity) h
  have he' : E ≤ s*L*E := le_mul_of_one_le_left (by unfold E H; positivity) h
  exact ⟨(hr'.trans hR).trans (by linarith), (he'.trans hE).trans (by linarith),hR,hE⟩

variable {α β : ι → ℝ} {b : Option ι → ℤ} {x : Option ι → Option ι → ℤ}
    {T S U : Finset Nat.Primes} {d : Option ι → ℕ} {G : Finset (Option ι × Option ι)}
    {η : ℝ} {Z : Finset ℤ}

/-- An integral row in the required block, avoiding the exceptional
indices, with every edge coprime and all local parts exact. -/
theorem family [DecidableEq ι] {X : ℕ} (hx : 2 ≤ (X:ℝ))
    (hα : ∀ i, 2*|α i| + |β i| + 1 ≤ X)
    (hw : 0 < w) (hw' : w ≤ 1) (hL : 0 < L)
    (hST : S ⊆ T) (hT : (⟨2,by decide⟩ : Nat.Primes) ∈ T) (hUT : U ⊆ T)
    (hU : ∀ P : Finset Nat.Primes, Disjoint P U → (∑ p ∈ P, 1/(p.val:ℝ)^2) ≤ η)
    (hη : (G.card:ℝ)*η*3^Fintype.card (Directions ι) ≤ 1/4)
    (hsize : 4*(G.card*(Fintype.card (Directions ι))^2*(budget X + 1) + Z.card) *
      2^Fintype.card (Directions ι) ≤ L)
    (hd : ∀ l, sPart S (d l) = d l)
    (hG : ∀ e ∈ G, e.1 ≠ e.2) (hc : ∀ e ∈ G, Nat.Coprime (d e.1) (d e.2))
    (hl : (X:ℝ) ≤ b none) (hr : (b none:ℝ) < 2*X) (hn : Near α β (w/8) b)
    (hb : ∀ i, b i ≡ (d i:ℤ) [ZMOD ↑(d i * primeBase T)])
    (hp : ∀ j i, x j i ≡ (↑(d i * primeBase T):ℤ) * (if i = j then 1 else 0)
      [ZMOD (↑(d i * primeBase T):ℤ)*2])
    (hs : ∀ j, Short α (2*((X:ℝ)/(factor ι*L))) (w/(8*(factor ι*L))) (x j)) :
    ∃ z : Option ι → ℤ, (X:ℝ) ≤ z none ∧ (z none:ℝ) < 2*X ∧ z none ∉ Z ∧
      Near α β (w/4) z ∧ (∀ i, sPart S (z i).natAbs = d i) ∧
      ∀ e ∈ G, Nat.Coprime (z e.1).natAbs (z e.2).natAbs := by
  let m := fun i => d i * primeBase T
  obtain ⟨A,hA,hD,ha⟩ := scaled_saturation m hp
  obtain ⟨B,hB,hb',hp',hn'⟩ := orient A m none ((b none:ℝ) < 3*X/2) hA
  have hbD (j i) : (m i:ℤ) ∣ B j i := by
    rcases hb' j with hj | hj
    · rw [hj]
      exact hD j i
    · rw [hj,Pi.neg_apply,dvd_neg]
      exact hD j i
  let H := factor ι * L
  let R := Fintype.card (Option ι) * (1:ℝ) * (2*(X/H))
  let E := Fintype.card (Option ι) * (1:ℝ) * (w/(8*H))
  have hB' (j) : Short α R E (B j) := by
    obtain ⟨c,hc',hc''⟩ := ha j
    have he := Short.combo hs hc' hc''
    rcases hb' j with hj | hj
    · rw [hj]; exact he
    · rw [hj]; exact he.neg
  have hx' : (0:ℝ) < X := by linarith
  obtain ⟨hR,hE,hRs,hEs⟩ := contraction ι hL hx' hw
  have hbsize (j l) : (B j l).natAbs ≤ X^2 := by
    have he := (hB' j).mono hR (hE.trans hw')
    refine coordinate_size (β := fun _ => 0) (α := α) hx (fun i => ?_) he.1 ?_ l
    · simp only [abs_zero,add_zero]
      linarith [hα i,abs_nonneg (β i)]
    · intro i
      simpa using he.2 i
  have hrow (t : Directions ι → ℕ) (ht : t ∈ box (Directions ι) L) :
      (X:ℝ) ≤ row b B t none ∧ (row b B t none:ℝ) < 2*X ∧ Near α β (w/4) (row b B t) := by
    have h := (Short.shift hB' ht b).mono hRs hEs
    have he := inside hl hr hp' hn' h
    exact ⟨he.1,he.2,fun i => ((hn.add h) i).trans (by linarith)⟩
  have hzsize t (ht : t ∈ box (Directions ι) L) l : (row b B t l).natAbs ≤ X^2 := by
    obtain ⟨h₁,h₂,h₃⟩ := hrow t ht
    exact coordinate_size hx hα
      (by rw [abs_of_pos (hx'.trans_le h₁)]; exact h₂.le)
      (fun i => (h₃ i).trans (by linarith)) l
  have hm : 0 < m none := Nat.mul_pos ((supported_iff S _).mp (hd none)).1 (primeBase_pos T)
  obtain ⟨j,hj⟩ := axis_nonzero hB hm
  obtain ⟨t,ht,hz,hcop⟩ := avoid (b := b) (G := G) (Z := Z) hL hj hU hη hsize
    (fun t ht e _ j => determinant_budget (hbsize j) (hzsize t ht)
      (budget_bound (Nat.cast_pos.mp hx')) e)
    (fun t _ e he => row_rank hST hUT hd hb hbD hB t (hG e he) (hc e he))
  obtain ⟨h₁,h₂,h₃⟩ := hrow t ht
  exact ⟨row b B t,h₁,h₂,hz,h₃,fun i =>
    (protected_part hST hT (hd i) (row_residue hb hbD t i)).2,hcop⟩

end OddZeta.GraphSieve
end

#lint+ docBlameThm
