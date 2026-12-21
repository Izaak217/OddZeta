module

import Batteries.Tactic.Lint
public import OddZeta.V3.WindowEven
public import OddZeta.V3.WindowCollision

/-! # Necessary step conditions for an infinite sequence of fixed quotients · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.EulerWindow

open Polynomial Finset Filter Topology IntermediateField

variable {K ι : Type} [Field K] [Algebra K ℂ]

local notation "φ₀" => algebraMap K ℂ

/-- Even if infinitely many observations are supplied, losing a slot cannot
be offset by a power of pi of degree other than one. -/
theorem small_power {τ : Type} [Fintype τ] {z : τ → ℂ} (hz : AlgebraicIndependent K z)
    [Fintype ι] (u : ι → ℂ) (hc : Fintype.card ι < Fintype.card τ)
    {v : ℕ → ℂ} (hzv : ∀ i, z i ∈ adjoin K (Set.range v))
    (hp : (Real.pi : ℂ) ∈ adjoin K (Set.range v))
    {s : ℕ} (hs : s ≠ 1)
    (hm : ∀ j, v j ∈ adjoin K (insert ((Real.pi : ℂ)^s) (Set.range u))) : False := by
  have he : adjoin K (Set.range v) ≤ adjoin K
      (insert (aeval (Real.pi : ℂ) ((X : K[X])^s)) (Set.range u)) := by
    rw [map_pow, aeval_X]
    exact adjoin_le_iff.mpr (Set.range_subset_iff.mpr hm)
  have hT : (Set.range u).encard < ENat.card τ := by
    rw [← Set.image_univ]
    exact lt_of_le_of_lt (Set.encard_image_le _ _) (by simpa using hc)
  exact hs (by simpa using WindowField.last_slot hz hT (he hp) fun i => he (hzv i))

/-- Special case without a power channel. -/
theorem small_field {τ : Type} [Fintype τ] {z : τ → ℂ} (hz : AlgebraicIndependent K z)
    [Fintype ι] (u : ι → ℂ) (hc : Fintype.card ι < Fintype.card τ)
    {v : ℕ → ℂ} (hzv : ∀ i, z i ∈ adjoin K (Set.range v))
    (hm : ∀ j, v j ∈ adjoin K (Set.range u)) : False := by
  have he : adjoin K (Set.range v) ≤ adjoin K (Set.range u) :=
    adjoin_le_iff.mpr (Set.range_subset_iff.mpr hm)
  exact Nat.not_le.mpr hc (WindowField.count hz u fun i => he (hzv i))

/-- The rational prefix and all channels are retained in the observation. -/
def InfiniteSamples (s : ℕ) (S : Finset ι) (r d : ι → ℕ) (x : ι → K) (A B : K[X])
    (b h : ℕ) (v : ℕ → ℂ) : Prop :=
  ∀ j, Tendsto (fun M => (samplePolynomial
    (circle ℂ s * grid S r d (φ₀ ∘ x)) (A.map φ₀) (B.map φ₀) s M).coeff
    (b + j * h)) atTop (𝓝 (v j))

variable [CharZero K] {S : Finset ι} {r d : ι → ℕ} {x : ι → K} {s b h : ℕ}

/-- Recovery on an arbitrary progression requires both circular and interior separation.
There is no hypothesis on the size, sign or coprimality of either multiplier. -/
theorem necessary_step {τ : Type} [Fintype τ]
    (hr : ∀ i ∈ S, 0 < r i) (hx : ∀ i ∈ S, x i ≠ 0) (hsep : Separated S r x 1)
    (hd : ∀ i ∈ S, d i ≤ s) (hpos : ∀ i ∈ S, 0 < d i)
    (hdisk : ∀ i ∈ S, ‖φ₀ (x i)‖ < 1) (hs : 1 < s)
    {A B : K[X]} {v : ℕ → ℂ} (hv : InfiniteSamples s S r d x A B b h v)
    {z : τ → ℂ} (hz : AlgebraicIndependent K z) (hc : Fintype.card τ = Width s S r d)
    (hzv : ∀ i, z i ∈ adjoin K (Set.range v))
    (hp : (Real.pi : ℂ) ∈ adjoin K (Set.range v)) :
    Odd h ∧ ∀ i ∈ S, h.Coprime (r i) := by
  obtain ⟨U,T,he⟩ := split_multiplier hdisk s r d B
  let k := fun j : ℕ => b + j*h
  let c := φ₀ ∘ x
  let a := gridLimit S r d c s
  choose L R hL hR ht using fun j => prefix_measure hr hx hsep hd hdisk hs he A (k j)
  let y := fun j => pair (L j) (circleLimit s)
  let w := fun j => pair (R j) a
  have hmem (E : IntermediateField K ℂ) (hh : riemannZeta s ∈ E)
      (hy : ∀ j, y j ∈ E) (hw : ∀ j, w j ∈ E) (j : ℕ) : v j ∈ E := by
    rw [tendsto_nhds_unique (hv j) (ht j)]
    exact add_mem (E.algebraMap_mem _) (add_mem (mul_mem (E.algebraMap_mem _) hh)
      (add_mem (hy j) (hw j)))
  have ho : Odd h := by
    by_contra heven
    rw [Nat.not_odd_iff_even] at heven
    let zero : Fin s := ⟨0,by omega⟩
    let u : Fin (s-1) ⊕ Unit ⊕ Interior S r d → ℂ :=
      Sum.elim (fun i => y i.val) (Sum.elim (fun _ => extra s zero) a)
    let E := adjoin K (insert ((Real.pi : ℂ)^s) (Set.range u))
    have hmemu (i) : u i ∈ E := subset_adjoin K _ (Set.mem_insert_of_mem _ (Set.mem_range_self i))
    have h0 : ∀ t, circleLimit s (t,zero) ∈ E :=
      slot_in E zero (hmemu (.inr (.inl ()))) (by
        change (Real.pi : ℂ) ^ (s-0) ∈ E
        rw [Nat.sub_zero]
        exact subset_adjoin K _ (Set.mem_insert _ _))
    refine small_power hz u ?_ hzv hp (s:=s) (by omega) ?_
    · simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_unit,interior_card,hc,Width]
      omega
    · apply hmem E (harmonic_in E hs h0)
      · apply even_in E (by omega : 0 < s) h0 (U:=U) (b:=b) heven
        · intro j
          change Tendsto (fun M => residual (circle ℂ s)
            (U.map φ₀ * input ℂ s M) (k j)) atTop (𝓝 (y j))
          simp_rw [hL j]
          exact pair_limit _ (circleVector_tendsto s)
        · exact fun j hj => hmemu (.inl ⟨j,hj⟩)
      · exact fun j => pair_in E (R j) (v:=a) fun i => hmemu (.inr (.inr i))
  refine ⟨ho, ?_⟩
  intro i hi
  by_contra hbad
  have hlt := order_loss hr hpos hi hbad
  let n := ∑ i ∈ S, lengths r h i * d i
  let u : Unit ⊕ Fin s ⊕ Fin n → ℂ :=
    Sum.elim (fun _ => (Real.pi : ℂ)) (Sum.elim (extra s) (fun j => w j.val))
  let E := adjoin K (Set.range u)
  have hmemu (j) : u j ∈ E := subset_adjoin K _ (Set.mem_range_self j)
  have hslot (j : Fin s) := slot_in E j (hmemu (.inr (.inl j))) (pow_mem (show (Real.pi : ℂ) ∈ E from hmemu (.inl ())) _)
  refine small_field hz u ?_ hzv ?_
  · simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_unit,hc,Width,n]
    omega
  · apply hmem E (harmonic_in E hs (hslot _))
    · exact fun j => pair_in E (L j) (v:=circleLimit s) fun i => hslot i.2 i.1
    · apply compressed_mem E hr hx (d:=d) (s:=s) (T:=T) (b:=b) (by omega) ho.pos
      · intro j
        change Tendsto (fun M => residual (grid S r d c)
          (T.map φ₀ * input ℂ s M) (k j)) atTop (𝓝 (w j))
        have ee : (fun M => residual (grid S r d c) (T.map φ₀ * input ℂ s M) (k j)) =
            (fun M => pair (R j) (gridVector S r d c (input ℂ s M))) := funext fun M => hR j _
        rw [ee]
        exact pair_limit _ (gridVector_tendsto (c:=c) hd hdisk r)
      · exact fun j hj => hmemu (.inr (.inr ⟨j,hj⟩))

end OddZeta.V3.Quotient.EulerWindow

#lint+ docBlameThm
