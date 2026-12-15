module

import Batteries.Tactic.Lint
public import OddZeta.GraphSieveGeometry
public import OddZeta.WitnessCount
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.GraphSieveResidue · v0.3.1

At two scales the supported congruence theorem supplies a protected
affine seed and every homogeneous parity class. The volume calculation
is uniform in all the prescribed prime powers.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Finset


open Asym Curve Witness Filter
open scoped Topology

variable {ι : Type} [Fintype ι] {S T : Finset Nat.Primes}
    {α β : ι → ℝ} {m D : ℕ} {P : ι → ℕ} {κ : ℝ}

/-- The expected count in a uniformly contracted window. -/
theorem contracted_volume [Nonempty ι] {X H : ℝ} (hx : 0 < X) (hh : 0 < H)
    (hm : 0 < m) (hD : sPart S D = D) (hP : ∀ i, sPart S (P i) = P i) (κ : ℝ) :
    X/H / ↑(D*m) * (∏ i, 2*(width (Fintype.card ι) (localMass D P) X κ / (8*H)) /
      ↑(P i*m)) = X^κ / (4^Fintype.card ι * ((m:ℝ)*H)^Fintype.card (Option ι)) := by
  have hp : 0 < ∏ i, (P i:ℝ) :=
    prod_pos fun i _ => Nat.cast_pos.mpr (hP i ▸ sPart_pos S _)
  have hd : 0 < (D:ℝ) := Nat.cast_pos.mpr (hD ▸ sPart_pos S _)
  unfold width localMass
  simp only [Nat.cast_mul,prod_div_distrib,prod_const,prod_mul_distrib,
    card_univ,one_div,Fintype.card_option,mul_pow,div_pow]
  rw [Real.rpow_inv_natCast_pow (by positivity) Fintype.card_ne_zero]
  rw [pow_succ,pow_succ]
  field_simp
  rw [← mul_pow]
  norm_num


/-- For every residue vector, the contracted window contains a hit.
The scale and the common modulus multiplier may be chosen before the
local powers. A single lower bound for X works for all such powers. -/
theorem contracted_hits [Nonempty ι]
    (hu : ResidueDiscrepancy T (fun n i => α i*n + β i))
    (hκ : 0 < κ) (hm : 0 < m) {H : ℝ → ℝ}
    (hlim : Tendsto (fun X => X / H X) atTop atTop) {A : ℝ}
    (hs : ∀ᶠ X : ℝ in atTop, 1 ≤ H X ∧ (H X)^Fintype.card (Option ι) ≤ A * X^(κ/4))
    (S : Finset Nat.Primes) :
    ∀ᶠ X : ℝ in atTop, ∀ D : ℕ, sPart S D = D →
      sPart T (D*m) = D*m → ∀ P : ι → ℕ, (∀ i, sPart S (P i) = P i) →
      (∀ i, sPart T (P i*m) = P i*m) → ∀ w : ℝ, 0 < w → w ≤ 1 →
      w = width (Fintype.card ι) (localMass D P) X κ →
      ∀ c : Option ι → ℤ, ∃ z : Option ι → ℤ,
        X / H X ≤ z none ∧ (z none:ℝ) < 2*(X / H X) ∧
        Near α β (w/(8*H X)) z ∧
        ∀ l : Option ι, z l ≡ c l [ZMOD ↑(l.elim D P * m)] := by
  classical
  obtain ⟨C,hC,hE⟩ := hu (κ/4) (by positivity)
  let B := 4^Fintype.card ι * (m:ℝ)^Fintype.card (Option ι)
  have hb : 0 < B := by unfold B; positivity
  filter_upwards [eventually_gt_atTop (0:ℝ), hs, hlim.eventually hE,
    (tendsto_rpow_atTop (by positivity : 0 < κ/2)).eventually
      (eventually_gt_atTop (C*B*A))] with X hx hs' hE' hb'
  intro D hD hD' P hP hP' w hw hw' hw'' c
  have hH := zero_lt_one.trans_le hs'.1
  have hy : X / H X ≤ X := div_le_self hx.le hs'.1
  have hω : 0 < w/(8*H X) ∧ w/(8*H X) ≤ 1/2 :=
    ⟨by positivity, (div_le_iff₀ (by positivity : 0 < 8*H X)).mpr (by linarith [hs'.1])⟩
  have h := hE' _ hD' _ hP' (c none) (fun i => c (some i)) (fun _ => w/(8*H X)) (fun _ => hω)
  have hv : C*(X/H X)^(κ/4) <
      X/H X / ↑(D*m) * (∏ i, 2*(w/(8*H X)) / ↑(P i*m)) := by
    rw [hw'',contracted_volume hx hH hm hD hP,mul_pow,← mul_assoc (4^Fintype.card ι)]
    apply (lt_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ C*X^(κ/4) * (B * (A * X^(κ/4))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hy
          (by positivity)) hC.le) (mul_le_mul_of_nonneg_left hs'.2 hb.le)
          (by positivity) (by positivity)
      _ = C*B*A * X^(κ/2) := by
        rw [show κ/2 = κ/4 + κ/4 by ring, Real.rpow_add hx]
        ring
      _ < X^(κ/2) * X^(κ/2) := mul_lt_mul_of_pos_right hb' (by positivity)
      _ = X^κ := by rw [← Real.rpow_add hx,add_halves]
  have hr : 0 < residueCount (block (X/H X) (D*m) (c none))
      (fun n i => α i*n + β i) (fun i => P i*m) (fun i => c (some i))
      (fun _ => w/(8*H X)) := by
    apply Nat.cast_pos (α := ℝ) |>.mp
    linarith only [hv,(abs_le.mp h).1]
  unfold residueCount at hr
  obtain ⟨n,hn⟩ := card_pos.mp hr
  rw [mem_filter,mem_block] at hn
  refine ⟨fun l => l.elim (n:ℤ) (fun i => round (α i*n + β i)),by simpa using hn.1.1,
    by simpa using hn.1.2.1,fun i => ?_,?_⟩
  · simpa [distZ] using (hn.2 i).1.le
  · rintro (_|i)
    · exact hn.1.2.2
    · exact (hn.2 i).2

end OddZeta.GraphSieve
end

#lint+ docBlameThm
