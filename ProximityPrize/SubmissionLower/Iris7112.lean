import ProximityPrize.SubmissionLower.LegacyPart175
import ProximityPrize.SubmissionLower.CropLocal
import ProximityPrize.SubmissionLower.SkyMass
import ProximityPrize.SubmissionLower.LegacyPart165
import ProximityPrize.SubmissionLower.PluckerCentered
import ProximityPrize.SubmissionLower.LegacyPart174
import ProximityPrize.SubmissionLower.Sky103
import ProximityPrize.SubmissionLower.JetVolume7111
import ProximityPrize.SubmissionLower.LiftOrder

set_option linter.all false
set_option Elab.async false

-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.


set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
namespace Koala7000.Plucker
noncomputable section
open Polynomial MvPolynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt otherBlock seedInField)
open K1_14_1_7 (Parameter GenericField Seed SeedFrac Exponent specialPoint genericPoint liftAt residue)
open K1_14_1_7_3 (BlockLift blockLift movingBlock movingBlock_spec movingBlock_degree generic_injective constGeneric genericBlock deriv_eval_ne_zero constant_eval_ne_zero generic_den generic_centre other_invol sum_other specialSeed seedEmbed seedEmbed_ne_zero)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2 physical2 evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2 seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open scoped Polynomial BigOperators

def thinBlockPoleSpace {h : ℕ} {D : PoleData h} (Crt : CRTLift D)
    (i : Fin 2) (Lpole g : ℕ) : Submodule L Source2 where
  carrier := {P | ∀ r ≤ g,
    (MvPolynomial.C (((D.block i).map (algebraMap L SeedField)) ^ (Lpole - 2*r)) : RawSource2) ∣
      forward2Gen (D.block i) (singleLift i Crt) (sourceHasse2 i r P)}
  zero_mem' := fun r _ => by simp
  add_mem' := fun {P Q} hP hQ r hr => by
    rw [map_add, map_add]; exact dvd_add (hP r hr) (hQ r hr)
  smul_mem' := fun c {P} hP r hr => by
    rw [map_smul, map_smul, Algebra.smul_def]; exact dvd_mul_of_dvd_right (hP r hr) _
def thinBlockPoleSliceSpace {h : ℕ} {D : PoleData h} (Crt : CRTLift D)
    (i : Fin 2) (Lpole g : ℕ) : Submodule L Source2 where
  carrier := {P | ∀ m : ℕ, otherSlice i m P ∈ thinBlockPoleSpace Crt i Lpole g}
  zero_mem' := fun m => by rw [map_zero]; exact Submodule.zero_mem _
  add_mem' := fun {P Q} hP hQ m => by rw [map_add]; exact Submodule.add_mem _ (hP m) (hQ m)
  smul_mem' := fun c {P} hP m => by rw [map_smul]; exact Submodule.smul_mem _ c (hP m)
lemma sourceHasse2_other_mem_thinBlockPoleSliceSpace {h : ℕ} {D : PoleData h} (Crt : CRTLift D)
    (i : Fin 2) (Lpole g r : ℕ) {P : Source2}
    (hP : P ∈ thinBlockPoleSliceSpace Crt i Lpole g) :
    sourceHasse2 (otherBlock i) r P ∈ thinBlockPoleSliceSpace Crt i Lpole g := by
  intro m
  rw [otherSlice_sourceHasse2_other]
  exact Submodule.smul_mem _ _ (hP (m + r))
lemma mem_thinBlockPoleSpace_of_sliceSpace {h : ℕ} {D : PoleData h} (Crt : CRTLift D)
    (i : Fin 2) (Lpole g : ℕ) {P : Source2}
    (hP : P ∈ thinBlockPoleSliceSpace Crt i Lpole g) :
    P ∈ thinBlockPoleSpace Crt i Lpole g := by
  classical

  let N : ℕ := P.support.sup fun e => (P.coeff e).support.sup fun a =>
    ((P.coeff e).coeff a).support.sup fun s => s (otherBlock i)
  have hN : ∀ e a s, coeffAt2 P e a s ≠ 0 → s (otherBlock i) ≤ N := by
    intro e a s hnz
    have hs : s ∈ ((P.coeff e).coeff a).support := MvPolynomial.mem_support_iff.mpr hnz
    have ha : a ∈ (P.coeff e).support :=
      Polynomial.mem_support_iff.mpr (fun h => hnz (by simp [coeffAt2, h]))
    have he : e ∈ P.support :=
      MvPolynomial.mem_support_iff.mpr (fun h => hnz (by simp [coeffAt2, h]))
    exact (Finset.le_sup (f := fun s : Exponent => s (otherBlock i)) hs).trans
      ((Finset.le_sup (f := fun a => ((P.coeff e).coeff a).support.sup fun s => s (otherBlock i)) ha).trans
        (Finset.le_sup (f := fun e => (P.coeff e).support.sup fun a =>
          ((P.coeff e).coeff a).support.sup fun s => s (otherBlock i)) he))
  have hsum := source_eq_sum_otherSlice i N P hN
  intro r hr
  rw [hsum, map_sum, map_sum]
  refine Finset.dvd_sum fun m _ => ?_
  have hcomm : sourceHasse2 i r
      (otherSlice i m P * MvPolynomial.C (Polynomial.C (MvPolynomial.X (otherBlock i) ^ m))) =
      sourceHasse2 i r (otherSlice i m P) *
        MvPolynomial.C (Polynomial.C (MvPolynomial.X (otherBlock i) ^ m)) := by
    have hoth_ne : otherBlock i ≠ i := by fin_cases i <;> decide
    apply MvPolynomial.ext; intro e
    apply Polynomial.ext; intro a
    apply MvPolynomial.ext; intro s
    change coeffAt2 (sourceHasse2 i r _) e a s =
      (((sourceHasse2 i r (otherSlice i m P) *
        MvPolynomial.C (Polynomial.C (MvPolynomial.X (otherBlock i) ^ m))).coeff e).coeff a).coeff s
    rw [coeffAt2_sourceHasse2, seedCoeff_coeff_eq, mul_comm (otherSlice i m P),
      MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.coeff_monomial_mul', mul_comm (sourceHasse2 i r (otherSlice i m P)),
      MvPolynomial.coeff_C_mul, Polynomial.coeff_C_mul, MvPolynomial.coeff_monomial_mul']
    have hiff : Finsupp.single (otherBlock i) m ≤ s + Finsupp.single i r ↔
        Finsupp.single (otherBlock i) m ≤ s := by
      constructor <;> intro h j
      · have hj := h j
        by_cases hji : j = otherBlock i
        · subst hji; simpa [Finsupp.single_eq_of_ne hoth_ne] using hj
        · simp [Finsupp.single_eq_of_ne hji]
      · exact (h j).trans (by simp)
    by_cases hle : Finsupp.single (otherBlock i) m ≤ s
    · rw [if_pos (hiff.mpr hle), if_pos hle, one_mul, one_mul]
      change ((s i + r).choose r : L) * _ = coeffAt2 (sourceHasse2 i r (otherSlice i m P)) e a
        (s - Finsupp.single (otherBlock i) m)
      rw [coeffAt2_sourceHasse2, seedCoeff_coeff_eq]
      have hsi : (s - Finsupp.single (otherBlock i) m) i = s i := by
        simp [Finsupp.single_eq_of_ne hoth_ne.symm]
      have hsub : s + Finsupp.single i r - Finsupp.single (otherBlock i) m =
          s - Finsupp.single (otherBlock i) m + Finsupp.single i r := by
        ext j
        have hjm := hle j
        simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply] at hjm ⊢
        split_ifs <;> omega
      rw [hsi, hsub]
    · rw [if_neg (fun h => hle (hiff.mp h)), if_neg hle, mul_zero]
  rw [hcomm, map_mul]
  exact dvd_mul_of_dvd_left (hP m r hr) _
end
end Koala7000.Plucker
end


set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 510000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Koala7054.Contact
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2 physical2 evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2 seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable {R : Type} [CommRing R] {ι : Type}
variable {h g n : ℕ} {D : PoleData h} {Crt : CRTLift D} {i : Fin 2} {P : Source2}
lemma thin_keep (hv : P ∈ thinBlockPoleSliceSpace Crt i n g) (a : ℕ) :
    (src (otherBlock i))^[a] P ∈ thinBlockPoleSliceSpace Crt i n g := by
  induction a with
  | zero => exact hv
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← hasse_seed]
    exact sourceHasse2_other_mem_thinBlockPoleSliceSpace Crt i n g 1 ih
lemma validAt.of_thin (hv : P ∈ thinBlockPoleSliceSpace Crt i n g)
    {a : ℕ} (ha : a ≤ g) :
    validAt (D.block i) (singleLift i Crt) (n-2*a) ((src i)^[a] P) := by
  have hq := mem_thinBlockPoleSpace_of_sliceSpace Crt i n g hv
  have h0 : MvPolynomial.C ((block (D.block i))^(n-2*a)) ∣ shift (D.block i)
      (singleLift i Crt) (sourceHasse2 i a P) := hq a ha
  rw [map_pow] at h0
  rw [validAt,iter_seed,map_nsmul,nsmul_eq_mul]
  exact dvd_mul_of_dvd_right h0 _
end
end Koala7054.Contact
end

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 620000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false

namespace Atlas71.Lift
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open K1 (I K p)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift nodeL seedPair MarkResidues residueAt)
open Koala6971.Order2 (Source2 RawSource2 hasse2 hasse2_add hasse2_mul hasse2_C hasse2_map evalSeedAt)
open Koala7000.Plucker Koala7054.Contact
open scoped Classical

open Koala6971.Order2 (physical2)
open K1 (node)
open K1_13 (OrderAt)
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines)
open FrobeniusLocator (locator locator_natDegree locator_monic locator_eval_zero)
variable {D w t u A₀ A₁ k W m τ C q : ℕ} {P : Source2}
variable {word : I → L} {S T : ℕ} {z : K} {f : Polynomial K}
variable {h a b n v j : ℕ} {Dpole : PoleData h} {Crt : CRTLift Dpole}
variable {U : Polynomial L}

lemma lower_mixed {r l : ℕ} (hsplit : 2*h ≤ C) (hc : C ≤ τ) (he : r+l ≤ j)
    (hcost : τ*j+2*h*a+C*b ≤ v) :
    τ*r+2*h*(l+a)+C*b ≤ v ∧ τ*r+2*h*a+C*(l+b) ≤ v := by
  have hu := Nat.mul_le_mul_left τ he
  have ht := Nat.mul_le_mul_right l hc
  have ht' := Nat.mul_le_mul_right l (show 2*h ≤ τ by omega)
  simp only [Nat.mul_add] at *
  omega

lemma mixed_pole_order {g : ℕ} (m₀ : Motion (Dpole.block 0) (C) q) (m₁ : Motion (Dpole.block 1) (C) q)
    (hres : MarkResidues Dpole z f)
    (h0 : P ∈ thinBlockPoleSliceSpace Crt 0 n g)
    (h1 : P ∈ singleBlockPoleSliceSpace Crt 1 n 0)
    (hu : m₀.M*m₁.M ∣ U) (hg : v ≤ g) (hl : 7 ≤ 2*h) (hsplit : 2*h ≤ C) (hc : C ≤ τ) (hcost : τ*j+2*h*a+C*b ≤ v)
    (ih : ∀ r < j, ∀ l d, τ*r+2*h*l+C*d ≤ v →
      atL ((tangent U)^[r] (mixed l d P)) z (liftPoly f) = 0) :
    ((Dpole.block 0)^(n-2*a) * (Dpole.block 1)^n) ∣
      m₁.weight b*atL ((tangent U)^[j] (mixed a b P)) z (liftPoly f) := by
  apply Dpole.coprime.pow.mul_dvd
  · have hkeep := thin_keep h0 b
    rw [show K1_14_1.otherBlock 0 = 1 by decide] at hkeep
    have ha : a ≤ g := by
      have he := Nat.mul_le_mul_right a (show 1 ≤ 2*h by omega)
      rw [one_mul] at he
      omega
    have he := validAt.of_thin hkeep ha
    rw [mixed,(seed_comm 1 0).iterate_iterate b a]
    apply dvd_mul_of_dvd_right _ _
    have hlower : Lower z (liftPoly f) U 0 j ((src 0)^[a] ((src 1)^[b] P)) := by
      intro r l hr hl'
      rw [← Function.iterate_add_apply,(seed_comm 0 1).iterate_iterate (l+a) b]
      exact ih r hr (l+a) b (lower_mixed hsplit hc hl' hcost).1
    have hh := (protectedAt.start he).atMoving hres hlower m₀.split m₀.regular ((dvd_mul_right _ _).trans hu)
    rw [one_mul] at hh
    exact hh
  · have hkeep := keep_slice h1 a
    rw [show K1_14_1.otherBlock 1 = 0 by decide] at hkeep
    have he := validAt.of_high hkeep (a:=0) le_rfl
    rw [Function.iterate_zero_apply] at he
    apply m₁.controls he b hres ((dvd_mul_left _ _).trans hu)
    intro r l hr hl'
    rw [← Function.iterate_add_apply]
    exact ih r hr a (l+b) (lower_mixed hsplit hc hl' hcost).2

theorem order_mixed_motion {g : ℕ} (m₀ : Motion (Dpole.block 0) (C) q) (m₁ : Motion (Dpole.block 1) (C) q)
    (hP : P ∈ TriWeightedAmbient D w t u A₀ A₁ k W) (hk : 2 ≤ k)
    (hW : 0 < W) (hp : P ∈ physical2 word S) (hdeg : (liftPoly f).natDegree ≤ k)
    (hits : Finset I) (hcard : T ≤ hits.card)
    (hhits : ∀ j ∈ hits, (liftPoly f).eval (nodeL j) = word j)
    (hres : MarkResidues Dpole z f) (hnode : ∀ i j, (Dpole.block i).eval (nodeL j) ≠ 0)
    (h0 : P ∈ thinBlockPoleSliceSpace Crt 0 n g)
    (h1 : P ∈ singleBlockPoleSliceSpace Crt 1 n 0)
    (hsize : T+2*q+2 ≤ k+τ) (hg : v ≤ g) (hl : 7 ≤ 2*h) (hsplit : 2*h ≤ C) (hc : C ≤ τ) (hv : v < 7*p)
    (hbase : W+v ≤ S*T + 2*h*n)
    (hcost : τ*m+2*h*a+C*b ≤ v) :
    OrderAt (specialize (mixed a b P) z) (liftPoly f) (m+1) := by
  let H := m₀.M*m₁.M
  have hn₀ := (Dpole.monic 0).ne_zero
  have hn₁ := (Dpole.monic 1).ne_zero
  have hH : H ≠ 0 := mul_ne_zero m₀.ne m₁.ne
  obtain ⟨A,hsub,hcardA⟩ := Finset.exists_subset_card_eq hcard
  let R := locator nodeL A
  have hR : R ≠ 0 := (locator_monic nodeL A).ne_zero
  apply order_of_locator_lines _ _ (R*H) (mul_ne_zero hR hH)
  intro V hV j hj
  let U := R * H * V
  have hU : U.natDegree ≤ k+τ := by
    have hlen : R.natDegree = T := (locator_natDegree _ _).trans hcardA
    have hlen' : H.natDegree ≤ 2*q :=
      Polynomial.natDegree_mul_le.trans (by have := m₀.size; have := m₁.size;omega)
    exact Polynomial.natDegree_mul_le.trans (by
      rw [Polynomial.natDegree_mul hR hH,hlen]
      omega)
  have hr : R ∣ U := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hh : H ∣ U := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hz (s : ℕ) : ∀ l d, τ*s+2*h*l+C*d ≤ v →
      atL ((tangent U)^[s] (mixed l d P)) z (liftPoly f) = 0 := by
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro l d hs
      let B := Dpole.block 0^(n-2*l)*Dpole.block 1^n
      have hB : B ≠ 0 := mul_ne_zero (pow_ne_zero _ hn₀) (pow_ne_zero _ hn₁)
      have hd : 2*h*n ≤ B.natDegree+2*h*l := by
        rw [show B = _ from rfl,Polynomial.natDegree_mul (pow_ne_zero _ hn₀) (pow_ne_zero _ hn₁),
          Polynomial.natDegree_pow,Polynomial.natDegree_pow,Dpole.degree,Dpole.degree]
        have hh' := Nat.mul_le_mul_right h (show n ≤ n-2*l+2*l by omega)
        linarith only [hh']
      have hn (i : I) : B.eval (nodeL i) ≠ 0 := by
        rw [show B = _ from rfl,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_pow]
        exact mul_ne_zero (pow_ne_zero _ (hnode 0 i)) (pow_ne_zero _ (hnode 1 i))
      apply zero_order (mixed_amb hP l d) hk hW (mixed_phys hp l d) hdeg A hcardA
        (fun i hi => hhits i (hsub hi)) hB (m₁.weight_ne d)
        hn hr hU (mixed_pole_order m₀ m₁ hres h0 h1 hh hg hl hsplit hc hs ih)
      have := m₁.weight_cost d
      omega
  have hjm : j ≤ m := Nat.le_of_lt_succ hj
  have hjt := Nat.mul_le_mul_left τ hjm
  have hjp : j < p := by
    have := Nat.mul_le_mul_right j (hl.trans (hsplit.trans hc))
    omega
  have he := hz j a b (by omega)
  rw [tangent_value] at he
  exact (mul_eq_zero.mp he).resolve_left (factorial_regular hjp).ne_zero

end
end Atlas71.Lift

set_option autoImplicit false
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {α σ : Type} [Finite σ]
local notation "A" => MvPolynomial σ Ω
variable {x : α → σ → Ω} {P J : Ideal (MvPolynomial σ Ω)}
variable {t n d : ℕ} {g : MvPolynomial σ Ω} {b : ℚ} {u : Finset α}
variable {D : Submodule Ω (MvPolynomial σ Ω)}
variable {l : List (Submodule Ω (MvPolynomial σ Ω))}
def volumeMass (x : α → σ → Ω) (u : Finset α) (n : ℕ) (P : Ideal A) : ℚ :=
  ∑ z ∈ u, (probe (x z)).mass n P
theorem volumeMass_zero (hp : P.IsPrime) (hd : dim P = 0) (hi : Set.InjOn x ↑u) :
    volumeMass x u 0 P ≤ mixed P [] := by
  have hn : 1 ≤ mixed P [] := by
    have hh := affineDegree_pos hp.ne_top
    rw [←ordinary_deg,deg,hd,List.replicate_zero,mixed] at hh
    unfold mixed
    exact_mod_cast Int.add_one_le_iff.mpr (show (0:ℤ) < _ by exact_mod_cast hh)
  apply le_trans _ hn
  by_cases he : ∃ z ∈ u, x z ∈ zeroLocus Ω P
  · obtain ⟨z,hz,h⟩ := he
    rw [volumeMass,Finset.sum_eq_single_of_mem z hz]
    · exact probe_upper hp hd
    intro y hy hyz
    apply probe_away
    intro h'
    have hl : P ≤ thick (x z) 1 := fun f hf => thick_one.mpr (h f hf)
    have ha : P = thick (x z) 1 := hl.eq_or_lt.resolve_right fun he =>
      (show ¬ dim (thick (x z) 1) < dim P by omega)
        (dim_strict hp he (center_prime _).ne_top)
    apply hyz
    apply hi hy hz
    ext i
    have hu : MvPolynomial.X i - C (x z i) ∈ P := by
      rw [ha,thick_one,map_sub,aeval_X,aeval_C];exact sub_self _
    have hm := h' _ hu
    rw [map_sub,aeval_X,aeval_C] at hm
    exact sub_eq_zero.mp hm
  · push Not at he
    unfold volumeMass
    rw [Finset.sum_eq_zero (fun z hz => probe_away (he z hz))]
    exact zero_le_one
end Iris71.Geo.Ruling
end
end

section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Koala73.Geometry Finset Module
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (aeval pderiv degreeOf eval)
local notation "W₂" => MvPolynomial (Fin 2) Ω
local notation "S₂" => Submodule Ω W₂
variable {f q : MvPolynomial (Fin 2) Ω}
namespace Third
variable {a b r v μ : ℚ} {Δ : Finset K} {X₀ : K → Fin 2 → Ω} {k : ℕ}

private theorem price_poly (hl : 1/3*b < a) (hk : a ≤ b) :
    (89/15*a - 7/3*(b-a))*(a-17/250*b)^2 -
      (4*a^2+4001/1000*a*(a-17/250*b))*(a-1/3*b) ≥ 0 := by
  rcases le_total a (9/10*b) with h|h
  · let L := (9/10*b-a)*(30/17)
    let R := (a-1/3*b)*(30/17)
    have : 0 ≤ L := mul_nonneg (sub_nonneg.mpr h) (by norm_num)
    have : 0 ≤ R := mul_nonneg (sub_nonneg.mpr hl.le) (by norm_num)
    refine le_trans (b := 752419/25312500*L^3 + 10525463/112500000*L^2*R +
      150713/9000000*L*R^2 + 5873/4687500*R^3) (by positivity) ?_
    exact le_of_eq (by unfold L R; ring)
  · let L := (b-a)*10
    let R := (a-9/10*b)*10
    have : 0 ≤ L := mul_nonneg (sub_nonneg.mpr hk) (by norm_num)
    have : 0 ≤ R := mul_nonneg (sub_nonneg.mpr h) (by norm_num)
    refine le_trans (b := 5873/4687500*L^3 + 22003/15000000*L^2*R +
      43601/37500000*L*R^2 + 759/625000*R^3) (by positivity) ?_
    exact le_of_eq (by unfold L R; ring)

private theorem price (hb : 0 < b) (hk : a ≤ b) (hl : 1/3*b < a)
    (hd : r*a ≤ 17/250*b) :
    r < 1 ∧ cost r*(a-1/3*b)+7/3*(b-a) ≤ 89/15*a := by
  have ha : 0 < a := by linarith
  have ht : 0 < a-17/250*b := by linarith
  have hu : 17/250*b/a < 1 := (div_lt_iff₀ ha).mpr (by linarith)
  have he := (le_div_iff₀ ha).mpr hd
  refine ⟨he.trans_lt hu,le_trans (add_le_add_left
    (mul_le_mul_of_nonneg_right (cost_mono he hu) (sub_nonneg.mpr hl.le)) _) ?_⟩
  unfold cost
  rw [max_mul_of_nonneg _ _ (sub_nonneg.mpr hl.le),← max_add_add_right]
  refine max_le (by linarith only [hk]) ?_
  rw [show 1-17/250*b/a = (a-17/250*b)/a by field_simp]
  have ht' : 0 < a*250 - 17*b := by linarith
  field_simp
  try field_simp
  linarith only [price_poly hl hk]

private theorem upper (hb : 0 ≤ b) (r : ℚ) : meter (1/3) b r ≤ r*(r-1/3*b) := by
  unfold meter
  rcases le_total r b with h|h
  · rw [min_eq_right h]
  rw [min_eq_left h]
  exact mul_le_mul h (by linarith) (by linarith) (hb.trans h)

/-- Once the power exceeds one third of the cap, a double point
is the worst case in the correction for higher multiplicity. -/
private theorem heavy (hb : 0 < b) (hk : a ≤ b) (hl : 1/3*b < a) (n : ℕ) :
    meter (1/3) b (a*(n:ℚ)) ≤ (if 0 < n then a*(a-1/3*b) else 0) +
      7/6*a*(b-a)*((n:ℚ)*(n-1)) := by
  have ha : 0 < a := by linarith
  have hn : n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n := by omega
  rcases hn with rfl|rfl|rfl|hn
  · simp [meter,min_eq_right hb.le]
  · simp [meter,min_eq_right hk]
  · norm_num [meter]
    rcases le_total (a*2) b with h|h
    · rw [min_eq_right h]
      linarith only [mul_nonneg ha.le (sub_nonneg.mpr h)]
    rw [min_eq_left h]
    linarith only [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr h)]
  have ht : 3 ≤ (n:ℚ) := by exact_mod_cast hn
  have hx : b ≤ a*n := by linarith only [hl,mul_le_mul_of_nonneg_left ht ha.le]
  rw [if_pos (by omega : 0 < n),meter,min_eq_left hx]
  have hh : 6 ≤ (n:ℚ)*(n-1) := by nlinarith only [ht, sq_nonneg ((n:ℚ)-3)]
  have he := mul_le_mul_of_nonneg_left hh (mul_nonneg ha.le (sub_nonneg.mpr hk))
  linarith only [he,mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ 6*a-2/3*b by linarith)]

private theorem combine (hb : 0 ≤ b) (hv : 0 ≤ v) (hr : 0 ≤ r) :
    meter (1/3) b (v+r) ≤ meter (1/3) b v + meter (1/3) b r + 2*v*r := by
  have hx : min b (v+r) = min b (min b v + min b r) := by
    rcases le_total v b with a|a
    · rw [min_eq_right a]
      rcases le_total r b with h|h
      · rw [min_eq_right h]
      rw [min_eq_left h,min_eq_left (by linarith : b ≤ v+r),min_eq_left (by linarith : b ≤ v+b)]
    rw [min_eq_left a,min_eq_left (by linarith : b ≤ v+r),
      min_eq_left (le_add_of_nonneg_right (le_min hb hr))]
  have hm : meter (1/3) b (v+r) = meter (1/3) b (min b v+min b r) := by unfold meter;rw [hx]
  rw [hm]
  refine (upper hb _).trans ?_
  unfold meter
  linarith only [mul_le_mul (min_le_right b v) (min_le_right b r) (le_min hb hr) hv]

def charge (b : ℚ) (f : W₂) := 89/15*area f + 2/3*b*(length f+depth f)
private def pay (b a : ℚ) (f : W₂) :=
  89/15*a^2*area f + 2/3*b*a*(length f+depth f)

private theorem prime_pay (hi : Set.InjOn X₀ (Δ:Set K)) (hb : 0 < b)
    (hc : PointPrice X₀ Δ μ) (hf : Prime f)
    (ha : 0 ≤ a) (hk : a ≤ b) (hd : μ*depth f*a ≤ 17/250*b) :
    (∑ z ∈ Δ, meter (1/3) b (a*(ord (X₀ z) f:ℚ))) ≤ pay b a f := by
  have hL := add_nonneg (length_nn f) (depth_nn f)
  have hD := diagonal hi hf
  have hA := area_nn f
  rcases le_or_gt a (1/3*b) with hl|hl
  · have hlight (n : ℕ) : meter (1/3) b (a*(n:ℚ)) ≤ a^2*((n:ℚ)*(n-1)) := by
      refine (upper hb.le _).trans ?_
      linarith only [mul_le_mul_of_nonneg_right hl (mul_nonneg ha (Nat.cast_nonneg (α:=ℚ) n))]
    refine (sum_le_sum (fun z (_ : z ∈ Δ) => hlight (ord (X₀ z) f))).trans ?_
    rw [←mul_sum]
    refine (mul_le_mul_of_nonneg_left hD (sq_nonneg a)).trans ?_
    unfold pay
    linarith only [mul_nonneg (mul_nonneg hb.le ha) hL,mul_nonneg (sq_nonneg a) hA]
  obtain ⟨hu,he⟩ := price hb hk hl hd
  have hp := hc _ hf hu
  refine (sum_le_sum fun z (_ : z ∈ Δ) => heavy hb hk hl (ord (X₀ z) f)).trans ?_
  rw [sum_add_distrib,← mul_sum]
  have hs : ∑ z ∈ Δ, (if 0 < ord (X₀ z) f then a*(a-1/3*b) else 0) =
      a*(a-1/3*b) * ∑ z ∈ Δ, (if 0 < ord (X₀ z) f then (1:ℚ) else 0) := by
    rw [mul_sum]
    simp
  rw [hs]
  refine (add_le_add (mul_le_mul_of_nonneg_left hp (mul_nonneg ha (sub_nonneg.mpr hl.le)))
    (mul_le_mul_of_nonneg_left hD (mul_nonneg (by positivity) (sub_nonneg.mpr hk)))).trans ?_
  unfold pay
  linarith only [mul_le_mul_of_nonneg_right he (mul_nonneg ha hA),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk ha) hL]

private theorem power_pay (hi : Set.InjOn X₀ (Δ:Set K)) (hb : 0 < b)
    (hc : PointPrice X₀ Δ μ) (hf : Prime f) (hm : 0 ≤ μ)
    (hd : μ*depth (f^k) ≤ 17/250*b) :
    score X₀ Δ (1/3) b (f^k) ≤ charge b (f^k) := by
  let a := min b (k:ℚ)
  have ha : 0 ≤ a := le_min hb.le (Nat.cast_nonneg _)
  have hk : a ≤ k := min_le_right _ _
  rw [(power_size hf.ne_zero k).2,← mul_assoc,mul_right_comm] at hd
  have he := (mul_le_mul_of_nonneg_left hk (mul_nonneg hm (depth_nn f))).trans hd
  have hle : pay b a f ≤ pay b k f := by
    have := area_nn f
    have := add_nonneg (length_nn f) (depth_nn f)
    unfold pay
    gcongr
  have heq : pay b k f = charge b (f^k) := by
    unfold pay charge area
    rw [(power_size hf.ne_zero k).1,(power_size hf.ne_zero k).2]
    ring
  refine le_trans ?_ (hle.trans_eq heq)
  refine le_trans (le_of_eq ?_) (prime_pay hi hb hc hf ha (min_le_left _ _) he)
  apply sum_congr rfl
  intro z _
  rw [ord_pow hf.ne_zero,Nat.cast_mul]
  exact reduce_power hb (Nat.cast_nonneg _) _ _

private theorem prod_pay (hi : Set.InjOn X₀ (Δ:Set K)) (hb : 0 ≤ b)
    (hf : f ≠ 0) (hq : q ≠ 0) (hn : IsRelPrime f q)
    (h₁ : score X₀ Δ (1/3) b f ≤ charge b f) (h₂ : score X₀ Δ (1/3) b q ≤ charge b q) :
    score X₀ Δ (1/3) b (f*q) ≤ charge b (f*q) := by
  have hu (z : K) (_ : z ∈ Δ) :
      meter (1/3) b (ord (X₀ z) (f*q)) ≤ meter (1/3) b (ord (X₀ z) f) +
        meter (1/3) b (ord (X₀ z) q) + 2*((ord (X₀ z) f:ℚ)*ord (X₀ z) q) := by
    rw [ord_prod hf hq,Nat.cast_add,← mul_assoc]
    exact combine hb (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine (sum_le_sum hu).trans ?_
  simp only [sum_add_distrib,← mul_sum]
  unfold score charge area at *
  rw [length_mul hf hq,depth_mul hf hq]
  linarith only [h₁,h₂,cross hi hf hq hn,mul_nonneg (length_nn f) (depth_nn q),
    mul_nonneg (depth_nn f) (length_nn q)]

theorem score_bound (hi : Set.InjOn X₀ (Δ:Set K)) (hb : 0 < b)
    (hc : PointPrice X₀ Δ μ) (hm : 0 ≤ μ)
    (hf : f ≠ 0) (hd : μ*depth f ≤ 17/250*b) : score X₀ Δ (1/3) b f ≤ charge b f := by
  induction f using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => exact (hf rfl).elim
  | @h1 y hx =>
    have he (z : K) : ord (X₀ z) y = 0 := by
      apply Nat.eq_zero_of_not_pos
      rw [ord_pos hx.ne_zero]
      exact (hx.map (aeval (X₀ z))).ne_zero
    simp only [score,he,Nat.cast_zero,meter,min_eq_right hb.le,zero_mul,sum_const_zero]
    exact add_nonneg (mul_nonneg (by norm_num) (area_nn y))
      (mul_nonneg (by positivity) (add_nonneg (length_nn y) (depth_nn y)))
  | hpr i hp => exact power_pay hi hb hc hp hm hd
  | @hcp x y hq hx hy =>
    have h₁ := left_ne_zero_of_mul hf
    have h₂ := right_ne_zero_of_mul hf
    rw [depth_mul h₁ h₂,mul_add] at hd
    exact prod_pay hi hb.le h₁ h₂ hq
      (hx h₁ (le_trans (le_add_of_nonneg_right (mul_nonneg hm (depth_nn y))) hd))
      (hy h₂ (le_trans (le_add_of_nonneg_left (mul_nonneg hm (depth_nn x))) hd))

end Third

end Iris71.Geo.Radial
end
end

section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Koala73.Geometry Finset Module
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (aeval pderiv degreeOf eval)
local notation "W₂" => MvPolynomial (Fin 2) Ω
local notation "S₂" => Submodule Ω W₂
variable {f q : MvPolynomial (Fin 2) Ω}
variable {α : Type}
variable {m i j k n h d e : ℕ} {Δ Γ : Finset α}
variable {X₀ : α → Fin 2 → Ω} {z : K} {x : Fin 2 → Ω}
variable {g : Decoders} {w : K}
open Ruling (probe probe_mass probe_order volumeMass_zero)
variable {S : List (Ideal (MvPolynomial (Fin 2) Ω))}
variable {u v : G (Fin 2)} {r s : α → ℕ}
theorem volumePoints (hi : Set.InjOn X₀ (Δ:Set α))
    (hh : ∀ J ∈ S, J.IsPrime ∧ dim J = 0) :
    ∑ z ∈ Δ, (S.map ((probe (X₀ z)).mass 0)).sum ≤ (S.map (fun J => mixed J [])).sum := by
  induction S with
  | nil => simp
  | cons J S ih =>
    obtain ⟨hp,hd⟩ := hh J (List.mem_cons_self ..)
    simp only [List.map_cons,List.sum_cons,sum_add_distrib]
    exact add_le_add (volumeMass_zero hp hd hi) (ih (fun _ hj => hh _ (List.mem_cons_of_mem _ hj)))
theorem volumeIntersection (hi : Set.InjOn X₀ (Δ:Set α))
    (hf : f ≠ 0) (hq : IsRelPrime f q) (hu : f ∈ cube Ω u) (hv : q ∈ cube Ω v)
    (hr : ∀ z ∈ Δ, f ∈ thick (X₀ z) (r z)) (hs : ∀ z ∈ Δ, q ∈ thick (X₀ z) (s z)) :
    ∑ z ∈ Δ, (r z:ℚ)*s z ≤ (u 0:ℚ)*v 1+(u 1:ℚ)*v 0 := by
  have hn : NZ (Ideal.span {f}) q := by
    intro y hy
    rw [Ideal.mem_span_singleton] at hy ⊢
    exact hq.dvd_of_dvd_mul_left hy
  have hd : dim (⊥ : Ideal W₂) ≤ 1+1 := by simp
  have hd₁ := (NZ.bot hf).cut_dim hd
  rw [bot_sup_eq] at hd₁
  have hd₂ := hn.cut_dim (n:=0) hd₁
  obtain ⟨S,hh⟩ := weighted_cycle _ hd₂
  have hi' := volumePoints (S:=S) hi (fun J hj => ⟨(hh.has J hj).1,(hh.has J hj).2.2⟩)
  rw [← mixed_cube]
  refine le_trans ?_ (hi'.trans ?_)
  · refine sum_le_sum fun z hz => ?_
    have hx := (probe (X₀ z)).cut_mass (probe_order (hr z hz)) hd ((NZ.bot hf).cut_dim hd)
    rw [plane_initial,mul_one,bot_sup_eq] at hx
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)).trans
      (((probe (X₀ z)).cut_mass (probe_order (hs z hz)) hd₁ hd₂).trans (hh.germs _))
  have hl : ProperList ([]:List S₂) := by simp [ProperList]
  rw [mixed_list]
  refine (Int.cast_le.mpr (hh.budget [] hl rfl)).trans ?_
  refine (hn.mixed_cut hl hd₁ (cube_good Ω v) hv).trans ?_
  have hm := (NZ.bot hf).mixed_cut (hl.cons (cube_good Ω v)) hd (cube_good Ω u) hu
  rwa [bot_sup_eq] at hm
theorem volumeCross (hi : Set.InjOn X₀ (Δ:Set α)) (hf : f ≠ 0) (hh : q ≠ 0) (hq : IsRelPrime f q) :
    ∑ z ∈ Δ, (ord (X₀ z) f:ℚ)*ord (X₀ z) q ≤ length f*depth q+depth f*length q := by
  have hx := volumeIntersection (r:=fun z => ord (X₀ z) f) (s:=fun z => ord (X₀ z) q) hi hf hq (rectangle f) (rectangle q)
    (fun _ _ => (thick_ord hf).mpr le_rfl)
    (fun _ _ => (thick_ord hh).mpr le_rfl)
  simpa only [entry,length,depth] using hx

/-- The order of a bivariate polynomial at a marked point gives the
linear filtration used in the moving-system restriction theorem. -/
theorem volumeOrders (T : Finset (Fin 2 → Ω)) :
    JetVolume7111.Orders T ord := by
  constructor
  · intro i _ f g hf hg
    exact ord_prod hf hg i
  · intro i _ n
    refine ⟨(thick i n).restrictScalars Ω,?_⟩
    intro f
    change f ∈ thick i n ↔ _
    by_cases hf : f = 0
    · simp [hf]
    rw [thick_ord hf,or_iff_right hf]

/-- Bound the dimension of all sections of the indicated bidegree, with
the same vanishing conditions at each marked label. -/
theorem joint_rank {Δ : Finset K} {X₀ : K → Fin 2 → Ω}
    {μ u s : ℚ} {m d e : ℕ} (hi : Set.InjOn X₀ (Δ:Set K))
    (hc : PointPrice X₀ Δ μ) (hm : 0 ≤ μ) (hp : 0 < m)
    (hu : 0 ≤ u) (hl : u < 1) (hs : μ*((1-s^2)*d) ≤ u*m)
    (hcut : JetVolume7111.Enhanced d e m s (cost u) Δ.card u)
    (V : S₂) [Module.Finite Ω V]
    (hdeg : ∀ f ∈ V, degreeOf 0 f ≤ e ∧ degreeOf 1 f ≤ d)
    (hord : ∀ f ∈ V, ∀ z ∈ Δ, f ∈ thick (X₀ z) m) :
    (finrank Ω V:ℚ) ≤ (d:ℚ)+e+1+s^2*d*e := by
  classical
  obtain ⟨c,hb⟩ := band hu hl
  have h₀ : 0 ≤ c := le_trans (by norm_num : (0:ℚ) ≤ 2/3) hb.base
  have he := Finset.card_image_of_injOn hi
  refine JetVolume7111.interpolate (b:=m) (u:=u) (volumeOrders (Δ.image X₀)) ?_ ?_ h₀ hb.peak hb.ratio
    ?_ ?_ ?_ V hdeg ?_
  · intro x f hf hz
    exact (ord_pos hf).mpr hz
  · intro p q h₁ h₂ hq T
    have hi' : Set.InjOn (fun x : Fin 2 → Ω => x) (T : Set (Fin 2 → Ω)) :=
      fun _ _ _ _ h => h
    exact volumeCross hi' h₁ h₂ hq
  · intro G hG hg
    rw [Finset.sum_image hi]
    have hb' : (0:ℚ) < m := by exact_mod_cast hp
    simpa only [score,meter,bill,area,length,depth,mul_assoc] using
      score_bound hi hb hb' hc hm hG ((mul_le_mul_of_nonneg_left hg hm).trans hs)
  · intro hsmall G hG hg
    rw [Finset.sum_image hi]
    have hb' : (0:ℚ) < m := by exact_mod_cast hp
    simpa only [score,meter,Third.charge,area,length,depth,mul_assoc] using
      Third.score_bound hi hb' hc hm hG (((mul_le_mul_of_nonneg_left hg hm).trans hs).trans
        (mul_le_mul_of_nonneg_right hsmall hb'.le))
  · rw [he]
    exact hcut
  · intro f hf hf₀ i hi'
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hi'
    exact (thick_ord hf₀).mp (hord _ hf z hz)
end Iris71.Geo.Radial
end
end

section
set_option maxHeartbeats 800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open MvPolynomial Koala73.Geometry Module JetVolume7111.Graph
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "V₂" => MvPolynomial (Fin 2) Ω

/-- A strict repeat-bound test pays zero for the entire residual coefficient space. -/
def ticket (d e : ℕ) (s : ℚ) : ℚ :=
  if s = 0 then 0 else (d:ℚ)+e+1+s^2*d*e

theorem ticket_bound {Δ : Finset K} {X₀ : K → Fin 2 → Ω}
    {μ u s : ℚ} {m d e : ℕ} (hi : Set.InjOn X₀ (Δ:Set K))
    (hc : PointPrice X₀ Δ μ) (hm : 0 ≤ μ) (hp : 0 < m)
    (hu : 0 ≤ u) (hl : u < 1) (hs : μ*((1-s^2)*d) ≤ u*m)
    (hcut : JetVolume7111.Enhanced d e m s (cost u) Δ.card u)
    (V : Submodule Ω V₂) [Module.Finite Ω V]
    (hdeg : ∀ f ∈ V, degreeOf 0 f ≤ e ∧ degreeOf 1 f ≤ d)
    (hord : ∀ f ∈ V, ∀ z ∈ Δ, f ∈ thick (X₀ z) m) :
    (finrank Ω V:ℚ) ≤ ticket d e s := by
  unfold ticket
  split
  next h =>
    subst s
    have hs' : μ*d ≤ u*m := by simpa using hs
    have he : V = ⊥ := by
      refine le_bot_iff.mp ?_
      intro f hf
      rw [Submodule.mem_bot]
      by_contra hn
      obtain ⟨he,hd⟩ := hdeg f hf
      have hh := repeat_bound hi hc hm hp hl hs' hn he hd (hord f hf)
      rcases hcut with (hcut|⟨_,_,_,hcut⟩)|⟨_,hbad,_⟩
      · linarith only [hh,hcut]
      · linarith only [hh,hcut,show (0:ℚ) ≤ m*((d:ℚ)+e) by positivity]
      exact lt_irrefl _ hbad
    rw [he]
    simp
  exact joint_rank hi hc hm hp hu hl hs hcut V hdeg hord

private theorem cancel_order {x : Fin 2 → Ω} {m j : ℕ} {f g : V₂}
    (hf : aeval x f ≠ 0) (h : f^j * g ∈ thick x m) : g ∈ thick x m := by
  by_cases hg : g = 0
  · simp [hg]
  have hn : f ≠ 0 := fun he => hf (by rw [he,map_zero])
  have ho := Nat.eq_zero_of_not_pos (mt (ord_pos hn).mp hf)
  rw [thick_ord (mul_ne_zero (pow_ne_zero _ hn) hg),ord_prod (pow_ne_zero _ hn) hg,
    ord_pow hn,ho,mul_zero,zero_add] at h
  exact (thick_ord hg).mpr h

/-- The restriction to an entire jet layer is priced jointly. The order
assumption is on the uncleared numerator before cancelling the common factor. -/
theorem joint_layer {V : Type} [AddCommGroup V] [Module Ω V] [Module.Finite Ω V]
    {D N : V₃} {j δ p m : ℕ} {μ u s : ℚ}
    {Δ : Finset K} {Z₅ : K → Fin 5 → Ω} {Y₂ : K → Fin 2 → Ω}
    (hD : D ≠ 0) (hc : IsRelPrime D N)
    (P : V →ₗ[Ω] Polynomial V₃) (W : Submodule Ω V)
    (hp : ∀ z, (P z).natDegree ≤ j+δ) (hj : ∀ z, ∀ i < j, JetVolume7111.Graph.jet D N i (P z) = 0)
    (hW : ∀ z, z ∈ W ↔ ∀ i < j+1, JetVolume7111.Graph.jet D N i (P z) = 0)
    (a b w r : Fin 3 → ℕ) (hd : ∀ x, degreeOf x D ≤ w x)
    (hn : ∀ x, degreeOf x N ≤ degreeOf x D + a x)
    (hb : ∀ z x, ∀ i ≤ δ, (P z).coeff (i+j) ≠ 0 →
      degreeOf x ((P z).coeff (i+j)) + (i+j)*a x ≤ b x)
    (hr : ∀ x, b x-j*a x+(δ-j)*w x ≤ r x) (ha : r 1 < p)
    (he : ∀ t ∈ Δ, Z₅ t 4 = Z₅ t 3^p) (hy : ∀ t ∈ Δ, Y₂ t = ![Z₅ t 3,Z₅ t 0])
    (hreg : ∀ t ∈ Δ, aeval (basePoint (Z₅ t)) D ≠ 0)
    (hvan : ∀ z t, t ∈ Δ → JetVolume7111.Graph.clear D N δ (Polynomial.hasseDeriv j (P z)) ∈ thick (basePoint (Z₅ t)) m)
    (hi : Set.InjOn Y₂ (Δ:Set K)) (hprice : PointPrice Y₂ Δ μ)
    (hm : 0 ≤ μ) (hm' : 0 < m) (hu : 0 ≤ u) (hl : u < 1)
    (hs : μ*((1-s^2)*r 0) ≤ u*m)
    (hcut : JetVolume7111.Enhanced (r 0) ↑(r 1+p*r 2) m s (cost u) Δ.card u) :
    (finrank Ω V:ℚ) ≤ finrank Ω W + ticket (r 0) (r 1+p*r 2) s := by
  refine JetVolume7111.Graph.layer hD hc P W hp hj hW a b w r hd hn hb hr ha
    (collapse p) (fun _ hf ht => collapse_bounds hf ht)
    (fun f => ∀ t ∈ Δ, f ∈ thick (Y₂ t) m) ?_ ?_
  · intro z f hf t ht
    have ht' := hvan z t ht
    rw [hf] at ht'
    have ho := collapse_order (he t ht) ht'
    rw [map_mul,map_pow] at ho
    rw [hy t ht]
    apply cancel_order _ ho
    rw [collapse_eval (he t ht)]
    exact hreg t ht
  · intro U inst
    exact ticket_bound (d:=r 0) (e:=r 1+p*r 2) hi hprice hm hm' hu hl hs hcut U

end Iris71.Geo.Radial
end
end

section
set_option maxHeartbeats 1500000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical
open scoped Classical
variable {D N F Q J : R} {z : Fin 5 → Ω} {G : Root F}
variable {i j k m u s t n : ℕ}

def jetWeights (u t s : ℕ) : Fin 5 → ℕ := ![u,u,u,t,s]

private theorem remove_first (hf : F ≠ 0) (ha : aeval z (pderiv 3 F) ≠ 0)
    (h : WOrd (jetWeights u t s) z (F*Q) n) :
    WOrd (jetWeights u t s) z Q (n-t) := by
  by_cases hq : Q = 0
  · subst Q
    exact WOrd.zero _ _ _
  have hc : Atlas71.Multi.lowest (jetWeights u t s) (around z F) ≤ t := by
    by_contra! hh
    have h' : WOrd (jetWeights u t s) z F (t+1) := (WOrd.iff_lowest hf).mpr hh
    exact ha ((h'.partial 3).vanish (show 0 < t+1-t by omega))
  rw [WOrd.iff_lowest (mul_ne_zero hf hq),map_mul,
    Atlas71.Multi.lowest_mul _ ((map_ne_zero_iff _ (around_injective z)).mpr hf)
      ((map_ne_zero_iff _ (around_injective z)).mpr hq)] at h
  rw [WOrd.iff_lowest hq]
  omega

/-- Remove all copies of the divisor at the cheaper first-tag weight before
increasing that weight to apply the ordinary tangent estimate. -/
theorem jet_remove (hf : F ≠ 0) (ha : aeval z (pderiv 3 F) ≠ 0) (ht : t ≤ s)
    (h : WOrd (jetWeights u t s) z (F^i*Q) n) :
    WOrd (loadWeights u s) z Q (n-t*i) := by
  induction i generalizing n with
  | zero =>
    rw [pow_zero,one_mul] at h
    rw [Nat.mul_zero,Nat.sub_zero]
    have he : ∀ l, 1 * jetWeights u t s l ≤ loadWeights u s l := by
      intro l
      fin_cases l <;> simp [jetWeights,loadWeights,ht]
    simpa only [one_mul] using h.raise 1 he
  | succ i ih =>
    rw [pow_succ',mul_assoc] at h
    exact (ih (remove_first hf ha h)).lower (by rw [Nat.mul_succ];omega)

theorem Law.jet_visit (p : Law F J N D G) (hz : Regular F J D z)
    (ha : aeval z (pderiv 3 F) ≠ 0) (ht : t ≤ s) (hu : s ≤ u)
    (h : WOrd (jetWeights u t s) z (F^i*Q) n)
    (hm : t*i+s*j+u*(m-1) < n)
    (hk : degreeOf 2 Q ≤ k) {Q' : Polynomial (Root F)}
    (he : vertical F Q = (Polynomial.X-Polynomial.C G)^j*Q') (hj : j ≤ k)
    (hfact : (j.factorial : Ω) ≠ 0) (r : ℕ) :
    Visit (plane F) (residue F D ^ r * Q'.eval G) (basePoint z) (z 1) m := by
  apply p.visit hz hk he hj hfact _ r
  apply load_order hu (order_repeat F (order_left _ (jet_remove p.prime.ne_zero ha ht h)) j)
  omega

end Iris71.Geo.Radial
end
end

section
set_option maxHeartbeats 600000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Finset
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω

/-- A polynomial representative of a root coefficient inherits its order
directly. There is no product over conjugates in this estimate. -/
theorem clear_visit {f : Polynomial Scalar} {r : AdjoinRoot f} {z : Fin 3 → Ω} {u : Ω}
    {m a b d : ℕ} {H B : V₃} (hf : f ≠ 0) (hp : PlaneCap f a b d)
    (hv : Visit f r z u m)
    (heq : AdjoinRoot.of f (unitMap (Fin 3) Ω H) =
      AdjoinRoot.of f (unitMap (Fin 3) Ω B) * r) :
    H ∈ thick z m := by
  refine Gauss.Order.thick (x:=unitMap (Fin 3) Ω H) ?_ rfl
  intro L _ _ _ χ V hc t ht hz
  have h : Chart χ V t z := ⟨hc,ht,hz⟩
  obtain ⟨τ,hτ,he,_⟩ := normOf_factor hf χ
  have hs : Scale χ V (1 : Fin 3 → L) := by
    refine ⟨hc,fun _ => one_ne_zero,fun _ => V.one_mem,?_⟩
    intro i
    rw [Pi.one_apply,one_mul]
    exact (h.near i).bound ht (hc _)
  have hw := hp L χ V 1 hs
  rw [cost_one,Pi.one_apply,shrink_one,map_one,one_mul] at hw
  obtain ⟨h₀,hu,h₂⟩ := hv L χ V t h
  let p : Fin f.natDegree → L := fun i => τ i (AdjoinRoot.root f)
  choose q hq using fun i => normal_exists V (p i)
  have hq' : ∀ i ∈ univ, Normal V (p i) (q i) := fun i _ => hq i
  obtain ⟨i,_,hn⟩ := simple_root hq' hw (product_normal hq' he) (hc u) ht h₀ hu
  have hbase : χ (unitMap (Fin 3) Ω B) ∈ V := by
    have hx : Gauss.Approx V t (coord χ) z := ⟨hc,ht,hz⟩
    have hcomp : χ.comp (unitMap (Fin 3) Ω) = aeval (coord χ) := by
      ext l : 1
      rw [AlgHom.comp_apply,aeval_X]
      rfl
    rw [← AlgHom.comp_apply,hcomp]
    exact (hx.eval B).bound ht (hc _)
  rw [← hτ i,heq,map_mul,hτ i]
  exact (h₂ _ (hτ i) hn).left hbase

variable {D N F Q J : R} {G : Root F} {z : Fin 5 → Ω}
variable {i j k m u s t n : ℕ}

/-- Reduce the order condition in the joint layer bound to the identity
between the coefficient cleared in the base ring and the geometric jet. -/
theorem Law.clear_order (p : Law F J N D G) (hz : Regular F J D z)
    (ha : aeval z (pderiv 3 F) ≠ 0) (ht : t ≤ s) (hu : s ≤ u)
    (h : WOrd (jetWeights u t s) z (F^i*Q) n)
    (hm : t*i+s*j+u*(m-1) < n)
    (hk : degreeOf 2 Q ≤ k) {Q' : Polynomial (Root F)}
    (he : vertical F Q = (Polynomial.X-Polynomial.C G)^j*Q') (hj : j ≤ k)
    (hfact : (j.factorial : Ω) ≠ 0) {H B : V₃}
    (heq : AdjoinRoot.of (plane F) (unitMap (Fin 3) Ω H) =
      AdjoinRoot.of (plane F) (unitMap (Fin 3) Ω B) * Q'.eval G) :
    H ∈ thick (basePoint z) m := by
  have hv := p.jet_visit hz ha ht hu h hm hk he hj hfact 0
  rw [pow_zero,one_mul] at hv
  exact clear_visit p.irred.ne_zero (plane_cap p.free) hv heq

end Iris71.Geo.Radial
end
end

section
set_option maxHeartbeats 600000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "η" => algebraMap V₃ Scalar
variable {D N F Q J : R} {G : Root F} {z : Fin 5 → Ω}
variable {i j k m u s t n w δ : ℕ}

/-- A polynomial in the scaled coordinate has a cleared jet of the required
order at every regular point with a nonzero first tag derivative. -/
theorem Law.scaled_order [Fact (Irreducible (plane F))]
    (p : Law F J N D G) (hz : Regular F J D z)
    (ha : aeval z (pderiv 3 F) ≠ 0) (ht : t ≤ s) (hu : s ≤ u)
    (h : WOrd (jetWeights u t s) z (F^i*Q) n)
    (hm : t*i+s*j+u*(m-1) < n)
    (hk : degreeOf 2 Q ≤ k) {Q' : Polynomial (Root F)}
    (he : vertical F Q = (Polynomial.X-Polynomial.C G)^j*Q') (hj : j ≤ k)
    (hfact : (j.factorial : Ω) ≠ 0)
    {d a l : V₃} {P : Polynomial V₃}
    (hd : d ≠ 0) (hl : l ≠ 0) (hP : P.natDegree ≤ j+δ) (hw : 2*j ≤ w)
    (hg : (AdjoinRoot.of (plane F) (η l)^2)⁻¹ * AdjoinRoot.of (plane F) (η a / η d) = G)
    (hc : (P.map (algebraMap V₃ Scalar)).map (AdjoinRoot.of (plane F)) =
      Polynomial.C (AdjoinRoot.of (plane F) (η l)^w) *
      (vertical F Q).comp (Polynomial.C ((AdjoinRoot.of (plane F) (η l)^2)⁻¹) * Polynomial.X)) :
    JetVolume7111.Graph.clear d a δ (Polynomial.hasseDeriv j P) ∈ thick (basePoint z) m := by
  rw [he] at hc
  refine p.clear_order hz ha ht hu h hm hk he hj hfact (B:=d^δ*l^(w-2*j)) ?_
  exact JetVolume7111.Graph.scaled_clear (D:=d) (N:=a) (l:=l) (P:=P)
    (j:=j) (δ:=δ) (w:=w) hd hl hP hw (AdjoinRoot.of (plane F)) (G:=G) (Q:=Q') hg hc

end Iris71.Geo.Radial
end
end

section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
noncomputable section
namespace Iris71.Geo.Radial
open MvPolynomial Koala73.Geometry Module JetVolume7111.Graph
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω

/-- One vertical slice, with a common degree cap and a separate point order
and rational price for every residual multiplicity. -/
theorem joint_slice {V : Type} [AddCommGroup V] [Module Ω V] [Module.Finite Ω V]
    {D N : V₃} {k p : ℕ} {μ : ℚ} {m : ℕ → ℕ} {u s : ℕ → ℚ}
    {Δ : Finset K} {Z₅ : K → Fin 5 → Ω} {Y₂ : K → Fin 2 → Ω}
    (hD : D ≠ 0) (hc : IsRelPrime D N)
    (P : V →ₗ[Ω] Polynomial V₃) (hp : ∀ z, (P z).natDegree ≤ k)
    (a b w : Fin 3 → ℕ) (r : ℕ → Fin 3 → ℕ)
    (hd : ∀ x, degreeOf x D ≤ w x)
    (hn : ∀ x, degreeOf x N ≤ degreeOf x D + a x)
    (hb : ∀ z x i, (P z).coeff i ≠ 0 → degreeOf x ((P z).coeff i) + i*a x ≤ b x)
    (hr : ∀ j ≤ k, ∀ x, b x-j*a x+(k-j-j)*w x ≤ r j x)
    (ha : ∀ j ≤ k, r j 1 < p)
    (he : ∀ t ∈ Δ, Z₅ t 4 = Z₅ t 3^p) (hy : ∀ t ∈ Δ, Y₂ t = ![Z₅ t 3,Z₅ t 0])
    (hreg : ∀ t ∈ Δ, aeval (basePoint (Z₅ t)) D ≠ 0)
    (hvan : ∀ j ≤ k, ∀ z, (∀ i < j, JetVolume7111.Graph.jet D N i (P z) = 0) → ∀ t ∈ Δ,
      JetVolume7111.Graph.clear D N (k-j) (Polynomial.hasseDeriv j (P z)) ∈
        thick (basePoint (Z₅ t)) (m j))
    (hi : Set.InjOn Y₂ (Δ:Set K)) (hprice : PointPrice Y₂ Δ μ)
    (hm : 0 ≤ μ) (hm' : ∀ j ≤ k, 0 < m j)
    (hu : ∀ j ≤ k, 0 ≤ u j) (hl : ∀ j ≤ k, u j < 1)
    (hs : ∀ j ≤ k, μ*((1-(s j)^2)*r j 0) ≤ u j*m j)
    (hcut : ∀ j ≤ k, JetVolume7111.Enhanced (r j 0) ↑(r j 1+p*r j 2) (m j) (s j) (cost (u j)) Δ.card (u j)) :
    (finrank Ω (LinearMap.range P):ℚ) ≤ ∑ j ∈ Finset.range (k+1),
      ticket (r j 0) (r j 1+p*r j 2) (s j) := by
  refine JetVolume7111.Graph.filtered hD hc P hp _ ?_
  intro j hj U _ _ _ G hG hz W hW
  refine joint_layer (δ:=k-j) (p:=p) (m:=m j) (s:=s j) (u:=u j) hD hc G W ?_ hz hW a b w (r j) hd hn ?_
    (hr j hj) (ha j hj) he hy hreg ?_ hi hprice hm (hm' j hj) (hu j hj) (hl j hj)
    (hs j hj) (hcut j hj)
  · intro y
    obtain ⟨z,he'⟩ := hG y
    rw [← he',Nat.add_sub_of_le hj]
    exact hp z
  · intro y x i _
    obtain ⟨z,he'⟩ := hG y
    rw [← he']
    exact hb _ _ _
  · intro y t ht
    obtain ⟨z,he'⟩ := hG y
    rw [← he']
    exact hvan j hj z (by rw [he'];exact hz y) t ht

end Iris71.Geo.Radial
end
end


section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Gauss MvPolynomial Koala73.Geometry Module JetVolume7111.Graph
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
namespace Quintic

/-- Clear once at the smaller of the two available vertical degrees. -/
def clearing (d w j δ : ℕ) := min w (d+j+δ)
def width (d w j δ : ℕ) := min (w-2*j+(δ-j)) (d-j+2*δ)

theorem clearance {d w j δ : ℕ} (hj : j ≤ d) (hw : 2*j ≤ w) :
    2*j ≤ clearing d w j δ ∧ clearing d w j δ - 2*j + (δ-j) ≤ width d w j δ := by
  unfold clearing width
  omega

def increment (a b : ℕ) : Fin 3 → ℕ := ![9,2*a,2*b]
def divisor (a b : ℕ) : Fin 3 → ℕ := ![4,a,b]
def ceiling (d w A B a b : ℕ) : Fin 3 → ℕ := ![d+4*w,A+a*w,B+b*w]

theorem size {d w j δ : ℕ} (hj : j ≤ d) (hw : 2*j ≤ w) (A B a b : ℕ) (x : Fin 3) :
    ceiling d (clearing d w j δ) A B a b x - j * increment a b x + (δ-j)*divisor a b x ≤
      ceiling (d-j) (width d w j δ) A B a b x := by
  obtain ⟨hle,hwid⟩ := clearance (δ:=δ) hj hw
  have one (n : ℕ) :
      n * clearing d w j δ + (δ-j)*n ≤ j * (2*n) + n * width d w j δ := by
    have hm := Nat.mul_le_mul_left n hwid
    rw [Nat.mul_add, Nat.mul_sub] at hm
    have hs := Nat.mul_le_mul_left n hle
    rw [mul_comm (δ-j),show j*(2*n)=n*(2*j) by ring]
    omega
  fin_cases x
  · simp [ceiling,increment,divisor]
    omega
  · simp [ceiling,increment,divisor]
    have hone := one a
    have := Nat.mul_le_mul_left a hle
    rw [show a*(2*j)=j*(2*a) by ring] at this
    omega
  · simp [ceiling,increment,divisor]
    have hone := one b
    have := Nat.mul_le_mul_left b hle
    rw [show b*(2*j)=j*(2*b) by ring] at this
    omega

/-- The two tag coordinates use a single base-p expansion. -/
theorem collapse_size {A B p : ℕ} (ha : A < p) (x : ℕ) (hb : B < x) :
    A + p*B < p*x := by
  have h : p*(B+1) ≤ p*x := Nat.mul_le_mul_left p hb
  rw [Nat.mul_add,mul_one] at h
  omega

theorem excess {n τ C j k m cut : ℕ} (hc : 0 < C)
    (ht : n < τ*m + C*j) (hk : τ*cut + C*k ≤ n) (hj : j ≤ k) :
    C*(k-j) < τ*(m-cut) := by
  rw [Nat.mul_sub,Nat.mul_sub]
  have hh := Nat.mul_le_mul_left C hj
  omega

end Quintic
end Iris71.Geo.Radial
end
end

section
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Finset
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "η" => algebraMap V₃ Scalar
namespace Quintic

variable {L T : V₃} {Q F : R} {d w A B a b j δ U k : ℕ}

def atom (L T : V₃) (U : ℕ) (e : Fin 5 →₀ ℕ) :=
  MvPolynomial.X 0 ^ e 0 * T ^ e 1 * MvPolynomial.X 1 ^ e 3 * MvPolynomial.X 2 ^ e 4 * L ^ (U-(e 1+2*e 2))

def project (L T : V₃) (U : ℕ) : R →ₗ[Ω] Polynomial V₃ :=
  (MvPolynomial.basisMonomials (Fin 5) Ω).constr Ω fun e =>
    Polynomial.C (atom L T U e) * Polynomial.X ^ (e 2)

theorem monomial_project (L T : V₃) (U : ℕ) (e : Fin 5 →₀ ℕ) (c : Ω) :
    project L T U (monomial e c) =
      Polynomial.C (C c * atom L T U e) * Polynomial.X ^ (e 2) := by
  have he : monomial e c = c • (monomial e 1 : R) := by
    rw [smul_monomial,smul_eq_mul,mul_one]
  have h : project L T U (monomial e 1) = Polynomial.C (atom L T U e) * Polynomial.X ^ (e 2) := by
    simpa only [project,coe_basisMonomials] using
      (MvPolynomial.basisMonomials (Fin 5) Ω).constr_basis Ω
        (fun e => Polynomial.C (atom L T U e) * Polynomial.X ^ (e 2)) e
  rw [he,map_smul,h,Algebra.smul_def,map_mul,mul_assoc]
  rfl

theorem project_degree (L T : V₃) (U : ℕ) (Q : R) :
    (project L T U Q).natDegree ≤ degreeOf 2 Q := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  conv_lhs => rw [as_sum Q,map_sum,Polynomial.finsetSum_coeff]
  refine sum_eq_zero fun e he => ?_
  rw [monomial_project,Polynomial.coeff_C_mul_X_pow]
  have h : e 2 < n := lt_of_le_of_lt (monomial_le_degreeOf 2 he) hn
  split <;> first | rfl | omega

def topSize (a b : ℕ) : Fin 3 → ℕ := ![5,a,b]

theorem atom_bound {e : Fin 5 →₀ ℕ} (c : Ω) (x : Fin 3)
    (hl : ∀ x, degreeOf x L ≤ divisor a b x) (ht : ∀ x, degreeOf x T ≤ topSize a b x)
    (he : e 0 + e 1 + e 2 ≤ d) (hw : e 1 + 2 * e 2 ≤ U) (ha : e 3 ≤ A) (hb : e 4 ≤ B) :
    degreeOf x (C c * atom L T U e) + e 2 * increment a b x ≤ ceiling d U A B a b x := by
  unfold atom
  refine (Nat.add_le_add ((degreeOf_mul_le x _ _).trans (Nat.add_le_add (degreeOf_C _ _).le
      ((degreeOf_mul_le x _ _).trans (Nat.add_le_add
      ((degreeOf_mul_le x _ _).trans (Nat.add_le_add
      ((degreeOf_mul_le x _ _).trans (Nat.add_le_add
      ((degreeOf_mul_le x _ _).trans (Nat.add_le_add
        (degreeOf_pow_le _ _ _) ((degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ (ht x)))))
        (degreeOf_pow_le _ _ _))) (degreeOf_pow_le _ _ _)))
        ((degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ (hl x))))))) (le_refl _)).trans ?_
  · have hmul (n : ℕ) : e 1*n+(U-(e 1+2*e 2))*n+e 2*(2*n) = n*U := by
      rw [show e 2*(2*n) = (2*e 2)*n by ring,← Nat.add_mul,← Nat.add_mul,
        show e 1 + (U-(e 1+2*e 2)) + 2*e 2 = U by omega,mul_comm]
    have h₁ := hmul a
    have h₂ := hmul b
    fin_cases x <;> simp [degreeOf_X,divisor,topSize,increment,ceiling] <;> omega

theorem project_bound (hq : Dims Q d w A B) (hk : degreeOf 2 Q ≤ j+δ)
    (hl : ∀ x, degreeOf x L ≤ divisor a b x) (ht : ∀ x, degreeOf x T ≤ topSize a b x)
    (x : Fin 3) (n : ℕ)
    (hn : (project L T (clearing d w j δ) Q).coeff n ≠ 0) :
    degreeOf x ((project L T (clearing d w j δ) Q).coeff n) + n * increment a b x ≤
      ceiling d (clearing d w j δ) A B a b x := by
  let U := clearing d w j δ
  have formula : (project L T U Q).coeff n =
      ∑ e ∈ Q.support, (project L T U (monomial e (Q.coeff e))).coeff n := by
    conv_lhs => rw [as_sum Q,map_sum,Polynomial.finsetSum_coeff]
  rw [formula] at hn ⊢
  have hterm (e : Fin 5 →₀ ℕ) (he : e ∈ Q.support) :
      degreeOf x (C (Q.coeff e) * atom L T U e) + e 2 * increment a b x ≤ ceiling d U A B a b x := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hq e he
    have hz := (monomial_le_degreeOf 2 he).trans hk
    exact atom_bound _ _ hl ht h₁ (le_min h₂ (by omega)) h₃ h₄
  obtain ⟨e,he,he'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  rw [monomial_project,Polynomial.coeff_C_mul_X_pow] at he'
  have hz : n = e 2 := by split at he' <;> first | contradiction | omega
  have hm : n * increment a b x ≤ ceiling d U A B a b x := by
    rw [hz]
    exact le_trans (Nat.le_add_left _ _) (hterm _ he)
  refine (Nat.le_sub_iff_add_le hm).mp ((degreeOf_sum_le _ _ _).trans (Finset.sup_le ?_))
  intro f hf
  rw [monomial_project,Polynomial.coeff_C_mul_X_pow]
  split
  · have h : f 2 = n := by omega
    have h' := hterm f hf
    rw [h] at h'
    exact Nat.le_sub_of_add_le h'
  simp

end Quintic
end Iris71.Geo.Radial
end
end

section
set_option maxHeartbeats 2100000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Finset
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "η" => algebraMap V₃ Scalar
namespace Quintic
variable {F Q : R} {L T : V₃} {d w A B j δ U : ℕ}

def inject (F : R) : V₃ →+* Root F := (AdjoinRoot.of (plane F)).comp η

theorem inject_ne [Fact (Irreducible (plane F))] (hl : L ≠ 0) : inject F L ≠ 0 := by
  exact (map_ne_zero_iff (AdjoinRoot.of (plane F)) (AdjoinRoot.of (plane F)).injective).mpr
    ((map_ne_zero_iff η (IsFractionRing.injective V₃ Scalar)).mpr hl)

theorem vertical_var (F : R) (i : Fin 5) :
    vertical F (MvPolynomial.X i) = ![Polynomial.C (inject F (MvPolynomial.X 0)),Polynomial.C (AdjoinRoot.root (plane F)),
      Polynomial.X,Polynomial.C (inject F (MvPolynomial.X 1)),Polynomial.C (inject F (MvPolynomial.X 2))] i := by
  by_cases hi : i = 2
  · subst i
    change (unpack 2 (MvPolynomial.X 2)).map (residue F) = Polynomial.X
    rw [unpack,aeval_X,if_pos rfl,Polynomial.map_X]
  rw [vertical_free _ (degreeOf_X_of_ne (Ne.symm hi))]
  change Polynomial.C (AdjoinRoot.mk (plane F) (plane (MvPolynomial.X i))) = _
  rw [plane_X]
  fin_cases i <;> first | rfl | exact False.elim (hi rfl)

theorem vertical_const (F : R) (c : Ω) :
    vertical F (C c) = Polynomial.C (inject F (C c)) := by
  rw [vertical_free _ (degreeOf_C ..)]
  change Polynomial.C (AdjoinRoot.mk (plane F) (plane (algebraMap Ω R c))) = _
  rw [plane.commutes]
  change Polynomial.C (AdjoinRoot.of (plane F) (algebraMap Ω Scalar c)) = _
  rw [IsScalarTower.algebraMap_apply Ω V₃ Scalar]
  rfl

theorem vertical_monomial (F : R) (e : Fin 5 →₀ ℕ) (c : Ω) :
    vertical F (monomial e c) =
      Polynomial.C (inject F (C c) * inject F (MvPolynomial.X 0)^e 0 * AdjoinRoot.root (plane F)^e 1 *
        inject F (MvPolynomial.X 1)^e 3 * inject F (MvPolynomial.X 2)^e 4) * Polynomial.X^e 2 := by
  rw [monomial_eq,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fin.prod_univ_five]
  simp only [map_mul,map_pow,vertical_var,vertical_const,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val,Matrix.cons_val_succ]
  ring

private theorem scalars {E : Type} [Field E] (l t y : E) (hl : l ≠ 0) (h : l*y=t)
    (r s : ℕ) (hs : r+2*s ≤ U) :
    t^r*l^(U-(r+2*s)) = l^U*y^r*((l^2)⁻¹)^s := by
  have hh : l^U = l^(U-(r+2*s))*l^r*(l^2)^s := by
    rw [← pow_mul,← pow_add,← pow_add,show U-(r+2*s)+r+2*s=U by omega]
  have hn := pow_ne_zero s (pow_ne_zero 2 hl)
  rw [← h,hh,mul_pow,inv_pow]
  field_simp

theorem project_monomial_eq [Fact (Irreducible (plane F))]
    (e : Fin 5 →₀ ℕ) (c : Ω) (hl : L ≠ 0)
    (hr : inject F L * AdjoinRoot.root (plane F) = inject F T)
    (hu : e 1+2*e 2 ≤ U) :
    ((project L T U (monomial e c)).map η).map (AdjoinRoot.of (plane F)) =
      Polynomial.C (inject F L ^ U) *
      (vertical F (monomial e c)).comp (Polynomial.C ((inject F L ^ 2)⁻¹) * Polynomial.X) := by
  rw [monomial_project,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,
    Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,vertical_monomial,
    Polynomial.mul_comp,Polynomial.C_comp,Polynomial.pow_comp,Polynomial.X_comp]
  change Polynomial.C (inject F (C c * atom L T U e)) * Polynomial.X ^ (e 2) = _
  have key := scalars _ _ _ (inject_ne hl) hr (e 1) (e 2) hu
  rw [atom]
  simp only [map_mul,map_pow,mul_pow]
  have h := congrArg (Polynomial.C : Root F →+* Polynomial (Root F)) key
  simp only [map_mul,map_pow] at h
  linear_combination Polynomial.C (inject F (C c)) * Polynomial.C (inject F (MvPolynomial.X 0))^e 0 *
    Polynomial.C (inject F (MvPolynomial.X 1))^e 3 * Polynomial.C (inject F (MvPolynomial.X 2))^e 4 * Polynomial.X^e 2 * h

theorem project_eq [Fact (Irreducible (plane F))]
    (hq : Dims Q d w A B) (hk : degreeOf 2 Q ≤ j+δ) (hl : L ≠ 0)
    (hr : inject F L * AdjoinRoot.root (plane F) = inject F T) :
    ((project L T (clearing d w j δ) Q).map η).map (AdjoinRoot.of (plane F)) =
      Polynomial.C (inject F L ^ clearing d w j δ) *
      (vertical F Q).comp (Polynomial.C ((inject F L ^ 2)⁻¹) * Polynomial.X) := by
  rw [as_sum Q,map_sum,Polynomial.map_sum,Polynomial.map_sum,map_sum,Polynomial.sum_comp,Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => project_monomial_eq e _ hl hr ?_
  have h := (hq e he).1
  have hz := (monomial_le_degreeOf 2 he).trans hk
  exact le_min (hq e he).2.1 (by omega)

end Quintic
end Iris71.Geo.Radial
end
end

section
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "η" => algebraMap V₃ Scalar
namespace Quintic
variable {F Q : R} {L T U W : V₃} {a b : ℕ}

def pull : R →ₐ[Ω] V₃ :=
  aeval ![MvPolynomial.X 0,0,0,MvPolynomial.X 1,MvPolynomial.X 2]

lemma pull_eq (h₁ : degreeOf 1 Q = 0) (h₂ : degreeOf 2 Q = 0) :
    rename baseSlots (pull Q) = Q := by
  apply MvPolynomial.hom_congr_vars (f₁:=((rename baseSlots).comp pull).toRingHom)
    (f₂:=RingHom.id R) (p₁:=Q) _ _ rfl
  · ext c : 1
    exact ((rename baseSlots).comp pull).commutes c
  intro i hi _
  have hi' := mem_vars_iff_degreeOf_ne_zero.mp hi
  change rename baseSlots (pull (MvPolynomial.X i)) = MvPolynomial.X i
  rw [pull,aeval_X]
  fin_cases i
  · exact rename_X _ 0
  · exact (hi' h₁).elim
  · exact (hi' h₂).elim
  · exact rename_X _ 1
  exact rename_X _ 2

theorem split_linear (h : Dims Q 5 1 a b) :
    ∃ L T : V₃, Q = rename baseSlots L * MvPolynomial.X 1 + rename baseSlots T ∧
      (∀ x, degreeOf x L ≤ divisor a b x) ∧ (∀ x, degreeOf x T ≤ topSize a b x) := by
  let f := unpack 1 Q
  let v := fun i => pull (f.coeff i)
  have hv (i) : rename baseSlots (v i) = f.coeff i :=
    pull_eq (unpack_clean ..) (Nat.eq_zero_of_le_zero ((h.unpackV (i:=i)).bound.trans (by omega)))
  have hx : f.natDegree ≤ 1 := (unpack_degree ..).trans
    (degreeOf_le_iff.mpr fun e he => by have := (h e he).2.1;omega)
  have dim (i : ℕ) (x : Fin 3) : degreeOf x (v i) ≤ (![5-i,a,b] : Fin 3 → ℕ) x := by
    rw [←degreeOf_rename_of_injective base_inj,hv,degreeOf_le_iff]
    intro e he
    obtain ⟨hd,_,ha,hb⟩ := h.unpackV (i:=i) e he
    fin_cases x
    · change e 0 ≤ 5-i
      omega
    · exact ha
    exact hb
  refine ⟨v 1,v 0,?_,dim 1,dim 0⟩
  have hp := congrArg (Polynomial.eval (MvPolynomial.X (1 : Fin 5) : R))
    (Polynomial.eq_X_add_C_of_natDegree_le_one hx)
  rw [hv,hv]
  simpa only [f,unpack_at,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X] using hp

lemma residue_base (F : R) (v : V₃) :
    residue F (rename baseSlots v) = inject F v := by
  induction v using MvPolynomial.induction_on with
  | C c =>
    rw [rename_C]
    exact Polynomial.C_injective (by rw [←vertical_free _ (degreeOf_C ..),vertical_const])
  | add f g hf hg => rw [map_add,map_add,map_add,hf,hg]
  | mul_X f i hf =>
    rw [map_mul,map_mul,hf,map_mul,rename_X]
    congr 1
    change AdjoinRoot.mk (plane F) (plane (MvPolynomial.X _)) = _
    rw [plane_X]
    fin_cases i <;> rfl

lemma eval_base (z : Fin 5 → Ω) (v : V₃) :
    aeval z (rename baseSlots v) = aeval (basePoint z) v := by
  have h : (aeval z).comp (rename (R:=Ω) baseSlots) = aeval (basePoint z) := by
    ext i : 1
    rw [AlgHom.comp_apply,rename_X,aeval_X,aeval_X]
    fin_cases i <;> rfl
  exact DFunLike.congr_fun h v

lemma pderiv1_base (v : V₃) : pderiv 1 (rename baseSlots v) = 0 := by
  induction v using MvPolynomial.induction_on with
  | C c => rw [rename_C,pderiv_C]
  | add f g hf hg => rw [map_add,map_add,hf,hg,add_zero]
  | mul_X f i hf =>
    have h : baseSlots i ≠ 1 := by fin_cases i <;> decide
    rw [map_mul,rename_X,pderiv_mul,hf,pderiv_X_of_ne h,zero_mul,mul_zero,add_zero]

lemma base_lead (h : Q = rename baseSlots L * MvPolynomial.X 1 + rename baseSlots T) :
    pderiv 1 Q = rename baseSlots L := by
  rw [h,map_add,pderiv_mul,pderiv_X_self,pderiv1_base,pderiv1_base]
  ring

lemma eq_root (hp : F ∣ Q) (h : Q = rename baseSlots L * MvPolynomial.X 1 + rename baseSlots T) :
    inject F L * AdjoinRoot.root (plane F) = inject F (-T) := by
  have he : residue F F = 0 := AdjoinRoot.mk_eq_zero.mpr (dvd_refl _)
  have hh := map_dvd (residue F) hp
  rw [he,zero_dvd_iff,h,map_add,map_mul,residue_base,residue_base] at hh
  rw [map_neg]
  have hx : residue F (MvPolynomial.X 1) = AdjoinRoot.root (plane F) := by
    change AdjoinRoot.mk (plane F) (plane (MvPolynomial.X 1)) = _
    rw [plane_X]
    rfl
  exact eq_neg_of_add_eq_zero_left (by rw [←hx];exact hh)

end Quintic
end Iris71.Geo.Radial
end
end

section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Flow Ruling
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "η" => algebraMap V₃ Scalar
namespace Quintic
variable {F : R} {H : Raw} {G : Root F} {L T U W : V₃} {a b : ℕ}

/-- If the lifted plane is L Y₁ + T, its coefficient derivative is U Y₁ + W. -/
def numerator (L T U W : V₃) :=
  T*L*U + T*L*pderiv 0 T - W*L^2 - T^2*pderiv 0 L

lemma diff_top (ht : ∀ x, degreeOf x T ≤ topSize a b x) (x : Fin 3) :
    degreeOf x (pderiv 0 T) ≤ divisor a b x := by
  fin_cases x
  · have h : degreeOf 0 T ≤ 5 := ht 0
    exact (degreeOf_pderiv_le_sub_one _ _).trans (Nat.sub_le_sub_right h 1)
  · exact (deriv_degree 1 0 T).trans (ht 1)
  exact (deriv_degree 2 0 T).trans (ht 2)

theorem numerator_bound (hl : ∀ x, degreeOf x L ≤ divisor a b x)
    (ht : ∀ x, degreeOf x T ≤ topSize a b x)
    (hu : ∀ x, degreeOf x U ≤ divisor a b x) (hw : ∀ x, degreeOf x W ≤ topSize a b x) (x : Fin 3) :
    degreeOf x (numerator L T U W) ≤ degreeOf x L + increment a b x := by
  have key : topSize a b x + divisor a b x = increment a b x := by
    fin_cases x <;> simp [divisor,topSize,increment,two_mul]
  have hmid (v : V₃) (hv : degreeOf x v ≤ divisor a b x) :
      degreeOf x (T*L*v) ≤ degreeOf x L + increment a b x := by
    have hh := degreeOf_mul_le x T L
    have := ht x
    exact (degreeOf_mul_le x _ _).trans (by omega)
  refine (degreeOf_sub_le _ _ _).trans (max_le ((degreeOf_sub_le _ _ _).trans (max_le
    ((degreeOf_add_le _ _ _).trans (max_le (hmid _ (hu x)) (hmid _ (diff_top ht x)))) ?_)) ?_)
  · have h₀ := hl x
    have h₁ := hw x
    have h₂ := degreeOf_pow_le x L 2
    exact (degreeOf_mul_le x _ _).trans (by omega)
  · by_cases h : degreeOf 0 L = 0
    · have hz : pderiv 0 L = 0 :=
        pderiv_eq_zero_of_notMem_vars (fun hm => mem_vars_iff_degreeOf_ne_zero.mp hm h)
      simp [hz]
    have h₀ := ht x
    have h₁ := degreeOf_pow_le x T 2
    have h₂ := deriv_degree x 0 L
    have h₃ := degreeOf_pderiv_le_sub_one 0 L
    refine (degreeOf_mul_le x _ _).trans ?_
    fin_cases x <;> simp [topSize,increment] at h₀ h₁ h₂ ⊢ <;> omega

lemma bottom_eq (h : includeRaw H = rename baseSlots L * MvPolynomial.X 1 + rename baseSlots T) :
    botH H = rename baseSlots (2*L) := by
  have he : botH H = 2*pderiv 1 (includeRaw H) := by
    rw [botH,Flow.slope,map_mul,map_ofNat,includeRaw,pderiv_map]
  rw [he,base_lead h,map_mul,map_ofNat]

theorem numerator_eval [Fact (Irreducible (plane F))]
    (h : includeRaw H = rename baseSlots L * MvPolynomial.X 1 + rename baseSlots T)
    (h' : includeRaw (pderivX H) = rename baseSlots U * MvPolynomial.X 1 + rename baseSlots W)
    (hr : inject F L * AdjoinRoot.root (plane F) = inject F (-T)) :
    inject F (numerator L T U W) = -(inject F L ^ 2 * residue F (topH H)) := by
  have hd : topH H = includeRaw (pderivX H) + MvPolynomial.X 1 * pderiv 0 (includeRaw H) := by
    rw [topH,drift,map_add,map_mul,show includeRaw (MvPolynomial.X 1) = MvPolynomial.X 1 from map_X ..,
      includeRaw,pderiv_map]
  have hx : residue F (MvPolynomial.X 1) = AdjoinRoot.root (plane F) := by
    change AdjoinRoot.mk (plane F) (plane (MvPolynomial.X 1)) = _
    rw [plane_X]
    rfl
  have d₀ (v : V₃) : pderiv 0 (rename baseSlots v) = rename baseSlots (pderiv 0 v) :=
    pderiv_rename base_inj 0 v
  rw [hd,h',h,map_add (pderiv 0),pderiv_mul,d₀,d₀,pderiv_X_of_ne (by decide : (1 : Fin 5) ≠ 0)]
  rw [map_neg] at hr
  have he : inject F T = -(inject F L * AdjoinRoot.root (plane F)) := by rw [hr,neg_neg]
  simp only [numerator,map_mul,map_pow,map_sub,map_add,map_zero,residue_base,hx,he]
  ring

structure Data (F : R) [Fact (Irreducible (plane F))] (H : Raw) (G : Root F) (a b : ℕ) (L T den num : V₃) : Prop where
  lead : L ≠ 0
  live : den ≠ 0
  cop : IsRelPrime den num
  root : inject F L * AdjoinRoot.root (plane F) = inject F T
  graph : (inject F L ^ 2)⁻¹ * AdjoinRoot.of (plane F) (η num / η den) = G
  regular : ∀ z, Regular F (jetH H) (botH H) z → aeval (basePoint z) den ≠ 0
  lead_bound : ∀ x, degreeOf x L ≤ divisor a b x
  top_bound : ∀ x, degreeOf x T ≤ topSize a b x
  den_bound : ∀ x, degreeOf x den ≤ divisor a b x
  num_bound : ∀ x, degreeOf x num ≤ degreeOf x den + increment a b x

theorem rational_graph [Fact (Irreducible (plane F))]
    (law : Law F (jetH H) (topH H) (botH H) G) (hf : F ∣ includeRaw H) (hh : Flow.Fits H 5 1 a b) :
    ∃ L T den num : V₃, Data F H G a b L T den num := by
  obtain ⟨L,T,h,hl,ht⟩ := split_linear (dims_raw hh)
  have h' : Flow.Fits (pderivX H) 5 1 a b := fun e he => hh e (support_pderivX_subset _ he)
  obtain ⟨U,W,hs,hu,hw⟩ := split_linear (dims_raw h')
  have hr := eq_root hf h
  have hn := numerator_eval h hs hr
  have hb := bottom_eq h
  have hd := law.bottom_ne
  rw [hb,residue_base] at hd
  have hm : (2:V₃)*L ≠ 0 := by intro hz;rw [hz,map_zero] at hd;contradiction
  have hL := right_ne_zero_of_mul hm
  have hnum := numerator_bound hl ht hu hw
  obtain ⟨den,num,g,hcop,hden,hN⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors _ hm (numerator L T U W)
  have hgd : g*den ≠ 0 := by rwa [hden]
  have hg := left_ne_zero_of_mul hgd
  have hde := right_ne_zero_of_mul hgd
  have hhg (x : Fin 3) : degreeOf x g + degreeOf x den = degreeOf x L := by
    rw [←degreeOf_mul_eq hg hde,hden,degreeOf_mul_eq (left_ne_zero_of_mul hm) hL,
      show (2:V₃)=C (2:Ω) by rw [map_ofNat],degreeOf_C,zero_add]
  refine ⟨L,-T,den,num,hL,hde,hcop,hr,?_,?_,hl,fun x => by rw [degreeOf_neg]; exact ht x,?_,?_⟩
  · have hbal := law.balance.equation
    rw [hb,residue_base] at hbal
    have h₀ : inject F L ≠ 0 := inject_ne hL
    have h₁ : inject F den ≠ 0 := inject_ne hde
    have h₂ : inject F g ≠ 0 := inject_ne hg
    rw [map_div₀]
    change (inject F L ^ 2)⁻¹ * (inject F num / inject F den) = G
    apply mul_left_cancel₀ (pow_ne_zero 2 h₀)
    rw [mul_inv_cancel_left₀ (pow_ne_zero _ h₀),div_eq_iff h₁]
    apply mul_left_cancel₀ h₂
    rw [←map_mul,hN,hn,neg_mul_eq_mul_neg,←hbal,←hden,map_mul]
    ring
  · intro z hz
    have hactive := hz.active
    rw [hb,eval_base,←hden,map_mul] at hactive
    exact right_ne_zero_of_mul hactive
  · intro x
    have := hhg x
    have := hl x
    omega
  intro x
  by_cases he : num = 0
  · simp [he]
  have hh' := hnum x
  rw [←hN,degreeOf_mul_eq hg he] at hh'
  have := hhg x
  omega

end Quintic
end Iris71.Geo.Radial
end
end

section
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss Polynomial Koala73.Geometry Atlas71.Multi
open MvPolynomial (degreeOf)
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "η" => algebraMap V₃ Scalar

private lemma unscale {E : Type} [Field E] {j : ℕ} {v t a b g : E} {Q H : Polynomial E}
    (hv : v ≠ 0) (ht : t ≠ 0) (he : a*t*g = b)
    (hp : C v * Q.comp (C t⁻¹ * Polynomial.X) = (C a * Polynomial.X - C b)^j * H) :
    (Polynomial.X - C g)^j ∣ Q := by
  have h := congrArg (fun p : Polynomial E => p.comp (C t*Polynomial.X)) hp
  have hl : C a * (C t * Polynomial.X) - C b = C (a*t)*(Polynomial.X - C g) := by
    rw [←he,map_mul,map_mul]
    ring
  have hm : C t⁻¹ * (C t * Polynomial.X) = Polynomial.X := by
    rw [←mul_assoc,←map_mul,inv_mul_cancel₀ ht,map_one,one_mul]
  rw [mul_comp,C_comp,comp_assoc,mul_comp,C_comp,X_comp,hm,comp_X,
    mul_comp,pow_comp,sub_comp,mul_comp,C_comp,X_comp,C_comp,hl,mul_pow] at h
  refine ⟨C v⁻¹ * C (a*t)^j * H.comp (C t*Polynomial.X),?_⟩
  have hn : C v ≠ 0 := (map_ne_zero_iff _ C_injective).mpr hv
  apply mul_left_cancel₀ hn
  rw [h]
  have hc : C v * C v⁻¹ = (1 : Polynomial E) := by rw [←map_mul,mul_inv_cancel₀ hv,map_one]
  linear_combination -(Polynomial.X-C g)^j*C (a*t)^j*H.comp (C t*Polynomial.X)*hc

variable {F Q : R} {H : Flow.Raw} {G : Root F} [Fact (Irreducible (plane F))]
variable {L T den num : V₃} {a b d w A B j δ k : ℕ}

theorem Data.divides (g : Data F H G a b L T den num)
    (hq : Dims Q d w A B) (hk : degreeOf 2 Q ≤ j+δ)
    (hz : ∀ i < k, JetVolume7111.Graph.jet den num i (project L T (clearing d w j δ) Q) = 0) :
    (Polynomial.X-C G)^k ∣ vertical F Q := by
  obtain ⟨M,hM⟩ := JetVolume7111.Graph.factor (P:=project L T (clearing d w j δ) Q)
    (j:=k) g.live g.cop hz
  have hp := project_eq hq hk g.lead g.root
  simp only [hM,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,map_C,map_X] at hp
  have hl : inject F L ≠ 0 := inject_ne g.lead
  have hc : inject F den * inject F L^2 * G = inject F num := by
    have hh := g.graph
    rw [map_div₀] at hh
    change (inject F L ^ 2)⁻¹ * (inject F num / inject F den) = G at hh
    rw [←hh,mul_assoc,mul_inv_cancel_left₀ (pow_ne_zero _ hl),mul_div_cancel₀ _ (inject_ne g.live)]
  exact unscale (pow_ne_zero _ hl) (pow_ne_zero _ hl) hc hp.symm

end Iris71.Geo.Radial.Quintic
end
end

section
set_option maxHeartbeats 2400000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
namespace Quintic

def dims (d w A B a b k j : ℕ) := ceiling (d-j) (width d w j (k-j)) A B a b

def charge (d w A B a b k p : ℕ) (s : ℕ → ℚ) :=
  ∑ j ∈ Finset.range (k+1), let r := dims d w A B a b k j;
                             ticket (r 0) (r 1+p*r 2) (s j)

theorem Data.slice {V : Type} [AddCommGroup V] [Module Ω V] [Module.Finite Ω V]
    {F : R} {H : Flow.Raw} {G : Root F} [Fact (Irreducible (plane F))]
    {den num L T : V₃} {p i τ t c n k d w A B a b : ℕ} {μ : ℚ}
    {m : ℕ → ℕ} {u s : ℕ → ℚ} {Δ : Finset K} {Z₅ : K → Fin 5 → Ω} {Y₂ : K → Fin 2 → Ω}
    (g : Data F H G a b L T den num)
    (law : Law F (jetH H) (topH H) (botH H) G)
    (reg : ∀ z ∈ Δ, Regular F (jetH H) (botH H) (Z₅ z))
    (tag : ∀ z ∈ Δ, aeval (Z₅ z) (pderiv 3 F) ≠ 0)
    (ht : t ≤ c) (hc : c ≤ τ) (hm : ∀ j ≤ k, t*i+c*j+τ*(m j-1) < n)
    (hd : k ≤ d) (hw : 2*k ≤ w)
    (hfact : ∀ j ≤ k, (j.factorial : Ω) ≠ 0)
    (Q : V →ₗ[Ω] R) (hq : ∀ v, Dims (Q v) d w A B) (hk : ∀ v, degreeOf 2 (Q v) ≤ k)
    (hon : ∀ v, ∃ q, vertical F q = vertical F (Q v) ∧
      ∀ z ∈ Δ, WOrd (jetWeights τ t c) (Z₅ z) (F^i*q) n)
    (ha : ∀ j ≤ k, A + a*width d w j (k-j) < p)
    (he : ∀ z ∈ Δ, Z₅ z 4 = Z₅ z 3^p)
    (hy : ∀ z ∈ Δ, Y₂ z = ![Z₅ z 3,Z₅ z 0])
    (hi : Set.InjOn Y₂ (Δ:Set K)) (hprice : PointPrice Y₂ Δ μ)
    (hμ : 0 ≤ μ) (hm' : ∀ j ≤ k, 0 < m j)
    (hu : ∀ j ≤ k, 0 ≤ u j) (hl : ∀ j ≤ k, u j < 1)
    (hs : ∀ j ≤ k, μ*((1-(s j)^2)*(dims d w A B a b k j 0)) ≤ u j*m j)
    (hcut : ∀ j ≤ k, let r := dims d w A B a b k j;
                      JetVolume7111.Enhanced (r 0) ↑(r 1+p*r 2) (m j) (s j) (cost (u j)) Δ.card (u j)) :
    let P := (project L T (min w (d+k))).comp Q
    (finrank Ω (LinearMap.range P):ℚ) ≤ charge d w A B a b k p s := by
  let P := (project L T (min w (d+k))).comp Q
  have hp (v) : (P v).natDegree ≤ k := (project_degree _ _ _ (Q v)).trans (hk v)
  refine joint_slice (p:=p) (s:=s) (u:=u) (m:=m) g.live g.cop P hp (increment a b)
    (ceiling d (min w (d+k)) A B a b) (divisor a b) (dims d w A B a b k)
    g.den_bound g.num_bound ?_ ?_ ha he hy (fun z hz => g.regular _ (reg z hz)) ?_
    hi hprice hμ hm' hu hl hs hcut
  · intro v x l
    simpa only [P,LinearMap.comp_apply,clearing,Nat.add_zero,Nat.zero_add] using
      project_bound (j:=0) (δ:=k) (hq v) (by simpa using hk v) g.lead_bound g.top_bound x l
  · intro j hj x
    have h := size (δ:=k-j) (hj.trans hd) (by omega : 2*j ≤ w) A B a b x
    rw [clearing,add_assoc d j _,Nat.add_sub_of_le hj] at h
    exact h
  intro j hj v hjets z hz
  have hk' : degreeOf 2 (Q v) ≤ 0+k := by simpa using hk v
  obtain ⟨M,hM⟩ := g.divides (j:=0) (δ:=k) (k:=j) (hq v) hk'
    (by simpa only [P,LinearMap.comp_apply,clearing,Nat.add_zero] using hjets)
  have hscale := project_eq (j:=0) (δ:=k) (hq v) hk' g.lead g.root
  simp only [clearing,Nat.add_zero] at hscale
  obtain ⟨q,heq,hwq⟩ := hon v
  rw [←heq] at hscale hM
  exact law.scaled_order (reg z hz) (tag z hz) ht hc (hwq z hz) (hm j hj)
    (le_max_left (degreeOf 2 q) k) hM (hj.trans (le_max_right _ _))
    (hfact j hj) g.live g.lead ((hp v).trans (Nat.add_sub_of_le hj).symm.le)
    (le_min (by omega) (by omega) : 2*j ≤ min w (d+k)) g.graph hscale

end Quintic
end Iris71.Geo.Radial
end
end

/- QuinticSpace -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B d₀ w₀ i j n : ℕ} {F Q J D N : R} {G : Root F}
structure Tray where
  x : ℕ
  y : ℕ
  a : ℕ
  b : ℕ
  A : ℕ
  B : ℕ
  capD : ℕ
  capW : ℕ
def tray (F : R) (A B d₀ w₀ : ℕ) : Tray :=
  ⟨planeX F,planeY F,planeA F,planeB F,A,B,d₀,w₀⟩
def allowed (q : Tray) (i j : ℕ) (e : Vector5) : Prop :=
  e 0 + e 1 + e 2 + q.x*i + j ≤ q.capD ∧
  e 1 + 2*e 2 + q.y*i + 2*j ≤ q.capW ∧
  e 3 + q.a*i < q.A ∧ e 4 + q.b*i < q.B
def bin (q : Tray) (i j : ℕ) : System :=
  restrictSupport Ω {e | allowed q i j e}
variable {q : Tray} {e : Vector5}
theorem mem_bin : Q ∈ bin q i j ↔ ∀ e ∈ Q.support, allowed q i j e := by
  rw [bin,mem_restrictSupport_iff]
  exact ⟨fun h e he => h he,fun h _ he => h _ he⟩
instance bin_finite (q : Tray) (i j : ℕ) : Module.Finite Ω (bin q i j) := by
  have := (box_good slots Ω q.capD q.capW ![q.A,q.B]).2
  apply Submodule.finiteDimensional_of_le (S₂:=boxSpace slots Ω q.capD q.capW ![q.A,q.B])
  intro Q hQ
  rw [boxSpace,mem_restrictSupport_iff]
  intro e he
  obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_bin.mp hQ _ he
  refine ⟨show e 0 + e 1 + e 2 ≤ q.capD by omega,show e 1 + 2*e 2 ≤ q.capW by omega,?_⟩
  intro k;fin_cases k
  · exact (Nat.le_add_right (e 3) _).trans h₃.le
  exact (Nat.le_add_right (e 4) _).trans h₄.le
theorem mem_bin_weight (hn : Q ≠ 0) :
    Q ∈ bin q i j ↔ wt (jetF slots) Q + q.x*i + j ≤ q.capD ∧
      wt (idxF slots) Q + q.y*i + 2*j ≤ q.capW ∧
      degreeOf 3 Q + q.a*i < q.A ∧ degreeOf 4 Q + q.b*i < q.B := by
  rw [mem_bin]
  constructor
  · intro h
    have he := support_nonempty.mpr hn
    obtain ⟨u,hu,eu⟩ := exists_mem_eq_sup _ he (jetF slots)
    obtain ⟨v,hv,ev⟩ := exists_mem_eq_sup _ he (idxF slots)
    obtain ⟨s,hs,es⟩ := exists_mem_eq_sup _ he (fun e : Vector5 => e 3)
    obtain ⟨t,ht,et⟩ := exists_mem_eq_sup _ he (fun e : Vector5 => e 4)
    rw [wt,eu,wt,ev,degreeOf_eq_sup,es,degreeOf_eq_sup,et]
    exact ⟨(h u hu).1,(h v hv).2.1,(h s hs).2.2.1,(h t ht).2.2.2⟩
  rintro ⟨hx,hy,ha,hb⟩ e he
  exact ⟨le_trans (Nat.add_le_add_right (Nat.add_le_add_right (le_sup (f:=jetF slots) he) _) _) hx,
    le_trans (Nat.add_le_add_right (Nat.add_le_add_right (le_sup (f:=idxF slots) he) _) _) hy,
    lt_of_le_of_lt (Nat.add_le_add_right (monomial_le_degreeOf 3 he) _) ha,
    lt_of_le_of_lt (Nat.add_le_add_right (monomial_le_degreeOf 4 he) _) hb⟩
theorem mul_bin (p : PlaneLaw P F d) :
    F*Q ∈ bin (tray F A B d₀ w₀) i j ↔ Q ∈ bin (tray F A B d₀ w₀) (i+1) j := by
  by_cases h : Q = 0
  · simp [h]
  rw [mem_bin_weight (mul_ne_zero p.prime.ne_zero h),mem_bin_weight h,wt,wt,
    sup_weight_mul_field _ (jetF_add slots) p.prime.ne_zero h,
    sup_weight_mul_field _ (idxF_add slots) p.prime.ne_zero h,
    degreeOf_mul_eq p.prime.ne_zero h,degreeOf_mul_eq p.prime.ne_zero h]
  simp only [tray,planeX,planeA,planeB,wt,Nat.mul_succ]
  have hi := p.index
  unfold wt at hi
  omega
end Iris71.Geo.Radial.Quintic
end
end

/- QuinticSplit -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B d₀ w₀ i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
def fringe (q : Tray) (i j : ℕ) : System :=
  bin q i 0 ⊓ restrictSupport Ω {e | e 2 < j}
instance fringe_finite (q : Tray) (i j : ℕ) : Module.Finite Ω (fringe q i j) :=
  Submodule.finiteDimensional_of_le (show fringe q i j ≤ bin q i 0 from inf_le_left)
theorem low_degree (hn : Q ≠ 0) (h : Q ∈ fringe q i j) : degreeOf 2 Q < j := by
  rw [degreeOf_eq_sup]
  obtain ⟨u,hu,eu⟩ := exists_mem_eq_sup _ (support_nonempty.mpr hn) (fun e : Vector5 => e 2)
  rw [eu]
  exact (mem_restrictSupport_iff Ω).mp h.2 hu
theorem cut_disjoint (q : Tray) (i j : ℕ) (U : System) :
    fringe q i j ⊓ times (MvPolynomial.X 2 ^ j) U = ⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨h,Q,hQ,rfl⟩
  by_cases hn : MvPolynomial.X 2 ^ j * Q = 0
  · exact hn
  have he := low_degree hn h
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    degreeOf_pow_eq _ _ _ (X_ne_zero _), degreeOf_X,ite_eq_left rfl,mul_one] at he
  omega
theorem allowed_step :
    allowed q i 0 (e + Finsupp.single 2 j) ↔ allowed q i j e := by
  simp [allowed]
  omega
theorem mono_bin (h : allowed q i j e) (c : Ω) : monomial e c ∈ bin q i j := by
  intro d hd
  have := support_monomial_subset hd
  rwa [mem_singleton.mp this]
theorem split_jet (q : Tray) (i j : ℕ) :
    fringe q i j ⊔ times (MvPolynomial.X 2 ^ j) (bin q i j) = bin q i 0 := by
  apply le_antisymm
  · refine sup_le inf_le_left ?_
    rintro _ ⟨Q,hQ,rfl⟩
    rw [LinearMap.mulLeft_apply,as_sum Q,Finset.mul_sum]
    apply Submodule.sum_mem
    intro e he
    rw [mul_comm,← monomial_add_single]
    exact mono_bin (allowed_step.mpr (mem_bin.mp hQ e he)) _
  intro Q hQ
  rw [as_sum Q]
  apply Submodule.sum_mem
  intro e he
  have ha := mem_bin.mp hQ e he
  by_cases hl : e 2 < j
  · refine Submodule.mem_sup_left ⟨mono_bin ha _,(mem_restrictSupport_iff Ω).mpr ?_⟩
    intro d hd
    rwa [mem_singleton.mp (support_monomial_subset hd)]
  apply Submodule.mem_sup_right
  let e' := e - Finsupp.single 2 j
  have hd : e' + Finsupp.single 2 j = e := tsub_add_cancel_of_le
    (Finsupp.single_le_iff.mpr (le_of_not_gt hl))
  have h' : allowed q i j e' := allowed_step.mp (by rwa [hd])
  refine ⟨_,mono_bin h' (Q.coeff e),?_⟩
  rw [LinearMap.mulLeft_apply,mul_comm,← monomial_add_single,hd]
end Iris71.Geo.Radial.Quintic
end
end

/- QuinticRank -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B d₀ w₀ i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
theorem success_le (p : PlaneLaw P F d) (hu : U ≤ bin (tray F A B d₀ w₀) 0 0) (i : ℕ) :
    successive U F i ≤ bin (tray F A B d₀ w₀) i 0 := by
  induction i with
  | zero => rwa [success_zero]
  | succ i ih => exact fun _ h => (mul_bin p).mp (ih (success_step.mp h))
end Iris71.Geo.Radial.Quintic
end
end

/- IrisRadialMass -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable {P : Ideal R} {d w A B i j n : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
def ShelfBox (q : Tray) (i j : ℕ) :=
  Shelf (q.capD+1-q.x*i-j) (q.capW+1-q.y*i-2*j) × Fin (q.A-q.a*i) × Fin (q.B-q.b*i)
instance (q : Tray) (i j : ℕ) : Fintype (ShelfBox q i j) := by
  unfold ShelfBox; infer_instance
def toShelf (q : Tray) (i j : ℕ) (e : ↥({e | allowed q i j e} : Set Vector5)) : ShelfBox q i j := by
  have h : allowed q i j e.val := e.property
  unfold allowed at h
  refine ⟨⟨⟨e.val 2,by omega⟩,⟨e.val 1,by dsimp only;omega⟩,⟨e.val 0,by dsimp only;omega⟩⟩,
    ⟨e.val 3,?_⟩,⟨e.val 4,?_⟩⟩
  · omega
  omega
def ofShelf (q : Tray) (i j : ℕ) (z : ShelfBox q i j) : ↥({e | allowed q i j e} : Set Vector5) := by
  rcases z with ⟨⟨⟨w,hw⟩,⟨v,hv⟩,⟨u,hu⟩⟩,⟨a,ha⟩,⟨b,hb⟩⟩
  refine ⟨Finsupp.equivFunOnFinite.symm ![u,v,w,a,b],?_⟩
  change u+v+w+q.x*i+j ≤ q.capD ∧ v+2*w+q.y*i+2*j ≤ q.capW ∧
    a+q.a*i < q.A ∧ b+q.b*i < q.B
  dsimp only at hv hu
  omega
def shelfEquiv (q : Tray) (i j : ℕ) :
    ↥({e | allowed q i j e} : Set Vector5) ≃ ShelfBox q i j where
  toFun := toShelf q i j
  invFun := ofShelf q i j
  left_inv := by
    intro e
    apply Subtype.ext
    ext k
    fin_cases k <;> rfl
  right_inv := by
    rintro ⟨⟨⟨w,hw⟩,⟨v,hv⟩,⟨u,hu⟩⟩,⟨a,ha⟩,⟨b,hb⟩⟩
    rfl
theorem bin_six (q : Tray) (i j : ℕ) :
    6*finrank Ω (bin q i j) = jets6 (q.capD+1-q.x*i-j) (q.capW+1-q.y*i-2*j) * (q.A-q.a*i)*(q.B-q.b*i) := by
  let := Fintype.ofEquiv _ (shelfEquiv q i j).symm
  rw [bin,finrank_eq_card_basis (basisRestrictSupport Ω _),
    Fintype.card_congr (shelfEquiv q i j)]
  unfold ShelfBox
  rw [Fintype.card_prod,shelf_card,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,jets6_formula]
  ring
end Iris71.Geo.Radial.Quintic
end
end

section
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Module
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω

lemma take_left (S T U : System) (hd : S ⊓ T = ⊥) (hu : U ≤ S ⊔ T) :
    ∃ Q : U →ₗ[Ω] R, ∀ v, Q v ∈ S ∧ (v:R) - Q v ∈ T := by
  have pick (v : U) : ∃ q : R, q ∈ S ∧ (v:R) - q ∈ T := by
    obtain ⟨q,hq,r,hr,he⟩ := Submodule.mem_sup.mp (hu v.property)
    exact ⟨q,hq,by rw [←he,add_sub_cancel_left];exact hr⟩
  choose q hq hr using pick
  have unique (v : U) (r : R) (h : r ∈ S) (h' : (v:R)-r ∈ T) : q v = r := by
    have hm : q v-r ∈ S ⊓ T :=
      ⟨S.sub_mem (hq v) h,by have ha := T.sub_mem h' (hr v); rw [sub_sub_sub_cancel_left] at ha; exact ha⟩
    rw [hd,Submodule.mem_bot] at hm
    exact sub_eq_zero.mp hm
  have add (x y : U) : q (x+y) = q x+q y := by
    apply unique _ _ (S.add_mem (hq x) (hq y))
    rw [Submodule.coe_add,add_sub_add_comm]
    exact T.add_mem (hr x) (hr y)
  have smul (c : Ω) (x : U) : q (c • x) = c • q x := by
    apply unique _ _ (S.smul_mem c (hq x))
    rw [Submodule.coe_smul_of_tower,←smul_sub]
    exact T.smul_mem c (hr x)
  exact ⟨⟨⟨q,add⟩,smul⟩,fun v => ⟨hq v,hr v⟩⟩

variable {F : R} {H : Flow.Raw} {G : Root F} [Fact (Irreducible (plane F))]
variable {L T den num : V₃} {a b d w A B k i : ℕ}

theorem Data.project_kernel (g : Data F H G a b L T den num)
    (law : Law F (jetH H) (topH H) (botH H) G)
    {Q : R} (hq : Dims Q d w A B) (hk : degreeOf 2 Q ≤ k)
    (hz : project L T (min w (d+k)) Q = 0) : F ∣ Q := by
  have hp := project_eq (j:=0) (δ:=k) hq (by simpa using hk) g.lead g.root
  simp only [clearing,Nat.add_zero,hz,Polynomial.map_zero] at hp
  have hl : inject F L ≠ 0 := inject_ne g.lead
  have hc := (map_ne_zero_iff Polynomial.C Polynomial.C_injective).mpr
    (pow_ne_zero (min w (d+k)) hl)
  have he := (mul_eq_zero.mp hp.symm).resolve_left hc
  have eq := congrArg (fun f : Polynomial (Root F) =>
    f.comp (Polynomial.C (inject F L^2)*Polynomial.X)) he
  have hm : Polynomial.C ((inject F L^2)⁻¹) *
      (Polynomial.C (inject F L^2)*Polynomial.X) = Polynomial.X := by
    rw [←mul_assoc,←map_mul,inv_mul_cancel₀ (pow_ne_zero _ hl),map_one,one_mul]
  simp only [Polynomial.comp_assoc,Polynomial.mul_comp,Polynomial.C_comp,Polynomial.X_comp,
    hm,Polynomial.comp_X,Polynomial.zero_comp] at eq
  exact vertical_dvd law.prime law.free law.balance.positive eq

lemma vertical_sub {v q : R} {V : System} (law : Law F (jetH H) (topH H) (botH H) G)
    (h : v-q ∈ times F V) : vertical F v = vertical F q := by
  obtain ⟨r,_,hr⟩ := h
  change F*r = v-q at hr
  have hzero : residue F F = 0 := AdjoinRoot.mk_eq_zero.mpr (dvd_refl _)
  rw [←sub_eq_zero,←map_sub,←hr,map_mul,vertical_free _ law.free,hzero,map_zero,zero_mul]

end Iris71.Geo.Radial.Quintic
end
end

section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Module
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
variable {F : R} {H : Flow.Raw} {G : Root F} [Fact (Irreducible (plane F))]
variable {L T den num : V₃} {a b d w A B k i j n d₀ w₀ : ℕ}
variable {U : System} {P : Ideal R}

theorem Data.kernel_bound (g : Data F H G a b L T den num)
    (law : Law F (jetH H) (topH H) (botH H) G)
    (S : System) [Module.Finite Ω S] [Module.Finite Ω (successive U F (i+1))]
    (hs : S ≤ successive U F i)
    (Q : S →ₗ[Ω] R) (hq : ∀ v, Dims (Q v) d w A B) (hk : ∀ v, degreeOf 2 (Q v) ≤ k)
    (he : ∀ v : S, vertical F (v:R) = vertical F (Q v)) :
    let φ := (project L T (min w (d+k))).comp Q
    finrank Ω S ≤ finrank Ω (successive U F (i+1)) + finrank Ω (LinearMap.range φ) := by
  let φ := (project L T (min w (d+k))).comp Q
  have hc : (LinearMap.ker φ).map S.subtype ≤ times F (successive U F (i+1)) := by
    rintro _ ⟨v,hv,rfl⟩
    have hz := g.project_kernel law (hq v) (hk v) (show φ v = 0 from hv)
    have hv₀ : vertical F (v:R) = 0 := by
      obtain ⟨r,hr⟩ := hz
      have hf : residue F F = 0 := AdjoinRoot.mk_eq_zero.mpr (dvd_refl _)
      rw [he,hr,map_mul,vertical_free _ law.free,hf,map_zero,zero_mul]
    obtain ⟨q,hq'⟩ := vertical_dvd law.prime law.free law.balance.positive hv₀
    exact ⟨q,success_step.mpr (by rw [←hq'];exact hs v.property),hq'.symm⟩
  have hu := Submodule.finrank_mono hc
  rw [rank_times law.prime.ne_zero,←(Submodule.equivMapOfInjective S.subtype
    S.subtype_injective (LinearMap.ker φ)).finrank_eq] at hu
  change _ ≤ _ + finrank Ω (LinearMap.range φ)
  rw [←φ.finrank_range_add_finrank_ker,add_comm]
  exact Nat.add_le_add_right hu _

theorem step_bound (law : Law F (jetH H) (topH H) (botH H) G) (l : PlaneLaw P F d)
    (hu : U ≤ bin (tray F A B d₀ w₀) 0 0) (i j : ℕ) (M : ℚ)
    (hcost : ∀ (S : System) [Module.Finite Ω S], S ≤ successive U F i →
      ∀ Q : S →ₗ[Ω] R, (∀ v, Q v ∈ fringe (tray F A B d₀ w₀) i j) →
      (∀ v : S, vertical F (v:R) = vertical F (Q v)) →
      (finrank Ω S:ℚ) ≤ finrank Ω (successive U F (i+1)) + M) :
    let q := tray F A B d₀ w₀
    (finrank Ω (successive U F i):ℚ) - finrank Ω (successive U F (i+1)) ≤
      (finrank Ω (bin q i j):ℚ) - finrank Ω (bin q (i+1) j) + M := by
  let q := tray F A B d₀ w₀
  let V := times (MvPolynomial.X 2 ^ j) (bin q (i+1) j)
  let T := fringe q i j ⊔ times F V
  let B₀ := bin q i 0
  have hi := success_le l hu i
  have hu₀ := Submodule.finiteDimensional_of_le hi
  have hu₁ := Submodule.finiteDimensional_of_le (success_le l hu (i+1))
  have h₀ : times F V ≤ times (MvPolynomial.X 2 ^ j) (bin q i j) := by
    rintro _ ⟨_,⟨Q,hQ,rfl⟩,rfl⟩
    exact ⟨F*Q,(mul_bin l).mpr hQ,mul_left_comm ..⟩
  have h₁ : T ⊔ successive U F i ≤ B₀ := sup_le
    ((sup_le_sup_left h₀ _).trans_eq (split_jet q i j)) hi
  have h₂ := Submodule.finrank_mono h₁
  have h₄ := Submodule.finrank_sup_add_finrank_inf_eq T (successive U F i)
  have h₅ := Submodule.finrank_sup_add_finrank_inf_eq (fringe q i j) (times F V)
  have h₆ := Submodule.finrank_sup_add_finrank_inf_eq (fringe q i j)
    (times (MvPolynomial.X 2 ^ j) (bin q i j))
  have h₇ := le_antisymm ((inf_le_inf_left (fringe q i j) h₀).trans_eq
    (cut_disjoint _ _ _ _)) bot_le
  let S := T ⊓ successive U F i
  obtain ⟨Q,hQ⟩ := take_left _ _ S h₇ inf_le_left
  have h₃ := hcost S inf_le_right Q (fun v => (hQ v).1) (fun v => vertical_sub law (hQ v).2)
  rw [h₇,finrank_bot,add_zero,rank_times law.prime.ne_zero] at h₅
  have hw : (MvPolynomial.X 2 : R)^j ≠ 0 := pow_ne_zero _ (X_ne_zero _)
  rw [cut_disjoint,finrank_bot,add_zero,split_jet,rank_times hw] at h₆
  dsimp only [V] at h₅
  rw [rank_times hw] at h₅
  have hdim : finrank Ω (successive U F i) + finrank Ω (bin q (i+1) j) ≤
      finrank Ω S + finrank Ω (bin q i j) := by
    dsimp only [S,T,B₀,V,q] at *
    omega
  have hr := Nat.cast_le (α:=ℚ) |>.mpr hdim
  simp only [Nat.cast_add] at hr
  change (finrank Ω (successive U F i):ℚ) - finrank Ω (successive U F (i+1)) ≤
      (finrank Ω (bin q i j):ℚ) - finrank Ω (bin q (i+1) j) + M
  linarith only [hr,h₃]

end Iris71.Geo.Radial.Quintic
end
end

section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω

def Tray.depth (q : Tray) (i : ℕ) := q.capD - q.x*i
def Tray.room (q : Tray) (i : ℕ) := q.capW - q.y*i
def Tray.left (q : Tray) (i : ℕ) := q.A - q.a*i - 1
def Tray.right (q : Tray) (i : ℕ) := q.B - q.b*i - 1
def Tray.sizes (q : Tray) (i k j : ℕ) :=
  dims (q.depth i) (q.room i) (q.left i) (q.right i) q.a q.b k j
def strip (q : Tray) (i j : ℕ) : ℚ := (finrank Ω (bin q i j):ℚ) - finrank Ω (bin q (i+1) j)

/-- The numerical tests use only the tag and jet dimensions, the two lower
bounds on the tag orders, the common tangent weight and the point price. -/
structure Row (q : Tray) (i τ t c n p M : ℕ) (μ : ℚ) where
  k : ℕ
  m : ℕ → ℕ
  u : ℕ → ℚ
  s : ℕ → ℚ
  hd : k ≤ q.depth i
  hw : 2*k ≤ q.room i
  hx : ∀ j ≤ k, (j.factorial : Ω) ≠ 0
  ht : ∀ j ≤ k, t*i+c*j+τ*(m j-1) < n
  ha : ∀ j ≤ k, q.sizes i k j 1 < p
  hm : ∀ j ≤ k, 0 < m j
  hu : ∀ j ≤ k, 0 ≤ u j
  hl : ∀ j ≤ k, u j < 1
  hs : ∀ j ≤ k, μ*((1-(s j)^2)*(q.sizes i k j 0)) ≤ u j*m j
  cut : ∀ j ≤ k, let r := q.sizes i k j;
    JetVolume7111.Enhanced (r 0) ↑(r 1+p*r 2) (m j) (s j) (cost (u j)) M (u j)

variable {F : R} {H : Flow.Raw} {G : Root F} [Fact (Irreducible (plane F))]
variable {L T den num : V₃} {d A B i τ t c n p M d₀ w₀ k : ℕ}
variable {μ : ℚ} {q : Tray} {U : System} {P : Ideal R}
variable {Δ : Finset K} {Z₅ : K → Fin 5 → Ω} {Y₂ : K → Fin 2 → Ω}

def Row.pay (r : Row q i τ t c n p M μ) :=
  charge (q.depth i) (q.room i) (q.left i) (q.right i) q.a q.b r.k p r.s

lemma fringe_size {v : R} (hv : v ∈ fringe q i (k+1)) :
    Dims v (q.depth i) (q.room i) (q.left i) (q.right i) ∧ degreeOf 2 v ≤ k := by
  constructor
  · intro e he
    obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_bin.mp hv.1 e he
    unfold Tray.depth Tray.room Tray.left Tray.right
    omega
  rw [degreeOf_le_iff]
  intro e he
  exact Nat.le_of_lt_succ ((mem_restrictSupport_iff Ω).mp hv.2 he)

theorem Data.step (g : Data F H G (planeA F) (planeB F) L T den num)
    (law : Law F (jetH H) (topH H) (botH H) G) (l : PlaneLaw P F d)
    (reg : ∀ z ∈ Δ, Regular F (jetH H) (botH H) (Z₅ z))
    (tag : ∀ z ∈ Δ, aeval (Z₅ z) (pderiv 3 F) ≠ 0)
    (ht : t ≤ c) (hc : c ≤ τ) (he : ∀ z ∈ Δ, Z₅ z 4 = Z₅ z 3^p)
    (hy : ∀ z ∈ Δ, Y₂ z = ![Z₅ z 3,Z₅ z 0]) (hi : Set.InjOn Y₂ (Δ:Set K))
    (hprice : PointPrice Y₂ Δ μ) (hμ : 0 ≤ μ)
    (hU : U ≤ bin (tray F A B d₀ w₀) 0 0)
    (hon : ∀ v ∈ U, ∀ z ∈ Δ, WOrd (jetWeights τ t c) (Z₅ z) v n)
    (r : Row (tray F A B d₀ w₀) i τ t c n p Δ.card μ) :
    (finrank Ω (successive U F i):ℚ) - finrank Ω (successive U F (i+1)) ≤
      strip (tray F A B d₀ w₀) i (r.k+1) + r.pay := by
  have hfin := Submodule.finiteDimensional_of_le (success_le l hU (i+1))
  refine step_bound law l hU i (r.k+1) r.pay ?_
  intro S inst hs Q hq hv
  have hd := fun v => (fringe_size (hq v)).1
  have hk := fun v => (fringe_size (hq v)).2
  have hproj := g.slice law reg tag ht hc r.ht r.hd r.hw r.hx Q hd hk
    (fun v => ⟨(v:R),hv v,hon _ (hs v.property)⟩) r.ha he hy hi hprice hμ r.hm r.hu r.hl r.hs r.cut
  have hker := Nat.cast_le (α:=ℚ) |>.mpr (g.kernel_bound law S hs Q hd hk hv)
  rw [Nat.cast_add] at hker
  exact hker.trans (add_le_add (le_refl _) hproj)

lemma empty_step (law : Law F (jetH H) (topH H) (botH H) G) (l : PlaneLaw P F d)
    (hU : U ≤ bin (tray F A B d₀ w₀) 0 0) (i : ℕ) :
    (finrank Ω (successive U F i):ℚ) - finrank Ω (successive U F (i+1)) ≤
      strip (tray F A B d₀ w₀) i 0 := by
  have hfin := Submodule.finiteDimensional_of_le (success_le l hU (i+1))
  rw [←add_zero (strip _ _ _)]
  refine step_bound law l hU i 0 0 ?_
  intro S inst hs Q hq hv
  have hsub : S ≤ times F (successive U F (i+1)) := by
    intro f hf
    let v : S := ⟨f,hf⟩
    have h₀ : Q v = 0 := by
      by_contra hn
      exact Nat.not_lt_zero _ (low_degree hn (hq v))
    have hh : vertical F f = 0 := (hv v).trans (by rw [h₀,map_zero])
    obtain ⟨u,hu⟩ := vertical_dvd law.prime law.free law.balance.positive hh
    exact ⟨u,success_step.mpr (by rw [←hu];exact hs hf),hu.symm⟩
  have h := Submodule.finrank_mono hsub
  rw [rank_times law.prime.ne_zero] at h
  rw [add_zero]
  exact_mod_cast h

end Iris71.Geo.Radial.Quintic
end
end

section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Module Finset
open scoped Classical

theorem bin_anti {i j k l : ℕ} (q : Tray) (hi : i ≤ k) (hj : j ≤ l) : bin q k l ≤ bin q i j := by
  intro Q hQ
  refine mem_bin.mpr ?_
  intro e he
  obtain ⟨hx,hy,ha,hb⟩ := mem_bin.mp hQ _ he
  have hx' := Nat.mul_le_mul_left q.x hi
  have hy' := Nat.mul_le_mul_left q.y hi
  have ha' := Nat.mul_le_mul_left q.a hi
  have hb' := Nat.mul_le_mul_left q.b hi
  unfold allowed
  omega

lemma strip_nn (q : Tray) (i j : ℕ) : 0 ≤ strip q i j :=
  sub_nonneg.mpr (Nat.cast_le.mpr (Submodule.finrank_mono (bin_anti q (Nat.le_succ i) le_rfl)))

lemma bin_empty {q : Tray} {i j : ℕ}
    (h : q.capD < q.x*i+j ∨ q.capW < q.y*i+2*j ∨ q.A ≤ q.a*i ∨ q.B ≤ q.b*i) :
    bin q i j = ⊥ := by
  refine le_bot_iff.mp ?_
  intro f hf
  rw [Submodule.mem_bot]
  by_contra hn
  obtain ⟨e,he⟩ := support_nonempty.mpr hn
  obtain ⟨h₀,h₁,h₂,h₃⟩ := mem_bin.mp hf e he
  omega

def limit (q : Tray) (i : ℕ) := min (q.depth i) (q.room i / 2)

lemma strip_end (q : Tray) (i k : ℕ) (h : limit q i ≤ k) : strip q i (k+1) = 0 := by
  have he : bin q i (k+1) = ⊥ := by
    apply bin_empty
    unfold limit Tray.depth Tray.room at h
    omega
  have he' := le_bot_iff.mp ((bin_anti q (Nat.le_succ i) (le_refl (k+1))).trans_eq he)
  rw [strip,he,he',sub_self]

def pulse (a b n j : ℕ) (x : ℚ) : ℚ :=
  if a+b*j ≤ n ∧ n < a+b*(j+1) then x else 0

lemma pulse_nn {x : ℚ} (hx : 0 ≤ x) (a b n j : ℕ) : 0 ≤ pulse a b n j x := by
  unfold pulse
  split <;> first | assumption | exact le_rfl

lemma pulse_sum {x : ℚ} (hx : 0 ≤ x) (a b N j : ℕ) :
    (∑ n ∈ range N, pulse a b n j x) ≤ b*x := by
  unfold pulse
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) hx
  have h := card_le_card (show (range N).filter (fun n => a+b*j ≤ n ∧ n < a+b*(j+1)) ⊆
      Ico (a+b*j) (a+b*(j+1)) from fun n hn => mem_Ico.mpr (mem_filter.mp hn).2)
  rw [Nat.card_Ico] at h
  rw [Nat.mul_succ] at h ⊢
  omega

def course (a b N n : ℕ) (x : ℕ → ℚ) : ℚ := ∑ j ∈ range N, pulse a b n j (x j)

lemma course_nn {N : ℕ} {x : ℕ → ℚ} (hx : ∀ j < N, 0 ≤ x j) (a b n : ℕ) :
    0 ≤ course a b N n x :=
  sum_nonneg fun j hj => pulse_nn (hx j (mem_range.mp hj)) _ _ _ _

lemma course_sum {N : ℕ} {x : ℕ → ℚ} (hx : ∀ j < N, 0 ≤ x j) (a b H : ℕ) :
    (∑ n ∈ range H, course a b N n x) ≤ b * ∑ j ∈ range N, x j := by
  unfold course
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun j hj => pulse_sum (hx j (mem_range.mp hj)) a b H j

lemma course_le {a b n j N : ℕ} {x : ℕ → ℚ} (hx : ∀ j < N, 0 ≤ x j)
    (hj : j < N) (hl : a+b*j ≤ n) (hu : n < a+b*(j+1)) : x j ≤ course a b N n x := by
  have hh := single_le_sum (f:=fun t => pulse a b n t (x t))
    (fun t ht => pulse_nn (hx t (mem_range.mp ht)) _ _ _ _) (mem_range.mpr hj)
  exact le_trans (by simp [pulse,hl,hu]) hh

def upfront (q : Tray) (i a c n : ℕ) :=
  pulse 0 a n 0 (strip q i 0) + course a c (limit q i) n (fun j => strip q i (j+1))

lemma early {q : Tray} {i a c n : ℕ} (h : n < a) :
    strip q i 0 ≤ upfront q i a c n := by
  unfold upfront
  have h₁ := course_nn (N:=limit q i) (x:=fun j => strip q i (j+1))
    (fun _ _ => strip_nn _ _ _) a c n
  exact le_add_of_le_of_nonneg (by simp [pulse,h]) h₁

lemma late {q : Tray} {i a c n : ℕ} (hc : 0 < c) (h : a ≤ n) :
    strip q i (min (limit q i) ((n-a)/c)+1) ≤ upfront q i a c n := by
  unfold upfront
  refine le_add_of_nonneg_of_le (pulse_nn (strip_nn ..) ..) ?_
  by_cases h₀ : limit q i ≤ (n-a)/c
  · rw [min_eq_left h₀,strip_end q i _ le_rfl]
    exact course_nn (fun _ _ => strip_nn _ _ _) _ _ _
  rw [min_eq_right (le_of_not_ge h₀)]
  refine course_le (fun _ _ => strip_nn _ _ _) (lt_of_not_ge h₀) ?_ ?_
  · have := Nat.mul_div_le (n-a) c
    omega
  have ha := Nat.mod_add_div (n-a) c
  have hb := Nat.mod_lt (n-a) hc
  rw [Nat.mul_succ]
  omega

end Iris71.Geo.Radial.Quintic
end
end

section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω

def start (i τ t cut : ℕ) := t*i + τ*cut

def residual (q : Tray) (i τ t c cut R₀ n : ℕ) (B : ℕ → ℕ → ℚ) :=
  ∑ j ∈ range (limit q i+1), course (start i τ t cut+c*j) τ R₀ n (B j)

structure Pricing (q : Tray) (i τ t c cut p M R₀ : ℕ) (μ : ℚ) (B : ℕ → ℕ → ℚ) : Prop where
  nonneg : ∀ j ≤ limit q i, ∀ m < R₀, 0 ≤ B j m
  rows : ∀ n, start i τ t cut ≤ n → ∃ r : Row q i τ t c (n+1) p M μ,
    r.k = min (limit q i) ((n-start i τ t cut)/c) ∧ r.pay ≤ residual q i τ t c cut R₀ n B

variable {F : R} {H : Flow.Raw} {G : Root F} [Fact (Irreducible (plane F))]
variable {L T den num : V₃} {d A B i τ t c n p M d₀ w₀ k cut R₀ I₀ : ℕ}
variable {μ : ℚ} {q : Tray} {U : System} {P : Ideal R}
variable {Δ : Finset K} {Z₅ : K → Fin 5 → Ω} {Y₂ : K → Fin 2 → Ω}

def amount (q : Tray) (i τ t c cut R₀ n : ℕ) (B : ℕ → ℕ → ℚ) :=
  upfront q i (start i τ t cut) c n + residual q i τ t c cut R₀ n B

theorem Data.level (g : Data F H G (planeA F) (planeB F) L T den num)
    (law : Law F (jetH H) (topH H) (botH H) G) (l : PlaneLaw P F d)
    (reg : ∀ z ∈ Δ, Regular F (jetH H) (botH H) (Z₅ z))
    (tag : ∀ z ∈ Δ, aeval (Z₅ z) (pderiv 3 F) ≠ 0)
    (hc₀ : 0 < c) (ht : t ≤ c) (hc : c ≤ τ) (he : ∀ z ∈ Δ, Z₅ z 4 = Z₅ z 3^p)
    (hy : ∀ z ∈ Δ, Y₂ z = ![Z₅ z 3,Z₅ z 0]) (hi : Set.InjOn Y₂ (Δ:Set K))
    (hprice : PointPrice Y₂ Δ μ) (hμ : 0 ≤ μ)
    (hU : U ≤ bin (tray F A B d₀ w₀) 0 0)
    (hon : ∀ v ∈ U, ∀ z ∈ Δ, WOrd (jetWeights τ t c) (Z₅ z) v (n+1))
    (hend : bin (tray F A B d₀ w₀) I₀ 0 = ⊥)
    (b : ℕ → ℕ → ℕ → ℚ)
    (hpay : ∀ i < I₀, Pricing (tray F A B d₀ w₀) i τ t c cut p Δ.card R₀ μ (b i)) :
    (finrank Ω U:ℚ) ≤ ∑ i ∈ range I₀, amount (tray F A B d₀ w₀) i τ t c cut R₀ n (b i) := by
  have hs := le_bot_iff.mp ((success_le l hU I₀).trans_eq hend)
  let rank := fun i => (finrank Ω (successive U F i):ℚ)
  have ht₀ : (finrank Ω U:ℚ) = ∑ i ∈ range I₀, (rank i - rank (i+1)) := by
    rw [sum_range_sub']
    unfold rank
    rw [success_zero,hs,finrank_bot,Nat.cast_zero,sub_zero]
  rw [ht₀]
  apply sum_le_sum
  intro i hi'
  have pr := hpay i (mem_range.mp hi')
  unfold amount
  by_cases h : n < start i τ t cut
  · refine (empty_step law l hU i).trans (le_add_of_le_of_nonneg (early h) ?_)
    exact sum_nonneg fun j hj =>
      course_nn (pr.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _
  obtain ⟨r,hk',hr⟩ := pr.rows n (le_of_not_gt h)
  refine (g.step law l reg tag ht hc he hy hi hprice hμ hU hon r).trans (add_le_add ?_ hr)
  rw [hk']
  exact late hc₀ (le_of_not_gt h)

end Iris71.Geo.Radial.Quintic
end
end

section
set_option maxHeartbeats 2700000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω

def rankBox (q : Tray) (i j : ℕ) := (finrank Ω (bin q i j):ℚ)

def volume (q : Tray) (i R₀ : ℕ) (b : ℕ → ℕ → ℚ) :=
  ∑ j ∈ range (limit q i+1), ∑ m ∈ range R₀, b j m

lemma amount_sum {q : Tray} {i τ t c cut p M R₀ : ℕ} {μ : ℚ} {b : ℕ → ℕ → ℚ}
    (pr : Pricing q i τ t c cut p M R₀ μ b) (H₀ : ℕ) :
    (∑ n ∈ range H₀, amount q i τ t c cut R₀ n b) ≤
      (start i τ t cut:ℚ) * strip q i 0 +
      c * (∑ j ∈ range (limit q 0), strip q i (j+1)) + τ * volume q i R₀ b := by
  have hlim : limit q i ≤ limit q 0 := by unfold limit Tray.depth Tray.room; omega
  unfold amount upfront residual volume
  rw [sum_add_distrib,sum_add_distrib]
  refine add_le_add (add_le_add (pulse_sum (strip_nn ..) ..) ?_) ?_
  · refine (course_sum (x:=fun j => strip q i (j+1)) (N:=limit q i)
      (fun _ _ => strip_nn ..) _ _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (range_mono hlim) (fun _ _ _ => strip_nn ..)) (Nat.cast_nonneg _)
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun j hj =>
    course_sum (pr.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _

lemma tail_sum (q : Tray) (I₀ j : ℕ) :
    ∑ i ∈ range I₀, strip q i j ≤ rankBox q 0 j := by
  change (∑ i ∈ range I₀, (rankBox q i j - rankBox q (i+1) j)) ≤ _
  rw [sum_range_sub']
  exact sub_le_self _ (Nat.cast_nonneg _)

lemma weighted_tail (q : Tray) (I₀ : ℕ) :
    ∑ i ∈ range I₀, (i:ℚ) * strip q i 0 ≤ ∑ i ∈ range I₀, rankBox q (i+1) 0 := by
  let f := fun i => rankBox q i 0
  have h : ∑ i ∈ range I₀, (i:ℚ) * strip q i 0 =
      ∑ i ∈ range I₀, ((i:ℚ)*f i-((i+1:ℕ):ℚ)*f (i+1)+f (i+1)) := by
    apply sum_congr rfl
    intro i _
    change (i:ℚ)*(f i-f (i+1)) = _
    push_cast
    ring
  rw [h,sum_add_distrib,sum_range_sub' (fun i => (i:ℚ)*f i),Nat.cast_zero,zero_mul]
  exact add_le_of_nonpos_left (sub_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))

def bill (q : Tray) (τ t c cut I₀ R₀ : ℕ) (b : ℕ → ℕ → ℕ → ℚ) :=
  t * (∑ i ∈ range I₀, rankBox q (i+1) 0) + (τ:ℚ)*cut*rankBox q 0 0 +
  c * (∑ j ∈ range (limit q 0),rankBox q 0 (j+1)) + τ * ∑ i ∈ range I₀, volume q i R₀ (b i)

lemma charges_sum {q : Tray} {τ t c cut p M I₀ R₀ : ℕ} {μ : ℚ} {b : ℕ → ℕ → ℕ → ℚ}
    (pr : ∀ i < I₀, Pricing q i τ t c cut p M R₀ μ (b i)) (H₀ : ℕ) :
    (∑ n ∈ range H₀, ∑ i ∈ range I₀, amount q i τ t c cut R₀ n (b i)) ≤
      bill q τ t c cut I₀ R₀ b := by
  rw [sum_comm]
  refine (sum_le_sum (fun i hi => amount_sum (pr i (mem_range.mp hi)) H₀)).trans ?_
  unfold bill start
  simp only [Nat.cast_add,Nat.cast_mul,add_mul,sum_add_distrib,mul_assoc,←mul_sum]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) le_rfl
  · exact mul_le_mul_of_nonneg_left (weighted_tail ..) (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (tail_sum ..) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  rw [sum_comm]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => tail_sum ..) (Nat.cast_nonneg _)

theorem total {F : R} {H : Flow.Raw} {G : Root F} [Fact (Irreducible (plane F))]
    {d A B τ t c p d₀ w₀ cut R₀ I₀ : ℕ} {μ : ℚ} {P : Ideal R}
    {Δ : Finset K} {Z₅ : K → Fin 5 → Ω} {Y₂ : K → Fin 2 → Ω}
    (law : Law F (jetH H) (topH H) (botH H) G) (l : PlaneLaw P F d) (graph : InGraph P F H)
    (hx : planeX F = 5) (hy : planeY F = 1)
    (reg : ∀ z ∈ Δ, Regular F (jetH H) (botH H) (Z₅ z))
    (tag : ∀ z ∈ Δ, aeval (Z₅ z) (pderiv 3 F) ≠ 0)
    (hc₀ : 0 < c) (ht : t ≤ c) (hc : c ≤ τ) (he : ∀ z ∈ Δ, Z₅ z 4 = Z₅ z 3^p)
    (hY : ∀ z ∈ Δ, Y₂ z = ![Z₅ z 3,Z₅ z 0]) (hi : Set.InjOn Y₂ (Δ:Set K))
    (hprice : PointPrice Y₂ Δ μ) (hμ : 0 ≤ μ)
    (U : ℕ → System) (hU : ∀ n, U n ≤ bin (tray F A B d₀ w₀) 0 0)
    (hon : ∀ n, ∀ v ∈ U n, ∀ z ∈ Δ, WOrd (jetWeights τ t c) (Z₅ z) v (n+1))
    (hend : bin (tray F A B d₀ w₀) I₀ 0 = ⊥)
    (b : ℕ → ℕ → ℕ → ℚ)
    (hpay : ∀ i < I₀, Pricing (tray F A B d₀ w₀) i τ t c cut p Δ.card R₀ μ (b i)) (H₀ : ℕ) :
    (∑ n ∈ range H₀, (finrank Ω (U n):ℚ)) ≤ bill (tray F A B d₀ w₀) τ t c cut I₀ R₀ b := by
  have h := graph.lift.fits law.free
  rw [hx,hy] at h
  obtain ⟨L,T,den,num,g⟩ := rational_graph law graph.proportional h
  refine le_trans (sum_le_sum ?_) (charges_sum hpay H₀)
  intro n _
  exact g.level law l reg tag hc₀ ht hc he hY hi hprice hμ (hU n) (hon n) hend b hpay
end Iris71.Geo.Radial.Quintic
end
end

-- Spliced from Harry0597 (65f503b22) Iris7112.lean lines 2417..3723
section
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1100000
set_option autoImplicit false

namespace Koala29.Vertical
open Polynomial
open scoped Polynomial Classical

variable {K : Type*} [Field K] {L T den : (Polynomial K)} {d w j : ℕ}

/-- Divide in one variable and use the exact top degree on the first factor. -/
private lemma tight_split {u v N : ℕ} {A B P : (Polynomial K)} (ha : A ≠ 0)
    (hc : IsCoprime A B) (hu : A.natDegree = u) (hv : B.natDegree ≤ v)
    (hm : u + v ≤ N) (hp : P.natDegree ≤ N) :
    ∃ U V : (Polynomial K), U.natDegree + u ≤ N ∧ V.natDegree + v ≤ N ∧ P = A*U+B*V := by
  obtain ⟨a,b,hab⟩ := hc
  let V := (P*b) % A
  let U := P*a + B * ((P*b)/A)
  have heq : P = A*U+B*V := by
    dsimp only [U,V]
    linear_combination -P * hab - B * (EuclideanDomain.mod_add_div (P*b) A)
  have hV : V.natDegree ≤ u := by
    rw [←hu]
    exact natDegree_le_natDegree (Polynomial.degree_mod_lt (P*b) ha).le
  refine ⟨U,V,?_,by omega,heq⟩
  by_cases hU : U = 0
  · rw [hU,natDegree_zero]; omega
  have hprod : (B*V).natDegree ≤ N :=
    natDegree_mul_le.trans ((Nat.add_le_add hv hV).trans (by omega))
  have hA : (A*U).natDegree ≤ N := by
    rw [show A*U = P - B*V by linear_combination -heq]
    exact natDegree_sub_le _ _ |>.trans (max_le hp hprod)
  rw [natDegree_mul ha hU,hu] at hA
  omega

private lemma projection_split (hl : L≠0) (ht : T≠0) (hc : IsCoprime L T)
    (hl4 : L.natDegree ≤ 4) (ht5 : T.natDegree ≤ 5)
    (hu : L.natDegree = 4 ∨ T.natDegree = 5) (hd : w+1+4 ≤ d)
    {P : (Polynomial K)} (hp : P.natDegree ≤ d+4*(w+1)) :
    ∃ U V : (Polynomial K), U.natDegree ≤ d+4*w ∧ V.natDegree ≤ d-1+4*w ∧ P = L*U+T*V := by
  rcases hu with h|h
  · obtain ⟨U,V,h₁,h₂,h₃⟩ := tight_split hl hc h ht5 (by omega) hp
    exact ⟨U,V,by omega,by omega,h₃⟩
  obtain ⟨V,U,h₁,h₂,h₃⟩ := tight_split ht hc.symm h hl4 (by omega) hp
  exact ⟨U,V,by omega,by omega,h₃.trans (add_comm ..)⟩

/-- The Y-polynomials at any fixed vertical level include the whole degree
interval. The statement permits applying a linear map before taking the span. -/
theorem projection_mem {V : Type*} [AddCommGroup V] [Module K V]
    (hl : L≠0) (ht : T≠0) (hc : IsCoprime L T)
    (hl4 : L.natDegree ≤ 4) (ht5 : T.natDegree ≤ 5)
    (hu : L.natDegree = 4 ∨ T.natDegree = 5) (hd : w+4 ≤ d)
    (q : (Polynomial K) →ₗ[K] V) (S : Submodule K V)
    (hgen : ∀ m n : ℕ, n ≤ w → m+n ≤ d → q (Polynomial.X^m*T^n*L^(w-n)) ∈ S)
    (P : (Polynomial K)) (hp : P.natDegree ≤ d+4*w) : q P ∈ S := by
  induction w generalizing d q P with
  | zero =>
    rw [P.as_sum_range_C_mul_X_pow]
    rw [map_sum]
    refine Submodule.sum_mem _ fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have hx : q (Polynomial.X^i) ∈ S := by simpa using hgen i 0 le_rfl (by omega)
    rw [C_mul',map_smul]
    exact S.smul_mem _ hx
  | succ w ih =>
    obtain ⟨U,V,hU,hV,rfl⟩ := projection_split hl ht hc hl4 ht5 hu hd hp
    rw [map_add]
    apply S.add_mem
    · apply ih (d:=d) (by omega) (q.comp (Algebra.lmul K (Polynomial K) L)) _ U hU
      intro m n hn hmn
      change q (L * (Polynomial.X^m*T^n*L^(w-n))) ∈ S
      have h := hgen m n (by omega) hmn
      rwa [show w+1-n=w-n+1 by omega,pow_succ,←mul_assoc,
        mul_comm _ L] at h
    · apply ih (d:=d-1) (by omega) (q.comp (Algebra.lmul K (Polynomial K) T)) _ V hV
      intro m n hn hmn
      change q (T * (Polynomial.X^m*T^n*L^(w-n))) ∈ S
      have h := hgen m (n+1) (by omega) (by omega)
      rw [show w+1-(n+1)=w-n by omega,pow_succ] at h
      convert h using 2
      ring

/-- At vertical level w we attain the entire degree bound. -/
theorem projection_span (hl : L ≠ 0) (ht : T ≠ 0) (hc : IsCoprime L T)
    (hl4 : L.natDegree ≤ 4) (ht5 : T.natDegree ≤ 5)
    (hu : L.natDegree = 4 ∨ T.natDegree = 5) (hd : w+4 ≤ d) :
    Submodule.span K {P : (Polynomial K) | ∃ m n : ℕ, n ≤ w ∧ m+n ≤ d ∧ P = Polynomial.X^m*T^n*L^(w-n)} =
      degreeLE K (↑(d+4*w) : WithBot ℕ) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨m,n,hn,hmn,rfl⟩
    apply mem_degreeLE.mpr
    apply natDegree_le_iff_degree_le.mp
    refine natDegree_mul_le.trans ?_
    have h₁ := natDegree_mul_le (p := (Polynomial.X:(Polynomial K))^m) (q := T^n)
    rw [natDegree_pow,natDegree_pow,natDegree_X,mul_one] at h₁
    rw [natDegree_pow]
    have h₂ := Nat.mul_le_mul_left n ht5
    have h₃ := Nat.mul_le_mul_left (w-n) hl4
    omega
  · intro P hp
    apply projection_mem hl ht hc hl4 ht5 hu hd (LinearMap.id : (Polynomial K) →ₗ[K] (Polynomial K)) _ _ P
    · exact natDegree_le_iff_degree_le.mpr (mem_degreeLE.mp hp)
    · exact fun m n hn hmn => Submodule.subset_span ⟨m,n,hn,hmn,rfl⟩

/-- Select exactly the desired number of original indices. -/
private lemma select_indices {ι V : Type*} [AddCommGroup V] [Module K V]
    (A : Finset ι) (f : ι → V) {n : ℕ}
    (hr : n ≤ Module.finrank K (Submodule.span K (Set.range fun z : A => f z.val))) :
    ∃ I : Finset ι, I.card = n ∧ I ⊆ A ∧ LinearIndependent K (fun z : I => f z.val) := by
  obtain ⟨κ,a,ha,he,hli⟩ := exists_linearIndependent' K (fun z : A => f z.val)
  letI : Finite κ := Finite.of_injective _ ha
  letI : Fintype κ := Fintype.ofFinite _
  rw [←he,finrank_span_eq_card hli] at hr
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card κ by simpa using hr)
  let g : Fin n ↪ ι :=
    ⟨fun i => (a (e i)).val,Subtype.val_injective.comp (ha.comp e.injective)⟩
  let I := Finset.univ.map g
  have hx : ∀ z : I, ∃ i : Fin n, g i = z.val := by
    intro z
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp z.property
    exact ⟨i,hi⟩
  choose b hb using hx
  have hinj : Function.Injective b := by
    intro i j hij
    exact Subtype.ext ((hb i).symm.trans ((congrArg g hij).trans (hb j)))
  refine ⟨I,by simp [I],?_,?_⟩
  · intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
    exact (a (e i)).property
  · have h := (hli.comp e e.injective).comp b hinj
    change LinearIndependent K (fun z : I => f (g (b z))) at h
    simpa only [hb] using h

theorem projection_independent (hl : L≠0) (ht : T≠0) (hc : IsCoprime L T)
    (hl4 : L.natDegree ≤ 4) (ht5 : T.natDegree ≤ 5)
    (hu : L.natDegree = 4 ∨ T.natDegree = 5) (hd : w+4 ≤ d)
    (hden : 3 ≤ den.natDegree) :
    ∃ I : Finset (ℕ × ℕ), I.card = min (3*j) (d+4*w+1) ∧
      (∀ z ∈ I, z.2 ≤ w ∧ z.1+z.2 ≤ d) ∧
      LinearIndependent K (fun z : I => Ideal.Quotient.mk (Ideal.span {den^j})
        (Polynomial.X^z.val.1*T^z.val.2*L^(w-z.val.2))) := by
  let n := min (3*j) (d+4*w+1)
  let J := Ideal.span ({den^j} : Set (Polynomial K))
  let q : (Polynomial K) →ₗ[K] ((Polynomial K) ⧸ J) := (Ideal.Quotient.mkₐ K J).toLinearMap
  let f := fun z : ℕ × ℕ => q (Polynomial.X^z.1*T^z.2*L^(w-z.2))
  let A := ((Finset.range (d+1)).product (Finset.range (w+1))).filter
    (fun z => z.1+z.2 ≤ d)
  have hA (z : ℕ × ℕ) : z ∈ A ↔ z.2 ≤ w ∧ z.1+z.2 ≤ d := by
    constructor
    · intro hz
      obtain ⟨hzl,hzg⟩ := Finset.mem_filter.mp hz
      have hzr := Finset.mem_range.mp (Finset.mem_product.mp hzl).2
      exact ⟨Nat.le_of_lt_succ hzr,hzg⟩
    · rintro ⟨ht,h⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩,h⟩
  let S := Submodule.span K (Set.range fun z : A => f z.val)
  have hgen : ∀ m t : ℕ, t ≤ w → m+t ≤ d → q (Polynomial.X^m*T^t*L^(w-t)) ∈ S := by
    intro m t ht hm
    exact Submodule.subset_span ⟨⟨(m,t),(hA _).mpr ⟨ht,hm⟩⟩,rfl⟩
  have hmem : ∀ p : degreeLT K n, q p.val ∈ S := by
    intro p
    apply projection_mem hl ht hc hl4 ht5 hu hd q S hgen
    by_cases hp : p.val = 0
    · rw [hp,natDegree_zero]; omega
    have hu := (natDegree_lt_iff_degree_lt hp).mpr (mem_degreeLT.mp p.property)
    unfold n at hu
    omega
  let φ : degreeLT K n →ₗ[K] S := (q.comp (degreeLT K n).subtype).codRestrict S hmem
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    apply Subtype.ext
    change P.val = 0
    by_contra hne
    have hv : Ideal.Quotient.mk J P.val = 0 := congrArg Subtype.val hP
    have hdvd : den^j ∣ P.val := Ideal.mem_span_singleton.mp
      ((Ideal.Quotient.eq_zero_iff_mem).mp hv)
    have he := natDegree_le_of_dvd hdvd hne
    rw [natDegree_pow] at he
    have hm := Nat.mul_le_mul_left j hden
    rw [Nat.mul_comm j 3] at hm
    have hp := (natDegree_lt_iff_degree_lt hne).mpr (mem_degreeLT.mp P.property)
    unfold n at hp
    omega
  haveI : FiniteDimensional K S := Module.Finite.span_of_finite K (Set.finite_range _)
  have hr := LinearMap.finrank_le_finrank_of_injective hinj
  rw [(degreeLTEquiv K n).finrank_eq, Module.finrank_pi_fintype] at hr
  have hn : n ≤ Module.finrank K S := by simpa using hr
  obtain ⟨I,hI,hsub,hind⟩ := select_indices A f hn
  exact ⟨I,hI,fun z hz => (hA z).mp (hsub hz),hind⟩

end Koala29.Vertical
end

section
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1200000
set_option Elab.async false
noncomputable section
namespace Koala29.Vertical

section
open Polynomial IsLocalization
open scoped nonZeroDivisors Polynomial

private theorem coprime_of_common_degree_zero {R K : Type*} [CommRing R] [IsDomain R]
    [NormalizedGCDMonoid R] [Field K] [Algebra R K] [IsFractionRing R K] {L T : (Polynomial R)}
    (hl : L ≠ 0) (hcop : ∀ D, D ∣ L → D ∣ T → D.natDegree = 0) :
    IsCoprime (L.map (algebraMap R K)) (T.map (algebraMap R K)) := by
  have inj := IsFractionRing.injective R K
  apply IsRelPrime.isCoprime
  intro p hp hq
  have hp₀ : p ≠ 0 := by
    intro hz
    rw [hz,zero_dvd_iff] at hp
    apply hl
    apply Polynomial.map_injective _ inj
    rw [Polynomial.map_zero]
    exact hp
  let q := integerNormalization R⁰ p
  obtain ⟨c,hc,(he : q.map _ = _)⟩ := integerNormalization_spec R⁰ p
  rw [Algebra.smul_def,Polynomial.algebraMap_apply] at he
  have hc₀ : algebraMap R K c ≠ 0 := by
    intro h
    exact nonZeroDivisors.ne_zero hc (inj (h.trans (map_zero _).symm))
  have hc₁ : IsUnit (C (algebraMap R K c)) := (isUnit_iff_ne_zero.mpr hc₀).map _
  have hd : q.primPart.map (algebraMap R K) ∣ p := by
    apply hc₁.dvd_mul_left.mp
    rw [← he]
    conv_rhs => rw [q.eq_C_content_mul_primPart,Polynomial.map_mul]
    exact dvd_mul_left _ _
  have hq₀ := hcop _ ((q.isPrimitive_primPart.dvd_iff_fraction_map_dvd_fraction_map K).mpr
      (hd.trans hp)) ((q.isPrimitive_primPart.dvd_iff_fraction_map_dvd_fraction_map K).mpr
      (hd.trans hq))
  rw [natDegree_primPart] at hq₀
  apply Polynomial.isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart (R:=R) hp₀
  change IsUnit q.primPart
  rw [eq_C_of_natDegree_eq_zero hq₀]
  exact isUnit_primPart_C _
end

open MvPolynomial
private def seedSum {Ω : Type*} [Field Ω] {A B : ℕ} (f : Fin A → Fin B → Ω) :
    MvPolynomial (Fin 2) Ω :=
  ∑ a, ∑ b, C (f a b) * (MvPolynomial.X 0 ^ a.val * MvPolynomial.X 1 ^ b.val)

private theorem seedSum_zero {Ω : Type*} [Field Ω] {A B : ℕ} (f : Fin A → Fin B → Ω)
    (h : seedSum f = 0) : ∀ a b, f a b = 0 := by
  classical
  let M (a : Fin A) (b : Fin B) : Fin 2 →₀ ℕ :=
    Finsupp.single 0 a.val + Finsupp.single 1 b.val
  intro a b
  have hi (u : Fin A) (v : Fin B) : M u v = M a b ↔ u = a ∧ v = b := by
    constructor
    · intro he
      have h₀ := DFunLike.congr_fun he 0
      have h₁ := DFunLike.congr_fun he 1
      simp [M,Finsupp.single_apply] at h₀ h₁
      exact ⟨Fin.ext h₀,Fin.ext h₁⟩
    · rintro ⟨rfl,rfl⟩
      rfl
  have hc := congrArg (fun (P : MvPolynomial (Fin 2) Ω) => P.coeff (M a b)) h
  simp only [seedSum, coeff_sum,coeff_C_mul,X_pow_eq_monomial,monomial_mul,one_mul,
    coeff_monomial] at hc
  change (∑ u, ∑ v, f u v * if M u v = M a b then 1 else 0) = 0 at hc
  simpa [hi,ite_and] using hc

private theorem image_seedSum {Ω K : Type*} [Field Ω] [Field K] {A B : ℕ}
    (κ : MvPolynomial (Fin 2) Ω →+* K)
    (L T : MvPolynomial (Fin 3) Ω) (f : Fin A → Fin B → Ω) (m n w : ℕ) :
    let ρ := (Polynomial.mapRingHom κ).comp (MvPolynomial.finSuccEquiv Ω 2).toRingHom
    ρ (∑ a, ∑ b, C (f a b) *
      (MvPolynomial.X 0 ^ m * T ^ n * MvPolynomial.X 1 ^ a.val * MvPolynomial.X 2 ^ b.val * L ^ (w-n))) =
      κ (seedSum f) • (Polynomial.X ^ m * ρ T ^ n * ρ L ^ (w-n)) := by
  intro ρ
  have h₀ : ρ (MvPolynomial.X 0) = Polynomial.X := by
    change ((MvPolynomial.finSuccEquiv Ω 2 (MvPolynomial.X 0)).map κ) = _
    rw [finSuccEquiv_X_zero,Polynomial.map_X]
  have h₁ (i : Fin 2) : ρ (MvPolynomial.X i.succ) = Polynomial.C (κ (MvPolynomial.X i)) := by
    change ((MvPolynomial.finSuccEquiv Ω 2 (MvPolynomial.X i.succ)).map κ) = _
    rw [finSuccEquiv_X_succ,Polynomial.map_C]
  have hc (c : Ω) : ρ (C c) = Polynomial.C (κ (C c)) := by
    change ((MvPolynomial.finSuccEquiv Ω 2 (C c)).map κ) = _
    rw [finSuccEquiv_apply, eval₂Hom_C, RingHom.comp_apply, Polynomial.map_C]
  rw [Polynomial.smul_eq_C_mul]
  simp only [seedSum,map_sum,Finset.sum_mul,map_mul,map_pow,hc,h₀]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
      show (2 : Fin 3) = (1 : Fin 2).succ from rfl,h₁,h₁]
  ring

section
open scoped Polynomial
private theorem quotient_coefficients {K ι : Type*} [Field K] [Fintype ι]
    {M : ι → (Polynomial K)} {q : (Polynomial K)}
    (hi : LinearIndependent K (fun i => Ideal.Quotient.mk (Ideal.span {q}) (M i)))
    (f : ι → K) (hd : q ∣ ∑ i, f i • M i) : ∀ i, f i = 0 := by
  apply Fintype.linearIndependent_iff.mp hi
  have hz : Ideal.Quotient.mkₐ K (Ideal.span {q}) (∑ i, f i • M i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hd)
  simpa only [map_sum,map_smul,Ideal.Quotient.mkₐ_eq_mk] using hz
end
theorem lift_independent {Ω : Type*} [Field Ω] {L T den : MvPolynomial (Fin 3) Ω}
    {d w j : ℕ} (hl : L ≠ 0) (ht : T ≠ 0)
    (hcop : ∀ D, D ∣ L → D ∣ T → degreeOf 0 D = 0)
    (hl4 : degreeOf 0 L ≤ 4) (ht5 : degreeOf 0 T ≤ 5)
    (hu : degreeOf 0 L = 4 ∨ degreeOf 0 T = 5) (hd : w+4 ≤ d)
    (hden : 3 ≤ degreeOf 0 den) :
    ∃ I : Fin (min (3*j) (d+4*w+1)) → ℕ × ℕ,
      (∀ i, (I i).2 ≤ w ∧ (I i).1 + (I i).2 ≤ d) ∧
      ∀ A B : ℕ, ∀ f : Fin (min (3*j) (d+4*w+1)) → Fin A → Fin B → Ω,
        den^j ∣ ∑ i, ∑ a, ∑ b, C (f i a b) *
          (MvPolynomial.X 0 ^ (I i).1 * T ^ (I i).2 * MvPolynomial.X 1 ^ a.val * MvPolynomial.X 2 ^ b.val * L ^ (w-(I i).2)) →
        ∀ i a b, f i a b = 0 := by
  classical
  let R := MvPolynomial (Fin 2) Ω
  let K := FractionRing R
  let κ := algebraMap R K
  have inj : Function.Injective κ := IsFractionRing.injective _ _
  let E := MvPolynomial.finSuccEquiv Ω 2
  let ρ := (Polynomial.mapRingHom κ).comp E.toRingHom
  have deg (P : MvPolynomial (Fin 3) Ω) : (ρ P).natDegree = degreeOf 0 P := by
    change ((E P).map κ).natDegree = _
    rw [Polynomial.natDegree_map_eq_of_injective inj]
    exact MvPolynomial.natDegree_finSuccEquiv P
  have nonzero (P : MvPolynomial (Fin 3) Ω) (hp : P ≠ 0) : ρ P ≠ 0 := by
    intro h
    apply hp
    apply E.injective
    apply Polynomial.map_injective κ inj
    change ρ P = ρ 0
    rw [map_zero,h]
  have hc : IsCoprime (ρ L) (ρ T) := by
    letI : NormalizedGCDMonoid R := Classical.choice inferInstance
    apply coprime_of_common_degree_zero (show E L ≠ 0 from (map_ne_zero_iff _ E.injective).mpr hl)
    intro D hL hT
    have hd (P : MvPolynomial (Fin 3) Ω) (h : D ∣ E P) : E.symm D ∣ P := by
      simpa using map_dvd E.symm h
    have h := hcop _ (hd L hL) (hd T hT)
    rw [← MvPolynomial.natDegree_finSuccEquiv] at h
    exact (congrArg Polynomial.natDegree (E.apply_symm_apply D)).symm.trans h
  obtain ⟨S,hS,hb,hi⟩ :=
    projection_independent (K:=K) (L:=ρ L) (T:=ρ T) (d:=d) (w:=w) (j:=j) (den:=ρ den)
      (nonzero L hl) (nonzero T ht) hc
      (by rw [deg]; exact hl4) (by rw [deg]; exact ht5)
      (by rw [deg,deg]; exact hu) hd (by rw [deg]; exact hden)
  let e := (Finset.equivFinOfCardEq hS).symm
  let I := fun i => (e i).val
  refine ⟨I,fun i => hb _ (e i).property,?_⟩
  intro A B f hf
  have hf' := map_dvd ρ hf
  rw [map_pow,map_sum] at hf'
  have hrel : ρ den ^ j ∣ ∑ i, κ (seedSum (f i)) •
      (Polynomial.X ^ (I i).1 * ρ T ^ (I i).2 * ρ L ^ (w-(I i).2)) := by
    convert hf' using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (image_seedSum κ L T (f i) _ _ _).symm
  have hzero := quotient_coefficients (hi.comp e e.injective) _ hrel
  intro i
  exact seedSum_zero _ (inj ((hzero i).trans (map_zero κ).symm))

end Koala29.Vertical
end

end

section
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open MvPolynomial
open scoped Classical

/-- A rational presentation over the three base coordinates must retain the full
plane width. Cancelling a common divisor cannot decrease that width. -/
private theorem free_core_of_width {k E : Type} [Field k] [Field E]
    (b : Fin 3 → Fin 5) (hb : Function.Injective b) (hzero : b 0 = 0)
    (hskip : ∀ i, b i ≠ 1 ∧ b i ≠ 2)
    (p : MvPolynomial (Fin 5) k →+* E)
    (hbase : ∀ A : MvPolynomial (Fin 3) k, A ≠ 0 → p (rename b A) ≠ 0)
    (hwidth : ∀ Q, degreeOf 2 Q = 0 → Q ≠ 0 → p Q = 0 →
      5 ≤ Q.support.sup (fun m => m 0 + m 1 + m 2))
    {L T : MvPolynomial (Fin 3) k}
    (hL : L ≠ 0)
    (hr : p (rename b L) * p (MvPolynomial.X 1) = p (rename b T))
    (hl : degreeOf 0 L ≤ 4) (ht : degreeOf 0 T ≤ 5) :
    T ≠ 0 ∧ (∀ D, D ∣ L → D ∣ T → degreeOf 0 D = 0) ∧
      (degreeOf 0 L = 4 ∨ degreeOf 0 T = 5) := by
  have missing (A : MvPolynomial (Fin 3) k) (j : Fin 5) (hj : j = 1 ∨ j = 2) :
      degreeOf j (rename b A) = 0 := by
    by_contra hn
    obtain ⟨i,_,hi⟩ := mem_vars_rename b A (mem_vars_iff_degreeOf_ne_zero.mpr hn)
    rcases hj with rfl | rfl
    · exact (hskip i).1 hi
    exact (hskip i).2 hi
  have d₀ (A : MvPolynomial (Fin 3) k) :
      degreeOf 0 (rename b A) = degreeOf 0 A :=
    hzero ▸ degreeOf_rename_of_injective (p:=A) hb 0
  have d₁ (A : MvPolynomial (Fin 3) k) := missing A 1 (Or.inl rfl)
  have d₂ (A : MvPolynomial (Fin 3) k) := missing A 2 (Or.inr rfl)
  have lower (A B : MvPolynomial (Fin 3) k) (ha : A ≠ 0)
      (he : p (rename b A) * p (MvPolynomial.X 1) = p (rename b B)) :
      5 ≤ max (degreeOf 0 A + 1) (degreeOf 0 B) := by
    let U := rename b A * MvPolynomial.X 1
    have hA : rename b A ≠ 0 := (map_ne_zero_iff _ (rename_injective _ hb)).mpr ha
    have degree (j : Fin 5) :
        degreeOf j U = degreeOf j (rename b A) + (if j = 1 then 1 else 0) := by
      unfold U
      rw [degreeOf_mul_eq hA (X_ne_zero _),degreeOf_X]
    have hu₀ : degreeOf 0 U = degreeOf 0 A := by rw [degree,d₀,if_neg (by decide),add_zero]
    have hu₁ : degreeOf 1 U = 1 := by rw [degree,d₁,if_pos rfl,zero_add]
    have hu₂ : degreeOf 2 U = 0 := by rw [degree,d₂,if_neg (by decide)]
    have hn : U - rename b B ≠ 0 := by
      intro h
      rw [sub_eq_zero.mp h,d₁] at hu₁
      contradiction
    have hfree : degreeOf 2 (U - rename b B) = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact (degreeOf_sub_le _ _ _).trans (max_le hu₂.le (d₂ B).le)
    have hz : p (U - rename b B) = 0 := by
      change p (rename b A * MvPolynomial.X 1 - rename b B) = 0
      rw [map_sub,map_mul,he,sub_self]
    refine (hwidth _ hfree hn hz).trans (Finset.sup_le ?_)
    intro m hm
    rcases Finset.mem_union.mp (MvPolynomial.support_sub _ _ _ hm) with hm | hm
    · have h₀ := (monomial_le_degreeOf 0 hm).trans hu₀.le
      have h₁ := (monomial_le_degreeOf 1 hm).trans hu₁.le
      have h₂ := (monomial_le_degreeOf 2 hm).trans hu₂.le
      exact le_max_of_le_left (by omega)
    have h₀ := (monomial_le_degreeOf 0 hm).trans (d₀ B).le
    have h₁ := (monomial_le_degreeOf 1 hm).trans (d₁ B).le
    have h₂ := (monomial_le_degreeOf 2 hm).trans (d₂ B).le
    exact le_max_of_le_right (by omega)
  have hT : T ≠ 0 := by
    intro h
    rw [h,map_zero,map_zero] at hr
    have hu := (mul_eq_zero.mp hr).resolve_left (hbase L hL)
    have hw := lower 1 0 one_ne_zero (by rw [hu,mul_zero,map_zero,map_zero])
    rw [degreeOf_one,degreeOf_zero] at hw
    omega
  refine ⟨hT,?_,?_⟩
  · rintro D ⟨A,rfl⟩ ⟨B,rfl⟩
    have hd := left_ne_zero_of_mul hL
    have ha := right_ne_zero_of_mul hL
    have hb' := right_ne_zero_of_mul hT
    simp only [map_mul,mul_assoc] at hr
    have hw := lower A B ha (mul_left_cancel₀ (hbase D hd) hr)
    rw [degreeOf_mul_eq hd ha] at hl
    rw [degreeOf_mul_eq hd hb'] at ht
    omega
  have hw := lower L T hL hr
  omega
end Iris71.Geo.Radial.Quintic
end
end

section
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
variable {P : Ideal R} {F : R} {H : Flow.Raw} {G : Root F}
  [Fact (Irreducible (plane F))] {L T den num : V₃} {d : ℕ}

/-- The two coefficients are coprime in the horizontal variable, and one
of them attains its full degree. Seed-only common factors are allowed. -/
theorem Data.free_core (g : Data F H G (planeA F) (planeB F) L T den num)
    (l : PlaneLaw P F d) (hx : planeX F = 5) (hy : planeY F = 1) :
    T ≠ 0 ∧ (∀ D, D ∣ L → D ∣ T → degreeOf 0 D = 0) ∧
      (degreeOf 0 L = 4 ∨ degreeOf 0 T = 5) := by
  refine free_core_of_width baseSlots base_inj rfl (by decide) (residue F) ?_ ?_
    g.lead ?_ (g.lead_bound 0) (g.top_bound 0)
  · intro A ha
    rw [residue_base]
    exact inject_ne ha
  · intro Q hfree hn hz
    change 5 ≤ planeX Q
    have hf := residue_dvd l.prime l.free (by omega : 0 < planeY F) hfree hz
    exact hx.ge.trans (Flow.width_dvd hf hn)
  · have he : residue F (MvPolynomial.X 1) = AdjoinRoot.root (plane F) := by
      change AdjoinRoot.mk (plane F) (plane (MvPolynomial.X 1)) = _
      rw [plane_X]
      rfl
    rw [residue_base,residue_base,he]
    exact g.root
end Iris71.Geo.Radial.Quintic
end
end
end

section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JetVolume7111.Graph
open Polynomial Module Finset
open scoped Polynomial
section Filtration
variable {k R V : Type} [Field k] [CommRing R] [IsDomain R] [IsGCDMonoid R] [Algebra k R]
variable [AddCommGroup V] [Module k V] [Module.Finite k V]
local notation "F" => FractionRing R
local notation "ι" => algebraMap R F

theorem finish_partial_jet {h : ℕ} {P : R[X]} {D N : R}
    (hd : P.natDegree ≤ h) (hz : ∀ i < h+1, jet D N i P = 0) : P = 0 := by
  have hzero : taylor (ι N / ι D) (P.map ι) = 0 := by
    ext i
    rw [coeff_zero]
    by_cases hi : i < h+1
    · exact hz i hi
    apply coeff_eq_zero_of_natDegree_lt
    rw [natDegree_taylor]
    exact (natDegree_map_le.trans hd).trans_lt (by omega)
  exact (Polynomial.map_eq_zero_iff (IsFractionRing.injective R F)).mp
    ((taylor_eq_zero _ _).mp hzero)

/-- Summing the bounds for the successive kernels does not charge the
ambient system again. Only the dimension of its polynomial image enters. -/
theorem filtered_prefix {D N : R} (hD : D ≠ 0) (hc : IsRelPrime D N)
    (P : V →ₗ[k] R[X]) {h H : ℕ} (hh : h ≤ H) (hd : ∀ z, (P z).natDegree ≤ H)
    (hend : ∀ z, (∀ i < h+1, jet D N i (P z) = 0) → P z = 0)
    (L : ℕ → ℚ) (step : ∀ j ≤ h, ∀ (U : Type) [AddCommGroup U] [Module k U] [Module.Finite k U]
      (G : U →ₗ[k] R[X]), (∀ z, G z ∈ LinearMap.range P) →
      (∀ z, ∀ i < j, jet D N i (G z) = 0) →
      ∀ (W : Submodule k U), (∀ z, z ∈ W ↔ ∀ i < j+1, jet D N i (G z) = 0) →
      (finrank k U:ℚ) ≤ finrank k W + L j) :
    (finrank k (LinearMap.range P):ℚ) ≤ ∑ j ∈ range (h+1), L j := by
  have go (a : ℕ) : ∀ j, j+a = h+1 →
      ∀ (U : Type) [AddCommGroup U] [Module k U] [Module.Finite k U]
        (G : U →ₗ[k] R[X]), Function.Injective G →
        (∀ z, G z ∈ LinearMap.range P) → (∀ z, ∀ i < j, jet D N i (G z) = 0) →
        (finrank k U:ℚ) ≤ ∑ i ∈ range a, L (h-i) := by
    induction a with
    | zero =>
      intro j hj U _ _ _ G hi hp hz
      have he (z : U) : G z = 0 := by
        obtain ⟨y,hy⟩ := hp z
        rw [← hy]
        apply hend
        intro i hi
        rw [hy]
        exact hz z i (by omega)
      letI : Subsingleton U := ⟨fun z w => hi ((he z).trans (he w).symm)⟩
      simp [Module.finrank_zero_of_subsingleton]
    | succ a ih =>
      intro j hj U _ _ _ G hi hp hz
      have he (z : U) : (G z).natDegree ≤ j+(H-j) := by
        obtain ⟨y,hy⟩ := hp z
        rw [←hy]
        exact (hd y).trans (by omega)
      obtain ⟨Q,_,hk⟩ := project hD hc G he hz
      let W := LinearMap.ker Q
      have hw : ∀ z, z ∈ W ↔ ∀ i < j+1, jet D N i (G z) = 0 := hk
      have ht := step j (by omega) U G hp hz W hw
      rw [sum_range_succ,show h-a=j by omega]
      refine ht.trans (add_le_add_left ?_ _)
      exact ih (j+1) (by omega) W (G.comp W.subtype) (hi.comp W.subtype_injective)
        (fun z => hp z.val) (fun z => (hw _).mp z.property)
  rw [← Finset.sum_range_reflect]
  simp only [Nat.add_sub_cancel]
  exact go (h+1) 0 (by omega) _ (LinearMap.range P).subtype
    (LinearMap.range P).subtype_injective (fun z => z.property) (fun _ _ h => by omega)
end Filtration
end JetVolume7111.Graph
end

noncomputable section
namespace Iris71.Geo.Radial
open MvPolynomial Koala73.Geometry Module JetVolume7111.Graph
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
theorem joint_slice_prefix {V : Type} [AddCommGroup V] [Module Ω V] [Module.Finite Ω V]
    {D N : V₃} {k K₀ p : ℕ} {μ : ℚ} {m : ℕ → ℕ} {u s : ℕ → ℚ}
    {Δ : Finset K} {Z₅ : K → Fin 5 → Ω} {Y₂ : K → Fin 2 → Ω}
    (hD : D ≠ 0) (hc : IsRelPrime D N)
    (P : V →ₗ[Ω] Polynomial V₃) (hp : ∀ z, (P z).natDegree ≤ K₀)
    (hh : k ≤ K₀) (hend : ∀ z, (∀ i < k+1, JetVolume7111.Graph.jet D N i (P z) = 0) → P z = 0)
    (a b w : Fin 3 → ℕ) (r : ℕ → Fin 3 → ℕ)
    (hd : ∀ x, degreeOf x D ≤ w x)
    (hn : ∀ x, degreeOf x N ≤ degreeOf x D + a x)
    (hb : ∀ z x i, (P z).coeff i ≠ 0 → degreeOf x ((P z).coeff i) + i*a x ≤ b x)
    (hr : ∀ j ≤ k, ∀ x, b x-j*a x+(K₀-j-j)*w x ≤ r j x)
    (ha : ∀ j ≤ k, r j 1 < p)
    (he : ∀ t ∈ Δ, Z₅ t 4 = Z₅ t 3^p) (hy : ∀ t ∈ Δ, Y₂ t = ![Z₅ t 3,Z₅ t 0])
    (hreg : ∀ t ∈ Δ, aeval (basePoint (Z₅ t)) D ≠ 0)
    (hvan : ∀ j ≤ k, ∀ z, (∀ i < j, JetVolume7111.Graph.jet D N i (P z) = 0) → ∀ t ∈ Δ,
      JetVolume7111.Graph.clear D N (K₀-j) (Polynomial.hasseDeriv j (P z)) ∈
        thick (basePoint (Z₅ t)) (m j))
    (hi : Set.InjOn Y₂ (Δ:Set K)) (hprice : PointPrice Y₂ Δ μ)
    (hm : 0 ≤ μ) (hm' : ∀ j ≤ k, 0 < m j)
    (hu : ∀ j ≤ k, 0 ≤ u j) (hl : ∀ j ≤ k, u j < 1)
    (hs : ∀ j ≤ k, μ*((1-(s j)^2)*r j 0) ≤ u j*m j)
    (hcut : ∀ j ≤ k, JetVolume7111.Enhanced (r j 0) ↑(r j 1+p*r j 2) (m j) (s j) (cost (u j)) Δ.card (u j)) :
    (finrank Ω (LinearMap.range P):ℚ) ≤ ∑ j ∈ Finset.range (k+1),
      ticket (r j 0) (r j 1+p*r j 2) (s j) := by
  refine JetVolume7111.Graph.filtered_prefix hD hc P hh hp hend _ ?_
  intro j hj U _ _ _ G hG hz W hW
  refine joint_layer (δ:=K₀-j) (p:=p) (m:=m j) (s:=s j) (u:=u j) hD hc G W ?_ hz hW a b w (r j) hd hn ?_
    (hr j hj) (ha j hj) he hy hreg ?_ hi hprice hm (hm' j hj) (hu j hj) (hl j hj)
    (hs j hj) (hcut j hj)
  · intro y
    obtain ⟨z,he'⟩ := hG y
    rw [← he',Nat.add_sub_of_le (hj.trans hh)]
    exact hp z
  · intro y x i _
    obtain ⟨z,he'⟩ := hG y
    rw [← he']
    exact hb _ _ _
  · intro y t ht
    obtain ⟨z,he'⟩ := hG y
    rw [← he']
    exact hvan j hj z (by rw [he'];exact hz y) t ht

end Iris71.Geo.Radial
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
def wideCharge (d w A B a b K₀ k p : ℕ) (s : ℕ → ℚ) :=
  ∑ j ∈ Finset.range (k+1), let r := dims d w A B a b K₀ j;
                             ticket (r 0) (r 1+p*r 2) (s j)

theorem Data.slice_prefix {V : Type} [AddCommGroup V] [Module Ω V] [Module.Finite Ω V]
    {F : R} {H : Flow.Raw} {G : Root F} [Fact (Irreducible (plane F))]
    {den num L T : V₃} {p i τ t c n k K₀ d w A B a b : ℕ} {μ : ℚ}
    {m : ℕ → ℕ} {u s : ℕ → ℚ} {Δ : Finset K} {Z₅ : K → Fin 5 → Ω} {Y₂ : K → Fin 2 → Ω}
    (g : Data F H G a b L T den num)
    (law : Law F (jetH H) (topH H) (botH H) G)
    (reg : ∀ z ∈ Δ, Regular F (jetH H) (botH H) (Z₅ z))
    (tag : ∀ z ∈ Δ, aeval (Z₅ z) (pderiv 3 F) ≠ 0)
    (ht : t ≤ c) (hc : c ≤ τ) (hm : ∀ j ≤ k, t*i+c*j+τ*(m j-1) < n)
    (hcap : k ≤ K₀) (hd : K₀ ≤ d) (hw : 2*K₀ ≤ w)
    (hfact : ∀ j ≤ k, (j.factorial : Ω) ≠ 0)
    (Q : V →ₗ[Ω] R) (hq : ∀ v, Dims (Q v) d w A B) (hk : ∀ v, degreeOf 2 (Q v) ≤ K₀)
    (hon : ∀ v, ∃ q, vertical F q = vertical F (Q v) ∧
      ∀ z ∈ Δ, WOrd (jetWeights τ t c) (Z₅ z) (F^i*q) n)
    (ha : ∀ j ≤ k, A + a*width d w j (K₀-j) < p)
    (he : ∀ z ∈ Δ, Z₅ z 4 = Z₅ z 3^p)
    (hy : ∀ z ∈ Δ, Y₂ z = ![Z₅ z 3,Z₅ z 0])
    (hi : Set.InjOn Y₂ (Δ:Set K)) (hprice : PointPrice Y₂ Δ μ)
    (hμ : 0 ≤ μ) (hm' : ∀ j ≤ k, 0 < m j)
    (hu : ∀ j ≤ k, 0 ≤ u j) (hl : ∀ j ≤ k, u j < 1)
    (hs : ∀ j ≤ k, μ*((1-(s j)^2)*(dims d w A B a b K₀ j 0)) ≤ u j*m j)
    (hend : ∀ v, (∀ i < k+1, JetVolume7111.Graph.jet den num i (project L T (min w (d+K₀)) (Q v)) = 0) → project L T (min w (d+K₀)) (Q v) = 0)
    (hcut : ∀ j ≤ k, let r := dims d w A B a b K₀ j;
                      JetVolume7111.Enhanced (r 0) ↑(r 1+p*r 2) (m j) (s j) (cost (u j)) Δ.card (u j)) :
    let P := (project L T (min w (d+K₀))).comp Q
    (finrank Ω (LinearMap.range P):ℚ) ≤ wideCharge d w A B a b K₀ k p s := by
  let P := (project L T (min w (d+K₀))).comp Q
  have hp (v) : (P v).natDegree ≤ K₀ := (project_degree _ _ _ (Q v)).trans (hk v)
  refine joint_slice_prefix (p:=p) (s:=s) (u:=u) (m:=m) g.live g.cop P hp hcap hend (increment a b)
    (ceiling d (min w (d+K₀)) A B a b) (divisor a b) (dims d w A B a b K₀)
    g.den_bound g.num_bound ?_ ?_ ha he hy (fun z hz => g.regular _ (reg z hz)) ?_
    hi hprice hμ hm' hu hl hs hcut
  · intro v x l
    simpa only [P,LinearMap.comp_apply,clearing,Nat.add_zero,Nat.zero_add] using
      project_bound (j:=0) (δ:=K₀) (hq v) (by simpa using hk v) g.lead_bound g.top_bound x l
  · intro j hj x
    have h := size (δ:=K₀-j) ((hj.trans hcap).trans hd) (by omega : 2*j ≤ w) A B a b x
    rw [clearing,add_assoc d j _,Nat.add_sub_of_le (hj.trans hcap)] at h
    exact h
  intro j hj v hjets z hz
  have hk' : degreeOf 2 (Q v) ≤ 0+K₀ := by simpa using hk v
  obtain ⟨M,hM⟩ := g.divides (j:=0) (δ:=K₀) (k:=j) (hq v) hk'
    (by simpa only [P,LinearMap.comp_apply,clearing,Nat.add_zero] using hjets)
  have hscale := project_eq (j:=0) (δ:=K₀) (hq v) hk' g.lead g.root
  simp only [clearing,Nat.add_zero] at hscale
  obtain ⟨q,heq,hwq⟩ := hon v
  rw [←heq] at hscale hM
  exact law.scaled_order (reg z hz) (tag z hz) ht hc (hwq z hz) (hm j hj)
    (le_max_left (degreeOf 2 q) K₀) hM ((hj.trans hcap).trans (le_max_right _ _))
    (hfact j hj) g.live g.lead ((hp v).trans (Nat.add_sub_of_le (hj.trans hcap)).symm.le)
    (le_min (by omega) (by omega) : 2*j ≤ min w (d+K₀)) g.graph hscale


end Iris71.Geo.Radial.Quintic
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
structure WideRow (q : Tray) (i τ t c n p M : ℕ) (μ : ℚ) where
  k : ℕ
  m : ℕ → ℕ
  u : ℕ → ℚ
  s : ℕ → ℚ
  hd : k ≤ q.depth i
  hw : 2*k ≤ q.room i
  hx : ∀ j ≤ k, (j.factorial : Ω) ≠ 0
  ht : ∀ j ≤ k, t*i+c*j+τ*(m j-1) < n
  ha : ∀ j ≤ k, q.sizes i (limit q i) j 1 < p
  hm : ∀ j ≤ k, 0 < m j
  hu : ∀ j ≤ k, 0 ≤ u j
  hl : ∀ j ≤ k, u j < 1
  hs : ∀ j ≤ k, μ*((1-(s j)^2)*(q.sizes i (limit q i) j 0)) ≤ u j*m j
  cut : ∀ j ≤ k, let r := q.sizes i (limit q i) j;
    JetVolume7111.Enhanced (r 0) ↑(r 1+p*r 2) (m j) (s j) (cost (u j)) M (u j)

variable {F : R} {H : Flow.Raw} {G : Root F} [Fact (Irreducible (plane F))]
variable {L T den num : V₃} {d A B i τ t c n p M d₀ w₀ k : ℕ}
variable {μ : ℚ} {q : Tray} {U : System} {P : Ideal R}
variable {Δ : Finset K} {Z₅ : K → Fin 5 → Ω} {Y₂ : K → Fin 2 → Ω}

def WideRow.pay (r : WideRow q i τ t c n p M μ) :=
  wideCharge (q.depth i) (q.room i) (q.left i) (q.right i) q.a q.b (limit q i) r.k p r.s


end Iris71.Geo.Radial.Quintic
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
structure WidePricing (q : Tray) (i τ t c cut p M R₀ : ℕ) (μ : ℚ) (B : ℕ → ℕ → ℚ) : Prop where
  nonneg : ∀ j ≤ limit q i, ∀ m < R₀, 0 ≤ B j m
  rows : ∀ n, start i τ t cut ≤ n → ∃ r : WideRow q i τ t c (n+1) p M μ,
    r.k = min (limit q i) ((n-start i τ t cut)/c) ∧ r.pay ≤ residual q i τ t c cut R₀ n B


end Iris71.Geo.Radial.Quintic
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
def cutWeight (q : Tray) (i j k : ℕ) : ℕ :=
  if j ≤ k ∧ q.room i - 2*k + 4 ≤ q.depth i - k then
    min (3*j) (q.depth i - k + 4*(q.room i - 2*k) + 1) * (q.A - q.a*i) * (q.B - q.b*i)
  else 0

def discount (q : Tray) (i j : ℕ) : ℕ :=
  ∑ k ∈ range (limit q i+1), cutWeight q i j k

def saving (q : Tray) (I₀ : ℕ) : ℕ :=
  ∑ i ∈ range I₀, ∑ j ∈ range (limit q 0), discount q i (j+1)

def Pivots (L T den : V₃) : Prop :=
  ∀ {d w j : ℕ}, w+4 ≤ d →
    ∃ I : Fin (min (3*j) (d+4*w+1)) → ℕ × ℕ,
      (∀ i, (I i).2 ≤ w ∧ (I i).1 + (I i).2 ≤ d) ∧
      ∀ A B : ℕ, ∀ f : Fin (min (3*j) (d+4*w+1)) → Fin A → Fin B → Ω,
        den^j ∣ ∑ i, ∑ a, ∑ b, C (f i a b) *
          (MvPolynomial.X 0 ^ (I i).1 * T ^ (I i).2 * MvPolynomial.X 1 ^ a.val * MvPolynomial.X 2 ^ b.val * L ^ (w-(I i).2)) →
        ∀ i a b, f i a b = 0

variable {q : Tray} {i j k m A B : ℕ} {L T den num : V₃}

def sizeCap (q : Tray) (i : ℕ) := min (q.room i) (q.depth i + limit q i)

def powers (I : Fin m → ℕ × ℕ) (k : ℕ) (z : Fin m) (a : Fin A) (b : Fin B) : Vector5 :=
  Finsupp.equivFunOnFinite.symm ![(I z).1, (I z).2, k, a.val, b.val]

def block (I : Fin m → ℕ × ℕ) (k A B : ℕ) :
    (Fin m → Fin A → Fin B → Ω) →ₗ[Ω] R where
  toFun f := ∑ z, ∑ a, ∑ b, monomial (powers I k z a b) (f z a b)
  map_add' := by
    intro f g
    simp only [Pi.add_apply,map_add,sum_add_distrib]
  map_smul' := by
    intro c f
    simp only [RingHom.id_apply,Pi.smul_apply,smul_sum,smul_monomial]

theorem block_coeff (L T : V₃) (I : Fin m → ℕ × ℕ) (k U : ℕ)
    (f : Fin m → Fin A → Fin B → Ω) :
    (project L T U (block I k A B f)).coeff k =
      ∑ z, ∑ a, ∑ b, C (f z a b) * (MvPolynomial.X 0 ^ (I z).1 * T ^ (I z).2 * MvPolynomial.X 1 ^ a.val *
        MvPolynomial.X 2 ^ b.val * L ^ (U-2*k-(I z).2)) := by
  change (project L T U (∑ z, ∑ a, ∑ b, monomial (powers I k z a b) (f z a b))).coeff k = _
  simp only [map_sum,Polynomial.finsetSum_coeff]
  refine sum_congr rfl fun z _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [monomial_project]
  change (Polynomial.C (C (f z a b) * (MvPolynomial.X 0 ^ (I z).1 * T ^ (I z).2 * MvPolynomial.X 1 ^ a.val *
        MvPolynomial.X 2 ^ b.val * L ^ (U-((I z).2+2*k)))) * Polynomial.X ^ k).coeff k = _
  rw [Polynomial.coeff_C_mul_X_pow,if_pos rfl,add_comm (I z).2, ← Nat.sub_sub]

theorem block_mem (I : Fin m → ℕ × ℕ) (k : ℕ)
    (hI : ∀ z, (I z).2 + 2*k + q.y*i ≤ q.capW ∧ (I z).1 + (I z).2 + k + q.x*i ≤ q.capD)
    (f : Fin m → Fin (q.A-q.a*i) → Fin (q.B-q.b*i) → Ω) :
    block I k _ _ f ∈ fringe q i (k+1) := by
  change (∑ z, ∑ a, ∑ b, monomial (powers I k z a b) (f z a b)) ∈ fringe q i (k+1)
  apply Submodule.sum_mem
  intro z _
  apply Submodule.sum_mem
  intro a _
  apply Submodule.sum_mem
  intro b _
  constructor
  · apply mono_bin
    change (I z).1 + (I z).2 + k + q.x*i + 0 ≤ q.capD ∧
      (I z).2+2*k+q.y*i+2*0 ≤ q.capW ∧ a.val + q.a*i < q.A ∧ b.val + q.b*i < q.B
    have := hI z
    omega
  apply (mem_restrictSupport_iff Ω).mpr
  intro e he
  rw [mem_singleton.mp (support_monomial_subset he)]
  exact Nat.lt_succ_self k

theorem block_exists (hp : Pivots L T den) (q : Tray) (i j k : ℕ) (hj : 0 < j) (hk : k ≤ limit q i) :
    ∃ V : System, V ≤ fringe q i (k+1) ∧ cutWeight q i j k ≤ finrank Ω V ∧
      (∀ v ∈ V, den^j ∣ (project L T (sizeCap q i) v).coeff k → v = 0) := by
  by_cases h : j ≤ k ∧ q.room i - 2*k + 4 ≤ q.depth i - k
  · obtain ⟨I,hI,hf⟩ := hp (j:=j) h.2
    let Φ := block I k (q.A-q.a*i) (q.B-q.b*i)
    have hsize : sizeCap q i = q.room i := by unfold sizeCap; omega
    have elim : ∀ f, den^j ∣ (project L T (sizeCap q i) (Φ f)).coeff k → f = 0 := by
      intro f hdiv
      rw [hsize,show Φ f = block I k _ _ f from rfl,block_coeff] at hdiv
      funext z a b
      exact hf _ _ f hdiv z a b
    have hinj : Function.Injective Φ := by
      apply (injective_iff_map_eq_zero Φ).mpr
      intro f he
      exact elim f (by rw [he,map_zero,Polynomial.coeff_zero];exact dvd_zero _)
    refine ⟨LinearMap.range Φ,?_,?_,?_⟩
    · rintro _ ⟨f,rfl⟩
      apply block_mem
      intro z
      have := hI z
      unfold limit Tray.depth Tray.room at *
      omega
    · rw [cutWeight,if_pos h,LinearMap.finrank_range_of_inj hinj]
      rw [Module.finrank_pi_fintype,Module.finrank_pi_fintype,Module.finrank_pi]
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
      exact le_of_eq (by ring)
    · rintro _ ⟨f,rfl⟩ hd
      rw [elim f hd,map_zero]
  refine ⟨⊥,bot_le,by simp [cutWeight,h],?_⟩
  intro v hv _
  simpa only [Submodule.mem_bot] using hv

theorem project_below {v : R} (hv : v ∈ fringe q i k) (L T : V₃) (U : ℕ) :
    (project L T U v).coeff k = 0 := by
  by_cases h : v = 0
  · rw [h,map_zero,Polynomial.coeff_zero]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt
    ((project_degree ..).trans_lt (low_degree h hv))

theorem fringe_mono (q : Tray) (i : ℕ) (h : j ≤ k) : fringe q i j ≤ fringe q i k := by
  intro v hv
  refine ⟨hv.1,(mem_restrictSupport_iff Ω).mpr ?_⟩
  intro e he
  exact lt_of_lt_of_le ((mem_restrictSupport_iff Ω).mp hv.2 he) h


abbrev divisorLine (den num : V₃) :=
  Polynomial.C den * Polynomial.X - Polynomial.C num

theorem top_divisible {P : Polynomial V₃} (hn : den ≠ 0)
    (hp : P.natDegree ≤ k) (hv : divisorLine den num ^ j ∣ P) :
    den^j ∣ P.coeff k := by
  rcases lt_or_eq_of_le hp with h|h
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h]
    exact dvd_zero _
  rw [← h]
  change den^j ∣ P.leadingCoeff
  obtain ⟨Q,rfl⟩ := hv
  rw [Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_pow,
    divisorLine,Polynomial.leadingCoeff_sub_of_degree_lt
      (Polynomial.degree_C_lt_degree_C_mul_X hn),Polynomial.leadingCoeff_C_mul_X]
  exact dvd_mul_right _ _

lemma full_space (v : R) (hv : v ∈ bin q i 0) : v ∈ fringe q i (limit q i+1) := by
  refine ⟨hv,(mem_restrictSupport_iff Ω).mpr ?_⟩
  intro e he
  have ha := mem_bin.mp hv e he
  change e 2 < limit q i + 1
  unfold limit Tray.depth Tray.room
  unfold allowed at ha
  omega

lemma selected_space_partial (hp : Pivots L T den) (hn : den ≠ 0)
    (num : V₃) (q : Tray) (i j : ℕ) (hj : 0 < j)
    (N : ℕ) (hN : N ≤ limit q i+1) :
    ∃ E : System, E ≤ fringe q i (max j N) ∧ fringe q i j ≤ E ∧
      finrank Ω (fringe q i j) + ∑ k ∈ range N, cutWeight q i j k ≤ finrank Ω E ∧
      (∀ v ∈ E, divisorLine den num ^ j ∣ project L T (sizeCap q i) v → v ∈ fringe q i j) := by
  induction N with
  | zero =>
    refine ⟨fringe q i j, fringe_mono q i (le_max_left ..), le_rfl, ?_, fun v hv _ => hv⟩
    simp
  | succ k ih =>
    obtain ⟨E,hE,hsmall,hsize,hh⟩ := ih (by omega)
    rw [sum_range_succ]
    by_cases h : k < j
    · refine ⟨E, hE.trans (fringe_mono q i (by omega)), hsmall, ?_, hh⟩
      simpa [cutWeight,not_le.mpr h] using hsize
    have hlow : E ≤ fringe q i k := by rwa [max_eq_right (by omega : j ≤ k)] at hE
    obtain ⟨V,hV,hgain,helim⟩ := block_exists hp q i j k hj (by omega)
    have hEV : E ⊔ V ≤ fringe q i (k+1) :=
      sup_le (hlow.trans (fringe_mono q i (Nat.le_succ k))) hV
    have finE := Submodule.finiteDimensional_of_le hlow
    have finV := Submodule.finiteDimensional_of_le hV
    have hd : E ⊓ V = ⊥ := by
      apply le_bot_iff.mp
      intro v hv
      rw [Submodule.mem_bot]
      exact helim v hv.2 (by rw [project_below (hlow hv.1)];exact dvd_zero _)
    refine ⟨E ⊔ V,hEV.trans (fringe_mono q i (le_max_right ..)),hsmall.trans le_sup_left,?_,?_⟩
    · have hr := Submodule.finrank_sup_add_finrank_inf_eq E V
      rw [hd,finrank_bot,add_zero] at hr
      omega
    intro v hv hdiv
    have hdeg : degreeOf 2 v ≤ k := (fringe_size (hEV hv)).2
    have ht := top_divisible hn ((project_degree ..).trans hdeg) hdiv
    obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hv
    rw [map_add,Polynomial.coeff_add,project_below (hlow hu),zero_add] at ht
    have hz := helim w hw ht
    rw [hz,add_zero] at hdiv ⊢
    exact hh u hu hdiv

lemma selected_space (hp : Pivots L T den) (hn : den ≠ 0)
    (num : V₃) (q : Tray) (i j : ℕ) (hj : 0 < j) :
    ∃ E : System, E ≤ bin q i 0 ∧ fringe q i j ≤ E ∧
      finrank Ω (fringe q i j) + discount q i j ≤ finrank Ω E ∧
      (∀ v ∈ E, divisorLine den num ^ j ∣ project L T (sizeCap q i) v → v ∈ fringe q i j) := by
  obtain ⟨E,hE,hsmall,hsize,hh⟩ := selected_space_partial hp hn num q i j hj (limit q i+1) le_rfl
  exact ⟨E,hE.trans inf_le_left,hsmall,hsize,hh⟩


end Iris71.Geo.Radial.Quintic
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
variable {F : R} {H : Flow.Raw} {G : Root F} [Fact (Irreducible (plane F))]
variable {P : Ideal R} {L T den num : V₃} {A B d₀ w₀ d : ℕ} {U : System}

def netStrip (q : Tray) (i j : ℕ) : ℚ := strip q i j - discount q i j

theorem Data.project_ann (g : Data F H G (planeA F) (planeB F) L T den num)
    (law : Law F (jetH H) (topH H) (botH H) G)
    {q : Tray} {i : ℕ} {v : R} (hv : v ∈ bin q i 0) (hf : F ∣ v) :
    project L T (sizeCap q i) v = 0 := by
  have hq := fringe_size (full_space _ hv)
  have eq := project_eq (j:=0) (δ:=limit q i) hq.1 (by simpa using hq.2) g.lead g.root
  have hz : vertical F v = 0 := by
    obtain ⟨u,rfl⟩ := hf
    have hzero : residue F F = 0 := AdjoinRoot.mk_eq_zero.mpr (dvd_refl _)
    rw [map_mul,vertical_free _ law.free,hzero,map_zero,zero_mul]
  rw [hz, Polynomial.zero_comp, mul_zero] at eq
  simp only [clearing,Nat.add_zero] at eq
  exact (Polynomial.map_eq_zero_iff (IsFractionRing.injective V₃ Scalar)).mp
    ((Polynomial.map_eq_zero_iff (AdjoinRoot.of (plane F)).injective).mp eq)

theorem Data.room (g : Data F H G (planeA F) (planeB F) L T den num)
    (law : Law F (jetH H) (topH H) (botH H) G) (l : PlaneLaw P F d)
    (hp : Pivots L T den) (A B d₀ w₀ i j : ℕ) (hj : 0 < j) :
    let q := tray F A B d₀ w₀
    let V := times (MvPolynomial.X 2 ^ j) (bin q (i+1) j)
    ∃ E : System, E ≤ bin q i 0 ∧
      (∀ v ∈ E, divisorLine den num ^ j ∣ project L T (sizeCap q i) v → v ∈ fringe q i j) ∧
      E ⊓ times F V = ⊥ ∧ E ⊔ times F V ≤ bin q i 0 ∧
      (finrank Ω (bin q i 0):ℚ) ≤ finrank Ω ↥(E ⊔ times F V) + netStrip q i j := by
  let q := tray F A B d₀ w₀
  let V := times (MvPolynomial.X 2 ^ j) (bin q (i+1) j)
  obtain ⟨E,hE,_,hsize,hh⟩ := selected_space hp g.live num q i j hj
  have finE := Submodule.finiteDimensional_of_le hE
  have h₀ : times F V ≤ times (MvPolynomial.X 2 ^ j) (bin q i j) := by
    rintro _ ⟨_,⟨Q,hQ,rfl⟩,rfl⟩
    exact ⟨F*Q,(mul_bin l).mpr hQ,mul_left_comm ..⟩
  have h₁ : E ⊔ times F V ≤ bin q i 0 :=
    sup_le hE (h₀.trans (le_sup_right.trans_eq (split_jet q i j)))
  have h₇ : E ⊓ times F V = ⊥ := by
    apply le_bot_iff.mp
    intro v hv
    have hF : F ∣ v := by
      obtain ⟨w,_,hw⟩ := hv.2
      exact ⟨w,hw.symm⟩
    have hlow := hh v hv.1 (by rw [g.project_ann law (hE hv.1) hF];exact dvd_zero _)
    exact (le_of_eq (cut_disjoint q i j (bin q i j))) (show v ∈ _ from ⟨hlow,h₀ hv.2⟩)
  refine ⟨E,hE,hh,h₇,h₁,?_⟩
  have h₅ := Submodule.finrank_sup_add_finrank_inf_eq E (times F V)
  have h₆ := Submodule.finrank_sup_add_finrank_inf_eq (fringe q i j)
    (times (MvPolynomial.X 2 ^ j) (bin q i j))
  have hw : (MvPolynomial.X 2 : R)^j ≠ 0 := pow_ne_zero _ (X_ne_zero _)
  rw [h₇,finrank_bot,add_zero,rank_times law.prime.ne_zero] at h₅
  rw [cut_disjoint,finrank_bot,add_zero,split_jet,rank_times hw] at h₆
  have h₈ : finrank Ω V = finrank Ω (bin q (i+1) j) := rank_times hw _
  have hdim : finrank Ω (bin q i 0) + finrank Ω (bin q (i+1) j) + discount q i j ≤
      finrank Ω ↥(E ⊔ times F V) + finrank Ω (bin q i j) := by omega
  have hr := Nat.cast_le (α:=ℚ) |>.mpr hdim
  simp only [Nat.cast_add] at hr
  change (finrank Ω (bin q i 0):ℚ) ≤ finrank Ω ↥(E ⊔ times F V) + netStrip q i j
  unfold netStrip strip
  linarith only [hr]

theorem Data.net_nonneg (g : Data F H G (planeA F) (planeB F) L T den num)
    (law : Law F (jetH H) (topH H) (botH H) G) (l : PlaneLaw P F d)
    (hp : Pivots L T den) (A B d₀ w₀ i k : ℕ) :
    0 ≤ netStrip (tray F A B d₀ w₀) i (k+1) := by
  obtain ⟨E,_,_,_,h₁,hr⟩ := g.room law l hp A B d₀ w₀ i (k+1) (by omega)
  have hf := Submodule.finiteDimensional_of_le h₁
  have h₂ := Nat.cast_le (α:=ℚ) |>.mpr (Submodule.finrank_mono h₁)
  exact nonneg_of_le_add_right (h₂.trans hr)

theorem Data.wide_bound (g : Data F H G (planeA F) (planeB F) L T den num)
    (law : Law F (jetH H) (topH H) (botH H) G) (l : PlaneLaw P F d)
    (hp : Pivots L T den)
    (hu : U ≤ bin (tray F A B d₀ w₀) 0 0) (i k : ℕ) (M : ℚ)
    (hcost : ∀ (S : System) [Module.Finite Ω S], S ≤ successive U F i →
      ∀ Q : S →ₗ[Ω] R, (∀ v, Q v ∈ fringe (tray F A B d₀ w₀) i (limit (tray F A B d₀ w₀) i+1)) →
      (∀ v : S, vertical F (v:R) = vertical F (Q v)) →
      (∀ v : S, (∀ j < k+1, JetVolume7111.Graph.jet den num j
          (project L T (sizeCap (tray F A B d₀ w₀) i) (Q v)) = 0) →
        project L T (sizeCap (tray F A B d₀ w₀) i) (Q v) = 0) →
      (finrank Ω S:ℚ) ≤ finrank Ω (successive U F (i+1)) + M) :
    (finrank Ω (successive U F i):ℚ) - finrank Ω (successive U F (i+1)) ≤
      netStrip (tray F A B d₀ w₀) i (k+1) + M := by
  let q := tray F A B d₀ w₀
  let V := times (MvPolynomial.X 2 ^ (k+1)) (bin q (i+1) (k+1))
  obtain ⟨E,hE,hred,hd,hsub,hr⟩ := g.room law l hp A B d₀ w₀ i (k+1) (by omega)
  let S := (E ⊔ times F V) ⊓ successive U F i
  have hi := success_le l hu i
  have hu₀ := Submodule.finiteDimensional_of_le hi
  have hu₁ := Submodule.finiteDimensional_of_le (success_le l hu (i+1))
  have finE := Submodule.finiteDimensional_of_le hE
  have h₁ : (E ⊔ times F V) ⊔ successive U F i ≤ bin q i 0 := sup_le hsub hi
  have h₂ := Submodule.finrank_mono h₁
  have h₄ := Submodule.finrank_sup_add_finrank_inf_eq (E ⊔ times F V) (successive U F i)
  obtain ⟨Q,hQ⟩ := take_left _ _ S hd inf_le_left
  have h₃ := hcost S inf_le_right Q (fun v => full_space _ (hE (hQ v).1))
    (fun v => vertical_sub law (hQ v).2) (by
      intro v hz
      have hdiv := JetVolume7111.Graph.factor (P:=project L T (sizeCap q i) (Q v))
        (j:=k+1) g.live g.cop hz
      have hsmall := hred _ (hQ v).1 hdiv
      exact JetVolume7111.Graph.finish_partial_jet
        ((project_degree ..).trans (fringe_size hsmall).2) hz)
  have hdim : finrank Ω ↥(E ⊔ times F V) + finrank Ω (successive U F i) ≤
      finrank Ω (bin q i 0) + finrank Ω S := by
    dsimp only [S]
    omega
  have hc := Nat.cast_le (α:=ℚ) |>.mpr hdim
  simp only [Nat.cast_add] at hc
  change (finrank Ω (bin q i 0):ℚ) ≤ finrank Ω ↥(E ⊔ times F V) + netStrip q i (k+1) at hr
  change (finrank Ω (successive U F i):ℚ) - finrank Ω (successive U F (i+1)) ≤
      netStrip q i (k+1) + M
  linarith only [hr,hc,h₃]


end Iris71.Geo.Radial.Quintic
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
variable {F : R} {H : Flow.Raw} {G : Root F} [Fact (Irreducible (plane F))]
variable {L T den num : V₃} {d A B i τ t c n p M d₀ w₀ k : ℕ}
variable {μ : ℚ} {q : Tray} {U : System} {P : Ideal R}
variable {Δ : Finset K} {Z₅ : K → Fin 5 → Ω} {Y₂ : K → Fin 2 → Ω}

theorem Data.wide_step (g : Data F H G (planeA F) (planeB F) L T den num)
    (law : Law F (jetH H) (topH H) (botH H) G) (l : PlaneLaw P F d)
    (hp : Pivots L T den) (reg : ∀ z ∈ Δ, Regular F (jetH H) (botH H) (Z₅ z))
    (tag : ∀ z ∈ Δ, aeval (Z₅ z) (pderiv 3 F) ≠ 0)
    (ht : t ≤ c) (hc : c ≤ τ) (he : ∀ z ∈ Δ, Z₅ z 4 = Z₅ z 3^p)
    (hy : ∀ z ∈ Δ, Y₂ z = ![Z₅ z 3,Z₅ z 0]) (hi : Set.InjOn Y₂ (Δ:Set K))
    (hprice : PointPrice Y₂ Δ μ) (hμ : 0 ≤ μ)
    (hU : U ≤ bin (tray F A B d₀ w₀) 0 0)
    (hon : ∀ v ∈ U, ∀ z ∈ Δ, WOrd (jetWeights τ t c) (Z₅ z) v n)
    (r : WideRow (tray F A B d₀ w₀) i τ t c n p Δ.card μ) :
    (finrank Ω (successive U F i):ℚ) - finrank Ω (successive U F (i+1)) ≤
      netStrip (tray F A B d₀ w₀) i (r.k+1) + r.pay := by
  have hfin := Submodule.finiteDimensional_of_le (success_le l hU (i+1))
  refine g.wide_bound law l hp hU i r.k r.pay ?_
  intro S inst hs Q hq hv hdone
  have hd := fun v => (fringe_size (hq v)).1
  have hk := fun v => (fringe_size (hq v)).2
  let q := tray F A B d₀ w₀
  have hlim : r.k ≤ limit q i := le_min r.hd (by have := r.hw; change 2*r.k ≤ q.room i at this;omega)
  have hcap : 2*limit q i ≤ q.room i := by unfold limit; omega
  have hproj := g.slice_prefix law reg tag ht hc r.ht hlim (min_le_left ..) hcap r.hx Q hd hk
    (fun v => ⟨(v:R),hv v,hon _ (hs v.property)⟩) r.ha he hy hi hprice hμ r.hm r.hu r.hl r.hs hdone r.cut
  have hker := Nat.cast_le (α:=ℚ) |>.mpr (g.kernel_bound law S hs Q hd hk hv)
  rw [Nat.cast_add] at hker
  exact hker.trans (add_le_add (le_refl _) hproj)


end Iris71.Geo.Radial.Quintic
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
def netUpfront (q : Tray) (i a c n : ℕ) :=
  pulse 0 a n 0 (strip q i 0) + course a c (limit q i) n (fun j => netStrip q i (j+1))

lemma net_early {q : Tray} {i a c n : ℕ} (hpos : ∀ j, 0 ≤ netStrip q i (j+1)) (h : n < a) :
    strip q i 0 ≤ netUpfront q i a c n := by
  unfold netUpfront
  have h₁ := course_nn (N:=limit q i) (x:=fun j => netStrip q i (j+1))
    (fun j _ => hpos j) a c n
  exact le_add_of_le_of_nonneg (by simp [pulse,h]) h₁

lemma net_late {q : Tray} {i a c n : ℕ} (hpos : ∀ j, 0 ≤ netStrip q i (j+1)) (hc : 0 < c) (h : a ≤ n) :
    netStrip q i (min (limit q i) ((n-a)/c)+1) ≤ netUpfront q i a c n := by
  unfold netUpfront
  refine le_add_of_nonneg_of_le (pulse_nn (strip_nn ..) ..) ?_
  by_cases h₀ : limit q i ≤ (n-a)/c
  · rw [min_eq_left h₀,netStrip,strip_end q i _ le_rfl]
    refine le_trans (sub_le_self _ (Nat.cast_nonneg _)) ?_
    exact course_nn (fun j _ => hpos j) _ _ _
  rw [min_eq_right (le_of_not_ge h₀)]
  refine course_le (fun j _ => hpos j) (lt_of_not_ge h₀) ?_ ?_
  · have := Nat.mul_div_le (n-a) c
    omega
  have ha := Nat.mod_add_div (n-a) c
  have hb := Nat.mod_lt (n-a) hc
  rw [Nat.mul_succ]
  omega


end Iris71.Geo.Radial.Quintic
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
variable {F : R} {H : Flow.Raw} {G : Root F} [Fact (Irreducible (plane F))]
variable {L T den num : V₃} {d A B i τ t c n p M d₀ w₀ k cut R₀ I₀ : ℕ}
variable {μ : ℚ} {q : Tray} {U : System} {P : Ideal R}
variable {Δ : Finset K} {Z₅ : K → Fin 5 → Ω} {Y₂ : K → Fin 2 → Ω}

def netAmount (q : Tray) (i τ t c cut R₀ n : ℕ) (B : ℕ → ℕ → ℚ) :=
  netUpfront q i (start i τ t cut) c n + residual q i τ t c cut R₀ n B

theorem Data.wide_level (g : Data F H G (planeA F) (planeB F) L T den num)
    (law : Law F (jetH H) (topH H) (botH H) G) (l : PlaneLaw P F d)
    (hp : Pivots L T den) (reg : ∀ z ∈ Δ, Regular F (jetH H) (botH H) (Z₅ z))
    (tag : ∀ z ∈ Δ, aeval (Z₅ z) (pderiv 3 F) ≠ 0)
    (hc₀ : 0 < c) (ht : t ≤ c) (hc : c ≤ τ) (he : ∀ z ∈ Δ, Z₅ z 4 = Z₅ z 3^p)
    (hy : ∀ z ∈ Δ, Y₂ z = ![Z₅ z 3,Z₅ z 0]) (hi : Set.InjOn Y₂ (Δ:Set K))
    (hprice : PointPrice Y₂ Δ μ) (hμ : 0 ≤ μ)
    (hU : U ≤ bin (tray F A B d₀ w₀) 0 0)
    (hon : ∀ v ∈ U, ∀ z ∈ Δ, WOrd (jetWeights τ t c) (Z₅ z) v (n+1))
    (hend : bin (tray F A B d₀ w₀) I₀ 0 = ⊥)
    (b : ℕ → ℕ → ℕ → ℚ)
    (hpay : ∀ i < I₀, WidePricing (tray F A B d₀ w₀) i τ t c cut p Δ.card R₀ μ (b i)) :
    (finrank Ω U:ℚ) ≤ ∑ i ∈ range I₀, netAmount (tray F A B d₀ w₀) i τ t c cut R₀ n (b i) := by
  have hs := le_bot_iff.mp ((success_le l hU I₀).trans_eq hend)
  let rank := fun i => (finrank Ω (successive U F i):ℚ)
  have ht₀ : (finrank Ω U:ℚ) = ∑ i ∈ range I₀, (rank i - rank (i+1)) := by
    rw [sum_range_sub']
    unfold rank
    rw [success_zero,hs,finrank_bot,Nat.cast_zero,sub_zero]
  rw [ht₀]
  apply sum_le_sum
  intro i hi'
  have pr := hpay i (mem_range.mp hi')
  unfold netAmount
  by_cases h : n < start i τ t cut
  · refine (empty_step law l hU i).trans (le_add_of_le_of_nonneg (net_early (g.net_nonneg law l hp A B d₀ w₀ i) h) ?_)
    exact sum_nonneg fun j hj =>
      course_nn (pr.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _
  obtain ⟨r,hk',hr⟩ := pr.rows n (le_of_not_gt h)
  refine (g.wide_step law l hp reg tag ht hc he hy hi hprice hμ hU hon r).trans (add_le_add ?_ hr)
  rw [hk']
  exact net_late (g.net_nonneg law l hp A B d₀ w₀ i) hc₀ (le_of_not_gt h)


end Iris71.Geo.Radial.Quintic
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
lemma net_amount_sum {q : Tray} {i τ t c cut p M R₀ : ℕ} {μ : ℚ} {b : ℕ → ℕ → ℚ}
    (hpos : ∀ j, 0 ≤ netStrip q i (j+1))
    (pr : WidePricing q i τ t c cut p M R₀ μ b) (H₀ : ℕ) :
    (∑ n ∈ range H₀, netAmount q i τ t c cut R₀ n b) ≤
      (start i τ t cut:ℚ) * strip q i 0 +
      c * (∑ j ∈ range (limit q 0), netStrip q i (j+1)) + τ * volume q i R₀ b := by
  have hlim : limit q i ≤ limit q 0 := by unfold limit Tray.depth Tray.room; omega
  unfold netAmount netUpfront residual volume
  rw [sum_add_distrib,sum_add_distrib]
  refine add_le_add (add_le_add (pulse_sum (strip_nn ..) ..) ?_) ?_
  · refine (course_sum (x:=fun j => netStrip q i (j+1)) (N:=limit q i)
      (fun j _ => hpos j) _ _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (range_mono hlim) (fun j _ _ => hpos j)) (Nat.cast_nonneg _)
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun j hj =>
    course_sum (pr.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _


end Iris71.Geo.Radial.Quintic
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
lemma net_charges_sum {q : Tray} {τ t c cut p M I₀ R₀ : ℕ} {μ : ℚ} {b : ℕ → ℕ → ℕ → ℚ}
    (hpos : ∀ i j, 0 ≤ netStrip q i (j+1))
    (pr : ∀ i < I₀, WidePricing q i τ t c cut p M R₀ μ (b i)) (H₀ : ℕ) :
    (∑ n ∈ range H₀, ∑ i ∈ range I₀, netAmount q i τ t c cut R₀ n (b i)) ≤
      bill q τ t c cut I₀ R₀ b - (c:ℚ) * saving q I₀ := by
  rw [sum_comm]
  refine (sum_le_sum (fun i hi => net_amount_sum (hpos i) (pr i (mem_range.mp hi)) H₀)).trans ?_
  unfold bill start saving
  simp only [netStrip,Nat.cast_add,Nat.cast_mul,Nat.cast_sum,add_mul,sum_sub_distrib,
    sum_add_distrib,mul_assoc,←mul_sum]
  rw [mul_sub, ← add_sub_assoc, sub_add_eq_add_sub]
  apply sub_le_sub_right
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) le_rfl
  · exact mul_le_mul_of_nonneg_left (weighted_tail ..) (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (tail_sum ..) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  rw [sum_comm]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => tail_sum ..) (Nat.cast_nonneg _)

theorem total_pivots {F : R} {H : Flow.Raw} {G : Root F} [Fact (Irreducible (plane F))]
    {d A B τ t c p d₀ w₀ cut R₀ I₀ : ℕ} {μ : ℚ} {P : Ideal R}
    {Δ : Finset K} {Z₅ : K → Fin 5 → Ω} {Y₂ : K → Fin 2 → Ω}
    (law : Law F (jetH H) (topH H) (botH H) G) (l : PlaneLaw P F d) {L T den num : V₃}
    (g : Data F H G (planeA F) (planeB F) L T den num) (hp : Pivots L T den)
    
    (reg : ∀ z ∈ Δ, Regular F (jetH H) (botH H) (Z₅ z))
    (tag : ∀ z ∈ Δ, aeval (Z₅ z) (pderiv 3 F) ≠ 0)
    (hc₀ : 0 < c) (ht : t ≤ c) (hc : c ≤ τ) (he : ∀ z ∈ Δ, Z₅ z 4 = Z₅ z 3^p)
    (hY : ∀ z ∈ Δ, Y₂ z = ![Z₅ z 3,Z₅ z 0]) (hi : Set.InjOn Y₂ (Δ:Set K))
    (hprice : PointPrice Y₂ Δ μ) (hμ : 0 ≤ μ)
    (U : ℕ → System) (hU : ∀ n, U n ≤ bin (tray F A B d₀ w₀) 0 0)
    (hon : ∀ n, ∀ v ∈ U n, ∀ z ∈ Δ, WOrd (jetWeights τ t c) (Z₅ z) v (n+1))
    (hend : bin (tray F A B d₀ w₀) I₀ 0 = ⊥)
    (b : ℕ → ℕ → ℕ → ℚ)
    (hpay : ∀ i < I₀, WidePricing (tray F A B d₀ w₀) i τ t c cut p Δ.card R₀ μ (b i)) (H₀ : ℕ) :
    (∑ n ∈ range H₀, (finrank Ω (U n):ℚ)) ≤ bill (tray F A B d₀ w₀) τ t c cut I₀ R₀ b - (c:ℚ) * saving (tray F A B d₀ w₀) I₀ := by
  refine le_trans (sum_le_sum ?_) (net_charges_sum (g.net_nonneg law l hp A B d₀ w₀) hpay H₀)
  intro n _
  exact g.wide_level law l hp reg tag hc₀ ht hc he hY hi hprice hμ (hU n) (hon n) hend b hpay

end Iris71.Geo.Radial.Quintic
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71 Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
local notation "V₃" => MvPolynomial (Fin 3) Ω
theorem total_orthogonal {F : R} {H : Flow.Raw} {G : Root F} [Fact (Irreducible (plane F))]
    {d A B τ t c p d₀ w₀ cut R₀ I₀ : ℕ} {μ : ℚ} {P : Ideal R}
    {Δ : Finset K} {Z₅ : K → Fin 5 → Ω} {Y₂ : K → Fin 2 → Ω}
    (law : Law F (jetH H) (topH H) (botH H) G) (l : PlaneLaw P F d) {L T den num : V₃}
    (g : Data F H G (planeA F) (planeB F) L T den num) (hx : planeX F = 5) (hy : planeY F = 1) (hden : 3 ≤ degreeOf 0 den)
    
    (reg : ∀ z ∈ Δ, Regular F (jetH H) (botH H) (Z₅ z))
    (tag : ∀ z ∈ Δ, aeval (Z₅ z) (pderiv 3 F) ≠ 0)
    (hc₀ : 0 < c) (ht : t ≤ c) (hc : c ≤ τ) (he : ∀ z ∈ Δ, Z₅ z 4 = Z₅ z 3^p)
    (hY : ∀ z ∈ Δ, Y₂ z = ![Z₅ z 3,Z₅ z 0]) (hi : Set.InjOn Y₂ (Δ:Set K))
    (hprice : PointPrice Y₂ Δ μ) (hμ : 0 ≤ μ)
    (U : ℕ → System) (hU : ∀ n, U n ≤ bin (tray F A B d₀ w₀) 0 0)
    (hon : ∀ n, ∀ v ∈ U n, ∀ z ∈ Δ, WOrd (jetWeights τ t c) (Z₅ z) v (n+1))
    (hend : bin (tray F A B d₀ w₀) I₀ 0 = ⊥)
    (b : ℕ → ℕ → ℕ → ℚ)
    (hpay : ∀ i < I₀, WidePricing (tray F A B d₀ w₀) i τ t c cut p Δ.card R₀ μ (b i)) (H₀ : ℕ) :
    (∑ n ∈ range H₀, (finrank Ω (U n):ℚ)) ≤ bill (tray F A B d₀ w₀) τ t c cut I₀ R₀ b - (c:ℚ) * saving (tray F A B d₀ w₀) I₀ := by
  obtain ⟨htop,hcop,hfull⟩ := g.free_core l hx hy
  have hp : Pivots L T den := by
    intro d w j hd
    exact Koala29.Vertical.lift_independent (d:=d) (w:=w) (j:=j) (den:=den) g.lead htop hcop
      (g.lead_bound 0) (g.top_bound 0) hfull hd hden
  exact total_pivots law l g hp reg tag hc₀ ht hc he hY hi hprice hμ U hU hon hend b hpay H₀

end Iris71.Geo.Radial.Quintic
end

end

section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {P : Ideal R} {d : ℕ} {F Q J D N : R} {G : Root F}
variable {g : Decoders} {s : K} {t Γ : Finset K} {h : ℕ}
variable {H : Raw}

def Smooth (F J D : R) (z : Fin 5 → Ω) :=
  Regular F J D z ∧ aeval z (pderiv 3 F) ≠ 0

lemma restrict_price {μ : ℚ} {X₀ : K → Fin 2 → Ω} (hc : PointPrice X₀ t μ)
    (hs : Γ ⊆ t) : PointPrice X₀ Γ μ := by
  intro f hf hμ
  exact (sum_le_sum_of_subset_of_nonneg hs (by intros;split <;> norm_num)).trans (hc f hf hμ)

/-- Add the first label derivative to the exceptional equation, so that
removing the plane costs only two pole powers at every other point. -/
theorem nonsmooth_bound (q : PlaneLaw P F d) (p : InGraph P F H) (h : TwoLight P)
    (l : Law F (jetH H) (topH H) (botH H) G)
    (hx : planeX F = 5) (hy : planeY F = 1)
    (ha : 0 < planeA F) (ha' : planeA F ≤ 11000) :
    ∃ f : MvPolynomial (Fin 2) Ω, f ≠ 0 ∧
      degreeOf 0 f ≤ 8*(planeA F+p7000*planeB F) ∧ degreeOf 1 f ≤ 35 ∧
      ∀ z : Fin 5 → Ω, z 4 = z 3 ^ p7000 → aeval z F = 0 → aeval z (jetH H) = 0 →
        ¬Smooth F (jetH H) (botH H) z → f ∈ thick ![z 3,z 0] 1 := by
  have hn : pderiv 3 F ≠ 0 := by
    apply pderiv_ne_zero_of_natCast_ne_zero
    change (planeA F:Ω) ≠ 0
    rw [Ne,CharP.cast_eq_zero_iff Ω p7000]
    exact fun hz => (show planeA F < p7000 by unfold p7000;omega).not_ge (Nat.le_of_dvd ha hz)
  have hp : ¬ F ∣ exceptionEq F (topH H) (botH H) * pderiv 3 F := by
    intro hh
    have := (l.prime.dvd_or_dvd hh).resolve_left (exception_proper q p h l)
    exact (partial_smaller hn).not_ge (totalDegree_le_of_dvd_of_isDomain this hn)
  have he := freeW_mul l.exception_free (deriv_free l.free 3)
  have hd := l.exception_dims.mul ((dims_plane l.free).partial 3)
  rw [hx,hy] at hd
  obtain ⟨f,hf,hb,ho⟩ := meet_polynomial l.prime l.free l.balance.positive l.balance.ordered
    he hp hd (by decide)
  have h₁ : degreeOf 1 f ≤ 8 * planeA F := (hb 1).trans_eq (by
    simp [widths,hy]; ring)
  have h₂ : degreeOf 2 f ≤ 8 * planeB F := (hb 2).trans_eq (by
    simp [widths,hy]; ring)
  obtain ⟨h₀,hh,hy'⟩ := collapse_bounds hf (h₁.trans_lt (show 8 * planeA F < p7000 by unfold p7000;omega))
  refine ⟨_,h₀,hh.trans ?_,hy'.trans ((hb 0).trans_eq ?_),?_⟩
  · exact (Nat.add_le_add h₁ (Nat.mul_le_mul_left _ h₂)).trans_eq (by ring)
  · simp [widths,hx,hy]
  intro z hz hx' hj he'
  apply collapse_order hz (ho z hx' ?_)
  rw [map_mul]
  by_cases hreg : Regular F (jetH H) (botH H) z
  · exact mul_eq_zero_of_right _ (by by_contra hs;exact he' ⟨hreg,hs⟩)
  exact mul_eq_zero_of_left (exception_zero p l hx' hj hreg) _

theorem nonsmooth_price {μ : ℚ} (price : PointPrice (pair g s) t μ)
    (hμ : 0 ≤ μ) (hr : μ*35 ≤ 1/100)
    (hs : Γ ⊆ t) (q : PlaneLaw P F d) (p : InGraph P F H)
    (l : Law F (jetH H) (topH H) (botH H) G) (light : TwoLight P)
    (on₀ : On g s P Γ) (nz : ∀ z ∈ Γ, ¬Smooth F (jetH H) (botH H) (point g s z))
    (hx : planeX F = 5) (hy : planeY F = 1)
    (ha : 0 < planeA F) (ha' : planeA F ≤ 11000) (hb : 0 < planeB F) :
    (Γ.card:ℚ) ≤ 2900*p7000*planeB F := by
  obtain ⟨f,hf,he,hd,hz⟩ := nonsmooth_bound q p light l hx hy ha ha'
  have hc := repeat_bound (d:=35) (m:=1) (e:=8*(planeA F+p7000*planeB F))
    (u:=1/100) (pair_injective g s).injOn (restrict_price price hs) hμ (by decide) (by norm_num)
    (by simpa using hr) hf he hd
    (fun z he => hz _ (seeds_eq g s z) (on₀ z he F q.mem) (on₀ z he (jetH H) p.graph.law) (nz z he))
  have hu : cost (1/100) ≤ 9 := by norm_num [cost]
  have hk := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (show (0:ℚ) ≤ 35 by norm_num))
    (show (0:ℚ) ≤ 8*((planeA F:ℚ)+p7000*planeB F) by positivity)
  have ha₁ : (planeA F:ℚ) ≤ 11000 := by exact_mod_cast ha'
  have hb₁ : 1 ≤ (planeB F:ℚ) := by exact_mod_cast hb
  push_cast at hc
  norm_num [p7000] at hk hc ⊢
  linarith only [hk,hc,ha₁,hb₁]

end Iris71.Geo.Radial
end
end

section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ : Finset K}
variable {d A B τ t c d₀ w₀ cut R₀ I₀ M : ℕ} {μ : ℚ}

/-- A rank surplus excludes any system with at least M regular labels. The
exceptional labels pay a separate term linear in the second tag degree. -/
theorem bound (l : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hx : planeX F = 5) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 11000) (hb : 0 < planeB F) (on₀ : On g s P Γ)
    (hprice : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*35 ≤ 1/100)
    (hc₀ : 0 < c) (ht : t ≤ c) (hc : c ≤ τ)
    (U : ℕ → System) (hU : ∀ n, U n ≤ bin (tray F A B d₀ w₀) 0 0)
    (hon : ∀ n, ∀ v ∈ U n, ∀ z ∈ Γ, WOrd (jetWeights τ t c) (point g s z) v (n+1))
    (hend : bin (tray F A B d₀ w₀) I₀ 0 = ⊥) (b : ℕ → ℕ → ℕ → ℚ)
    (hpay : ∀ i < I₀, Pricing (tray F A B d₀ w₀) i τ t c cut p7000 M R₀ μ (b i)) (H₀ : ℕ)
    (hsurplus : bill (tray F A B d₀ w₀) τ t c cut I₀ R₀ b < ∑ n ∈ range H₀, (finrank Ω (U n):ℚ)) :
    Γ.card < M + 2900*p7000*planeB F := by
  obtain ⟨G,law⟩ := make_law l graph (by omega)
  letI : Fact (Irreducible (plane F)) := ⟨law.irred⟩
  let ok (z : K) := Smooth F (jetH H) (botH H) (point g s z)
  let good := Γ.filter ok
  let bad := Γ.filter fun z => ¬ok z
  have hbad' := nonsmooth_price hprice hμ hr (show bad ⊆ Γ from filter_subset _ _) l graph
    law light (fun z hz => on₀ z (mem_filter.mp hz).1) (fun z hz => (mem_filter.mp hz).2) hx hy ha ha' hb
  have hbad : bad.card ≤ 2900*p7000*planeB F := by exact_mod_cast hbad'
  have hcount : good.card + bad.card = Γ.card := card_filter_add_card_filter_not ok
  by_contra! hh
  obtain ⟨Δ,hsub,hcard⟩ := exists_subset_card_eq (show M ≤ good.card by omega)
  have hΓ : Δ ⊆ Γ := hsub.trans (filter_subset _ _)
  have hok (z : K) (hz : z ∈ Δ) : Smooth F (jetH H) (botH H) (point g s z) :=
    (mem_filter.mp (hsub hz)).2
  apply hsurplus.not_ge
  exact total (Z₅:=point g s) (Y₂:=pair g s) (p:=p7000) law l graph hx hy
    (fun z hz => (hok z hz).1) (fun z hz => (hok z hz).2) hc₀ ht hc (fun z _ => seeds_eq g s z)
    (fun z _ => rfl) (pair_injective g s).injOn (restrict_price hprice hΓ) hμ U hU
    (fun n v hv z hz => hon n v hv z (hΓ hz)) hend b (by rw [hcard];exact hpay) H₀
end Iris71.Geo.Radial.Quintic
end
end


section


set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
namespace Koala7000.Plucker
noncomputable section
open Polynomial MvPolynomial Finset
open Koala7000.TriNodeRank (TriSupport triCount LocalJet localShear localTrunc coeff_localTrunc)
open Koala6971.Order2 (TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul)
open K1_14_1 (otherBlock)
open K1_14_1_7 (Seed SeedFrac Exponent residue)
open scoped Polynomial BigOperators
section LocalHasseY
variable {F : Type} [Field F]

open scoped Classical

def discard (w L q k : ℕ) (ji : ℕ × ℕ) : Prop :=
  k < w ∨ q + k + ji.1 < w + L
instance discardDec (w L q k : ℕ) (ji : ℕ × ℕ) : Decidable (discard w L q k ji) := by
  unfold discard; infer_instance

def thinRows (w t u L q k : ℕ) :=
  ((((Finset.range (min q t + 1)) ×ˢ (Finset.range (u + 1))).filter
    (fun ji => ji.2 ≤ ji.1 ∧ ji.1 + ji.2 ≤ w ∧ w ≤ k + ji.1 + ji.2 ∧ k + ji.1 + ji.2 < w + L)).filter
    (discard w L q k)).card

def thinCount (w t u L q k : ℕ) := cCount w t u L q k - thinRows w t u L q k

/-- The shear rows of a fixed second index are multiples of one binomial row. -/
theorem shear_factor (q j i y h : ℕ) (hi : i ≤ y) :
    shearCoeff (F:=F) q j i y h =
      (-1:F)^(y-i) * ((y+h-i).choose h:F) * ((q-j).choose (y+h-i):F) := by
  have he := Nat.choose_mul (n:=q-j) (k:=y+h-i) (s:=h) (by omega)
  rw [show y+h-i-h = y-i by omega] at he
  rw [shearCoeff,if_pos hi,mul_assoc,← Nat.cast_mul,← he,Nat.cast_mul]
  ring

/-- If derivatives of order r lose two powers of the local parameter,
only rows of total order below the cutoff need to be eliminated. -/
theorem exists_thin_kernel (w t u L g q k : ℕ) :
    let cols := ((Finset.range (min q t + 1)) ×ˢ (Finset.range (u + 1))).filter
      (fun ji => ji.2 ≤ ji.1 ∧ ji.1 + ji.2 ≤ w ∧ w ≤ k + ji.1 + ji.2 ∧ k + ji.1 + ji.2 < w + L)
    ∃ v : Fin (thinCount w t u L q k) → (cols → F),
      LinearIndependent F v ∧
      ∀ idx : Fin (thinCount w t u L q k), ∀ r ≤ g,
        localTrunc F (L-2*r) (localShear F (hasseY r
          (∑ ji : cols, v idx ji •
            MvPolynomial.monomial (jetMon3 (q - ji.1.1) (ji.1.1 - ji.1.2) ji.1.2)
              (Polynomial.monomial (k + ji.1.1 + ji.1.2 - w) (1 : F))))) = 0 := by
  classical
  set cols := ((Finset.range (min q t + 1)) ×ˢ (Finset.range (u + 1))).filter
    (fun ji => ji.2 ≤ ji.1 ∧ ji.1 + ji.2 ≤ w ∧ w ≤ k + ji.1 + ji.2 ∧ k + ji.1 + ji.2 < w + L)
  let rows := cols.filter (discard w L q k)
  let active (i : ℕ) := ∃ ji ∈ cols, ji.2 = i ∧ ¬ discard w L q k ji
  let mat (x : cols) (z : rows) : F :=
    if active z.1.2 then
      if x.1.2 = z.1.2 then ((q-x.1.1).choose (z.1.1-z.1.2):F) else 0
    else if x.1 = z.1 then 1 else 0
  let Φ : (cols → F) →ₗ[F] (rows → F) :=
    { toFun := fun c z => ∑ ji : cols, c ji * mat ji z
      map_add' := fun c1 c2 => by ext z; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun s c => by ext z; simp [mul_assoc, Finset.mul_sum] }
  have hker_dim : thinCount w t u L q k ≤ Module.finrank F (LinearMap.ker Φ) := by
    have hnull := Φ.finrank_range_add_finrank_ker
    rw [Module.finrank_pi, Fintype.card_coe] at hnull
    have hrg : Module.finrank F (LinearMap.range Φ) ≤ rows.card := by
      refine (LinearMap.range Φ).finrank_le.trans ?_
      rw [Module.finrank_pi, Fintype.card_coe]
    change cols.card - rows.card ≤ Module.finrank F (LinearMap.ker Φ)
    omega
  let b := Module.finBasis F (LinearMap.ker Φ)
  let emb : Fin (thinCount w t u L q k) → Fin (Module.finrank F (LinearMap.ker Φ)) := Fin.castLE hker_dim
  let v : Fin (thinCount w t u L q k) → (cols → F) := fun idx => (b (emb idx)).1
  refine ⟨v, ?_, ?_⟩
  · have hli1 : LinearIndependent F (fun idx : Fin (thinCount w t u L q k) => b (emb idx)) :=
      b.linearIndependent.comp emb (Fin.castLE_injective hker_dim)
    exact hli1.map' (LinearMap.ker Φ).subtype (Submodule.ker_subtype _)
  · intro idx r hrg
    have hmem : v idx ∈ LinearMap.ker Φ := (b (emb idx)).2
    have hΦ0 (z : rows) : ∑ ji : cols, v idx ji * mat ji z = 0 :=
      congrFun (LinearMap.mem_ker.mp hmem) z
    have vanish (ji : cols) (h : ¬active ji.1.2) : v idx ji = 0 := by
      have ht : discard w L q k ji.1 := by
        by_contra hu
        exact h ⟨_,ji.property,rfl,hu⟩
      let z : rows := ⟨ji.1,mem_filter.mpr ⟨ji.2,ht⟩⟩
      have he := hΦ0 z
      simp only [mat,z,if_neg h] at he
      rw [sum_eq_single ji] at he
      · simpa using he
      · intro x _ hx
        rw [if_neg (fun e => hx (Subtype.ext e)),mul_zero]
      · simp
    have shear_zero (y h : ℕ) (hh : y+h+q+k < w+L) :
        ∑ ji : cols, v idx ji * shearCoeff (F:=F) q ji.1.1 ji.1.2 y h = 0 := by
      let f (ji : cols) := v idx ji * shearCoeff (F:=F) q ji.1.1 ji.1.2 y h
      have part (ji : cols) : f ji = ∑ i ∈ range (u+1), if ji.1.2 = i then f ji else 0 := by
        have hx := ji.property
        simp only [cols,mem_filter,mem_product,mem_range] at hx
        simp [hx.1.2]
      change ∑ ji, f ji = 0
      conv_lhs => arg 2; ext i; rw [part i]
      rw [sum_comm]
      apply sum_eq_zero
      intro i hi
      by_cases ht : i ≤ y
      · by_cases ha : active i
        · obtain ⟨z,hz,hzi,hzd⟩ := ha
          have hv : active i := ⟨z,hz,hzi,hzd⟩
          simp only [cols,mem_filter,mem_product,mem_range] at hz
          unfold discard at hzd
          have hs : (y+h,i) ∈ rows := by
            simp only [rows,cols,mem_filter,mem_product,mem_range,discard]
            omega
          let rr : rows := ⟨_,hs⟩
          have hc := hΦ0 rr
          let p : F := (-1)^(y-i) * ((y+h-i).choose h:F)
          refine Eq.trans ?_ (show p * (∑ ji : cols, v idx ji * mat ji rr) = 0 by rw [hc,mul_zero])
          rw [mul_sum]
          apply sum_congr rfl
          intro ji _
          simp only [mat,rr,if_pos hv,f]
          by_cases he : ji.1.2 = i
          · rw [if_pos he,if_pos he,he,shear_factor _ _ _ _ _ ht]
            unfold p;ring
          rw [if_neg he,if_neg he,mul_zero,mul_zero]
        · apply sum_eq_zero
          intro ji _
          split
          next he =>
            have hi' : ¬active ji.1.2 := by rwa [he]
            simp [f,vanish ji hi']
          rfl
      · apply sum_eq_zero
        intro ji _
        split
        next he => simp [f,shearCoeff,he,ht]
        rfl
    apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro d
    rw [coeff_localTrunc]
    simp only [MvPolynomial.coeff_zero, Pi.zero_apply, Polynomial.coeff_zero]
    split_ifs with hdL
    · let shearL : LocalJet F →ₗ[F] LocalJet F := ((localShear F).restrictScalars F).toLinearMap
      change ((shearL (hasseY r (∑ ji : cols, _))).coeff e).coeff d = 0
      rw [map_sum, map_sum, MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
      by_cases hact : e 0 + e 1 + e 2 + r = q ∧ d + w + 3 * r = q + k + e 2 + 2 * (e 0 + r)
      · have hyh := shear_zero (e 2) (e 0+r) (by omega)
        have hterm (ji : cols) :
            ((shearL (hasseY r (v idx ji •
              MvPolynomial.monomial (jetMon3 (q - ji.1.1) (ji.1.1 - ji.1.2) ji.1.2)
                (Polynomial.monomial (k + ji.1.1 + ji.1.2 - w) (1 : F))))).coeff e).coeff d =
            ((e 0 + r).choose r : F) * (v idx ji * shearCoeff (F := F) q ji.1.1 ji.1.2 (e 2) (e 0 + r)) := by
          have hji := ji.2
          simp only [cols, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hji
          rw [map_smul, map_smul, MvPolynomial.coeff_smul, Polynomial.coeff_smul, smul_eq_mul]
          change v idx ji * ((localShear F (hasseY r _)).coeff e).coeff d = _
          rw [coeff_localShear_hasseY_monomial q ji.1.1 ji.1.2 (k + ji.1.1 + ji.1.2 - w) r
              hji.2.1 (by omega) e d]
          by_cases hrj : r ≤ q - ji.1.1
          · by_cases hie : ji.1.2 ≤ e 2
            · rw [if_pos ⟨hact.1, by omega, hie⟩]; ring
            · rw [if_neg (fun h => hie h.2.2), mul_zero]
              simp only [shearCoeff, if_neg hie, mul_zero]
          · have hsc0 : shearCoeff (F := F) q ji.1.1 ji.1.2 (e 2) (e 0 + r) = 0 := by
              simp only [shearCoeff]
              split_ifs
              · rw [Nat.choose_eq_zero_of_lt (by omega : q - ji.1.1 < e 0 + r)]; simp
              · rfl
            rw [hsc0, mul_zero, mul_zero, mul_zero, ite_self, mul_zero]
        simp_rw [hterm, ← Finset.mul_sum]
        rw [hyh, mul_zero]
      · apply Finset.sum_eq_zero; intro ji _
        have hji := ji.2
        simp only [cols, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hji
        rw [map_smul, map_smul, MvPolynomial.coeff_smul, Polynomial.coeff_smul, smul_eq_mul]
        change v idx ji * ((localShear F (hasseY r _)).coeff e).coeff d = 0
        rw [coeff_localShear_hasseY_monomial q ji.1.1 ji.1.2 (k + ji.1.1 + ji.1.2 - w) r
            hji.2.1 (by omega) e d]
        by_cases hrj : r ≤ q - ji.1.1
        · rw [if_neg (fun hc => hact ⟨hc.1, by omega⟩), mul_zero]
        · have hsc0 : shearCoeff (F := F) q ji.1.1 ji.1.2 (e 2) (e 0 + r) = 0 := by
            simp only [shearCoeff]
            split_ifs
            · rw [Nat.choose_eq_zero_of_lt (by omega : q - ji.1.1 < e 0 + r)]; simp
            · rfl
          rw [hsc0, mul_zero, ite_self, mul_zero]
    · rfl
end LocalHasseY
end
end Koala7000.Plucker
end

end

section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.


set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
namespace Koala7000.Plucker
noncomputable section
open Polynomial MvPolynomial Finset
open Koala7000.TriNodeRank (TriSupport triCount LocalJet localShear localTrunc coeff_localTrunc)
open Koala6971.Order2 (TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul)
open K1_14_1 (otherBlock)
open K1_14_1_7 (Seed SeedFrac Exponent residue)
open scoped Polynomial BigOperators
section SimplePoleKerSec
variable {F : Type} [Field F]
theorem thin_centered_mem_ker (i : Fin 2) (B L D g : ℕ) (a b c' : F) (hb : b ≠ 0)
    {ι : Type*} [Fintype ι] (V : ι → LocalJet F)
    (hVD : ∀ m, ∀ e ∈ (V m).support, e 0 ≤ D)
    (hVker : ∀ m, ∀ r ≤ g, localTrunc F (L-2*r) (localShear F (hasseY r (V m))) = 0)
    (q : ι → Polynomial F)

    (polyEntry : (Fin 3 →₀ ℕ) → ℕ → Polynomial F)
    (hdeg : ∀ e a, (polyEntry e a).natDegree ≤ B)
    (Q : TrueSource2 F)
    (hQ_coeff : ∀ e aX, ((Q.coeff e).coeff aX) = embedUnivarSeed i (mobiusHomog B a b c' (polyEntry e aX)))
    (hQ_eval : ∀ (R : Type) [CommRing R] [Algebra F R] (u : R) (y z v : R) (base : Polynomial F →+* R),
      (∀ s : F, base (Polynomial.C s) = algebraMap F R s) →
      (∑ e ∈ Q.support, ∑ k ∈ (Q.coeff e).support,
        Polynomial.aeval u (polyEntry e k) * base (Polynomial.monomial k 1) * y ^ e 0 * z ^ e 1 * v ^ e 2) =
      ∑ m : ι, Polynomial.aeval u (q m) * MvPolynomial.eval₂Hom base ![y - u, z, v] (V m)) :
    ∀ r ≤ g,
      (MvPolynomial.C (Polynomial.X ^ (L-2*r)) : JetPolys2 (SeedFrac F)) ∣
        forward2Gen Polynomial.X (Polynomial.C (residue i a b c')) (sourceHasse2Gen i r Q) := by
  classical

  let SF := SeedFrac F
  letI : Field SF := inferInstanceAs (Field (SeedFrac F))
  let JR := JetPolys2 SF
  letI : CommRing JR := inferInstanceAs (CommRing (JetPolys2 (SeedFrac F)))
  let inc : F →+* SF := algebraMap F SF
  let zi : SF := algebraMap (Seed F) SF (MvPolynomial.X i)
  let u0 : SF := inc b + inc c' * zi
  have hu0 : u0 ≠ 0 := by
    have hpoly : (MvPolynomial.C b + MvPolynomial.C c' * MvPolynomial.X i : Seed F) ≠ 0 := by
      intro h
      have hv := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : F))) h
      simp at hv; exact hb hv
    intro hz
    apply hpoly
    apply IsFractionRing.injective (Seed F) SF
    rw [map_zero]; convert hz using 1
    simp only [u0, inc, zi, map_add, map_mul, IsScalarTower.algebraMap_apply F (Seed F) SF,
      MvPolynomial.algebraMap_eq]

  let ratio : SF := -(inc c') * u0⁻¹
  let invPoly : Polynomial SF :=
    ∑ k ∈ Finset.range (g + 1), Polynomial.C (u0⁻¹ * ratio ^ k) * Polynomial.X ^ k
  have hinv_mod :
      (Polynomial.C u0 + Polynomial.C (inc c') * Polynomial.X) * invPoly =
        1 - Polynomial.C (ratio ^ (g + 1)) * Polynomial.X ^ (g + 1) := by
    have h1 : Polynomial.C u0 + Polynomial.C (inc c') * Polynomial.X =
        Polynomial.C u0 * (1 - Polynomial.C ratio * Polynomial.X) := by
      have hmul_u0 : Polynomial.C u0 * Polynomial.C ratio = -Polynomial.C (inc c') := by
        rw [← map_mul, show u0 * ratio = -(inc c') from by
          dsimp only [ratio]; rw [mul_left_comm, mul_inv_cancel₀ hu0, mul_one]]
        rw [map_neg]
      calc Polynomial.C u0 + Polynomial.C (inc c') * Polynomial.X
          = Polynomial.C u0 - (-Polynomial.C (inc c')) * Polynomial.X := by ring
        _ = Polynomial.C u0 - (Polynomial.C u0 * Polynomial.C ratio) * Polynomial.X := by rw [hmul_u0]
        _ = Polynomial.C u0 * (1 - Polynomial.C ratio * Polynomial.X) := by ring
    have h2 : invPoly = Polynomial.C u0⁻¹ * ∑ k ∈ Finset.range (g + 1), (Polynomial.C ratio * Polynomial.X) ^ k := by
      unfold invPoly
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      rw [map_mul, map_pow, mul_pow]; ring
    rw [h1, h2]
    have hgeom : (1 - Polynomial.C ratio * Polynomial.X) *
        (∑ k ∈ Finset.range (g + 1), (Polynomial.C ratio * Polynomial.X) ^ k) =
        1 - (Polynomial.C ratio * Polynomial.X) ^ (g + 1) := by
      calc (1 - Polynomial.C ratio * Polynomial.X) * ∑ k ∈ Finset.range (g + 1), (Polynomial.C ratio * Polynomial.X) ^ k
          = (∑ k ∈ Finset.range (g + 1), (Polynomial.C ratio * Polynomial.X) ^ k) *
              (1 - Polynomial.C ratio * Polynomial.X) := mul_comm _ _
        _ = 1 - (Polynomial.C ratio * Polynomial.X) ^ (g + 1) := geom_sum_mul_neg _ _
    calc Polynomial.C u0 * (1 - Polynomial.C ratio * Polynomial.X) *
            (Polynomial.C u0⁻¹ * ∑ k ∈ Finset.range (g + 1), (Polynomial.C ratio * Polynomial.X) ^ k)
        = (Polynomial.C u0 * Polynomial.C u0⁻¹) *
            ((1 - Polynomial.C ratio * Polynomial.X) * ∑ k ∈ Finset.range (g + 1), (Polynomial.C ratio * Polynomial.X) ^ k) := by ring
      _ = 1 * (1 - (Polynomial.C ratio * Polynomial.X) ^ (g + 1)) := by
          rw [← map_mul, mul_inv_cancel₀ hu0, map_one, hgeom]
      _ = 1 - Polynomial.C (ratio ^ (g + 1)) * Polynomial.X ^ (g + 1) := by
          rw [one_mul, mul_pow, ← map_pow]

  let c0 : SF := residue i a b c'
  have hc0_eq : c0 = inc a * zi * u0⁻¹ := by
    unfold c0 residue
    simp only [inc, zi, u0, div_eq_mul_inv]
    rfl
  let cEps : Polynomial SF :=
    (Polynomial.C (inc a * zi) + Polynomial.C (inc a) * Polynomial.X) * invPoly
  have hcEps0 : cEps.coeff 0 = c0 := by
    simp only [cEps, invPoly, Polynomial.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_zero,
      mul_zero, add_zero, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single 0]
    · simp [hc0_eq, mul_assoc]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h'; exact (h' (Finset.mem_range.mpr (Nat.zero_lt_succ _))).elim

  let Δ : Polynomial SF := Polynomial.C c0 - cEps
  have hX_dvd_Δ : Polynomial.X ∣ Δ := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_C_zero, hcEps0, sub_self]

  let sfToJR : SF →+* JR := (MvPolynomial.C (R := Polynomial SF)).comp Polynomial.C
  let liftJR : Polynomial SF →+* Polynomial JR := Polynomial.mapRingHom sfToJR

  let Y0 : JR := MvPolynomial.C Polynomial.X * MvPolynomial.X 0 + MvPolynomial.C (Polynomial.C c0)
  let Y1 : JR := MvPolynomial.C Polynomial.X * MvPolynomial.X 1 + MvPolynomial.X 0
  let Y2 : JR := MvPolynomial.C Polynomial.X * MvPolynomial.X 2 + MvPolynomial.X 1

  let seedShift : Seed F →+* Polynomial SF :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp inc)
      (fun j => if j = i then Polynomial.C zi + Polynomial.X else Polynomial.C (algebraMap (Seed F) SF (MvPolynomial.X j)))
  have hseedShift_coeff (s : Seed F) (r : ℕ) :
      (seedShift s).coeff r = algebraMap (Seed F) SF (K1_14_1_3.seedCoeff (R := F) i r s) := by

    have hcomp : seedShift = (Polynomial.mapRingHom (algebraMap (Seed F) SF)).comp (K1_14_1_3.translation i).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [seedShift, K1_14_1_3.translation, inc, IsScalarTower.algebraMap_apply F (Seed F) SF,
          MvPolynomial.algebraMap_eq]
      · intro j
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          seedShift, K1_14_1_3.translation, MvPolynomial.eval₂Hom_X', MvPolynomial.aeval_X,
          Polynomial.coe_mapRingHom]
        split_ifs with hji
        · subst hji; simp [zi]
        · simp
    rw [hcomp, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
    rfl

  let FQ : Polynomial JR :=
    ∑ e ∈ Q.support, ∑ k ∈ (Q.coeff e).support,
      liftJR (seedShift ((Q.coeff e).coeff k)) *
        Polynomial.C (MvPolynomial.C (Polynomial.monomial k (1 : SF)) * Y0 ^ e 0 * Y1 ^ e 1 * Y2 ^ e 2)

  have hFQ_coeff (r : ℕ) :
      FQ.coeff r = forward2Gen Polynomial.X (Polynomial.C c0) (sourceHasse2Gen i r Q) := by
    rw [show FQ.coeff r = ∑ e ∈ Q.support, ∑ k ∈ (Q.coeff e).support,
        sfToJR ((seedShift ((Q.coeff e).coeff k)).coeff r) *
          (MvPolynomial.C (Polynomial.monomial k (1 : SF)) * Y0 ^ e 0 * Y1 ^ e 1 * Y2 ^ e 2) from by
      simp only [FQ, Polynomial.finsetSum_coeff, liftJR, Polynomial.coe_mapRingHom]
      apply Finset.sum_congr rfl; intro e _
      apply Finset.sum_congr rfl; intro k _
      rw [Polynomial.coeff_mul_C, Polynomial.coeff_map]]

    conv_rhs =>
      rw [show sourceHasse2Gen i r Q = ∑ e ∈ Q.support, MvPolynomial.monomial e
        (∑ k ∈ (Q.coeff e).support, Polynomial.monomial k (K1_14_1_3.seedCoeff (R := F) i r ((Q.coeff e).coeff k))) from rfl]
      rw [map_sum]
    apply Finset.sum_congr rfl; intro e _
    rw [forward_constant_monomial, Polynomial.map_sum, map_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k _
    rw [hseedShift_coeff, Polynomial.map_monomial]
    change MvPolynomial.C (Polynomial.C ((algebraMap (Seed F) SF) ((K1_14_1_3.seedCoeff i r) ((Q.coeff e).coeff k)))) *
        (MvPolynomial.C (Polynomial.monomial k (1 : SF)) * Y0 ^ e 0 * Y1 ^ e 1 * Y2 ^ e 2) = _
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← map_mul MvPolynomial.C, Polynomial.C_mul_monomial, mul_one]

  let linDen : Polynomial SF := Polynomial.C u0 + Polynomial.C (inc c') * Polynomial.X
  have hmod_entry (p : Polynomial F) (hp : p.natDegree ≤ B) :
      Polynomial.X ^ (g + 1) ∣
        seedShift (embedUnivarSeed i (mobiusHomog B a b c' p)) -
          linDen ^ B * Polynomial.aeval cEps (p.map (Polynomial.C.comp inc)) := by

    have hshift_eval (q : Polynomial F) :
        seedShift (embedUnivarSeed i q) = Polynomial.aeval (Polynomial.C zi + Polynomial.X) (q.map (Polynomial.C.comp inc)) := by
      induction q using Polynomial.induction_on' with
      | add q1 q2 h1 h2 =>
        rw [show embedUnivarSeed i (q1 + q2) = embedUnivarSeed i q1 + embedUnivarSeed i q2 from map_add _ _ _,
          map_add, Polynomial.map_add, map_add, h1, h2]
      | monomial k s =>
        simp [embedUnivarSeed, seedShift, Polynomial.aeval_monomial, Polynomial.map_monomial]
    rw [hshift_eval, mobiusHomog]
    have hlin_cEps : Polynomial.X ^ (g + 1) ∣
        (Polynomial.C (inc a) * (Polynomial.C zi + Polynomial.X)) - linDen * cEps := by
      have heq : (Polynomial.C (inc a) * (Polynomial.C zi + Polynomial.X)) - linDen * cEps =
          (Polynomial.C (inc a * zi) + Polynomial.C (inc a) * Polynomial.X) *
            (Polynomial.C (ratio ^ (g + 1)) * Polynomial.X ^ (g + 1)) := by
        have hmul : linDen * cEps = (Polynomial.C (inc a * zi) + Polynomial.C (inc a) * Polynomial.X) *
            (linDen * invPoly) := by dsimp only [cEps]; ring
        rw [hmul, hinv_mod]
        simp only [map_mul]; ring
      rw [heq]
      exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    have hpow_dvd (k : ℕ) :
        Polynomial.X ^ (g + 1) ∣
          (Polynomial.C (inc a) * (Polynomial.C zi + Polynomial.X)) ^ k - (linDen * cEps) ^ k :=
      dvd_trans hlin_cEps (sub_dvd_pow_sub_pow _ _ k)

    have hidSF (x : Polynomial SF) : algebraMap (Polynomial SF) (Polynomial SF) x = x := rfl
    have hL : Polynomial.aeval (Polynomial.C zi + Polynomial.X) ((mobiusHomog B a b c' p).map (Polynomial.C.comp inc)) =
        ∑ k ∈ Finset.range (B + 1),
          Polynomial.C (inc (p.coeff k)) * (Polynomial.C (inc a) * (Polynomial.C zi + Polynomial.X)) ^ k *
            linDen ^ (B - k) := by
      unfold mobiusHomog
      rw [Polynomial.map_sum, map_sum]
      apply Finset.sum_congr rfl; intro k _
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_C,
        Polynomial.map_X, map_mul, map_pow, map_add, Polynomial.aeval_C, Polynomial.aeval_X,
        RingHom.comp_apply, hidSF]
      have hlin_eq : Polynomial.C (inc b) + Polynomial.C (inc c') * (Polynomial.C zi + Polynomial.X) = linDen := by
        simp only [linDen, u0, map_add, map_mul]; ring
      rw [hlin_eq]
    have hR : linDen ^ B * Polynomial.aeval cEps (p.map (Polynomial.C.comp inc)) =
        ∑ k ∈ Finset.range (B + 1),
          Polynomial.C (inc (p.coeff k)) * (linDen * cEps) ^ k * linDen ^ (B - k) := by
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)]
      rw [Polynomial.map_sum, map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k hk
      rw [Finset.mem_range] at hk
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
        map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, RingHom.comp_apply, hidSF]
      have hBk : linDen ^ k * linDen ^ (B - k) = linDen ^ B := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      have hcEps_pow : cEps ^ k =
          (Polynomial.C (inc a * zi) + Polynomial.C (inc a) * Polynomial.X) ^ k * invPoly ^ k := mul_pow _ _ k
      rw [← hBk, mul_pow linDen cEps, hcEps_pow]; ring
    rw [← mobiusHomog, hL, hR, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k _ => ?_
    have : Polynomial.C (inc (p.coeff k)) * (Polynomial.C (inc a) * (Polynomial.C zi + Polynomial.X)) ^ k * linDen ^ (B - k) -
        Polynomial.C (inc (p.coeff k)) * (linDen * cEps) ^ k * linDen ^ (B - k) =
        Polynomial.C (inc (p.coeff k)) * linDen ^ (B - k) *
          ((Polynomial.C (inc a) * (Polynomial.C zi + Polynomial.X)) ^ k - (linDen * cEps) ^ k) := by ring
    rw [this]
    exact dvd_mul_of_dvd_right (hpow_dvd k) _

  let baseJR : Polynomial F →+* Polynomial JR :=
    Polynomial.C.comp (MvPolynomial.C.comp (Polynomial.mapRingHom inc))
  let F_model : Polynomial JR :=
    liftJR (linDen ^ B) *
      ∑ m : ι, Polynomial.aeval (liftJR cEps) ((q m).map (Polynomial.C.comp (sfToJR.comp inc))) *
        MvPolynomial.eval₂Hom baseJR ![Polynomial.C Y0 - liftJR cEps, Polynomial.C Y1, Polynomial.C Y2] (V m)
  have hFQ_mod : Polynomial.X ^ (g + 1) ∣ FQ - F_model := by

    let algJR : Algebra F (Polynomial JR) := (Polynomial.C.comp (sfToJR.comp inc)).toAlgebra
    letI : Algebra F (Polynomial JR) := algJR
    have hidJR (x : Polynomial JR) : algebraMap (Polynomial JR) (Polynomial JR) x = x := rfl
    have hbaseF : ∀ s : F, baseJR (Polynomial.C s) = algebraMap F (Polynomial JR) s := fun s => by
      change Polynomial.C (MvPolynomial.C (Polynomial.map inc (Polynomial.C s))) =
        Polynomial.C (MvPolynomial.C (Polynomial.C (inc s)))
      rw [Polynomial.map_C]
    have heval := hQ_eval (Polynomial JR) (liftJR cEps) (Polynomial.C Y0) (Polynomial.C Y1) (Polynomial.C Y2) baseJR hbaseF
    have hFmodel_eq : F_model =
        ∑ e ∈ Q.support, ∑ k ∈ (Q.coeff e).support,
          liftJR (linDen ^ B * Polynomial.aeval cEps ((polyEntry e k).map (Polynomial.C.comp inc))) *
            Polynomial.C (MvPolynomial.C (Polynomial.monomial k (1 : SF)) * Y0 ^ e 0 * Y1 ^ e 1 * Y2 ^ e 2) := by
      have hidSF (x : Polynomial SF) : algebraMap (Polynomial SF) (Polynomial SF) x = x := rfl
      have haeval_lift (p : Polynomial F) :
          Polynomial.aeval (liftJR cEps) p = liftJR (Polynomial.aeval cEps (p.map (Polynomial.C.comp inc))) := by
        induction p using Polynomial.induction_on' with
        | add p1 p2 h1 h2 => simp [h1, h2]
        | monomial k s =>
          simp only [Polynomial.aeval_monomial, Polynomial.map_monomial, map_mul, map_pow,
            Polynomial.aeval_C, Polynomial.aeval_X, RingHom.comp_apply, hidSF]
          have : algebraMap F (Polynomial JR) s = liftJR (Polynomial.C (inc s)) := by
            change Polynomial.C (MvPolynomial.C (Polynomial.C (inc s))) = Polynomial.map sfToJR (Polynomial.C (inc s))
            rw [Polynomial.map_C]; rfl
          rw [this]
      have haeval_q (m : ι) :
          Polynomial.aeval (liftJR cEps) ((q m).map (Polynomial.C.comp (sfToJR.comp inc))) =
            Polynomial.aeval (liftJR cEps) (q m) := by
        induction q m using Polynomial.induction_on' with
        | add p1 p2 h1 h2 => rw [Polynomial.map_add, map_add, map_add, h1, h2]
        | monomial k s =>
          simp only [Polynomial.map_monomial, Polynomial.aeval_monomial, map_mul, map_pow,
            Polynomial.aeval_C, Polynomial.aeval_X, RingHom.comp_apply, hidJR]
          rfl
      dsimp only [F_model]
      simp_rw [haeval_q, ← heval, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro e _
      apply Finset.sum_congr rfl; intro k _
      rw [haeval_lift, map_mul]
      have hmonk : baseJR (Polynomial.monomial k (1 : F)) =
          Polynomial.C (MvPolynomial.C (Polynomial.monomial k (1 : SF))) := by
        change Polynomial.C (MvPolynomial.C (Polynomial.map inc (Polynomial.monomial k (1 : F)))) = _
        rw [Polynomial.map_monomial, map_one]
      rw [hmonk]
      simp only [← map_pow Polynomial.C, map_mul Polynomial.C]
      ring
    rw [hFmodel_eq]
    dsimp only [FQ]
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun e _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k _ => ?_
    rw [← sub_mul, ← map_sub, hQ_coeff e k]
    have hdvd1 := map_dvd liftJR (hmod_entry (polyEntry e k) (hdeg e k))
    have hXmap : liftJR (Polynomial.X ^ (g + 1)) = Polynomial.X ^ (g + 1) := by
      simp [liftJR]
    rw [hXmap] at hdvd1
    exact dvd_mul_of_dvd_left hdvd1 _

  have hY0_sub : Polynomial.C Y0 - liftJR cEps =
      Polynomial.C (MvPolynomial.C Polynomial.X * MvPolynomial.X 0) + liftJR Δ := by
    have hC0 : liftJR (Polynomial.C c0) = Polynomial.C (MvPolynomial.C (Polynomial.C c0)) := by
      change Polynomial.map sfToJR (Polynomial.C c0) = _
      rw [Polynomial.map_C]; rfl
    have hΔ : liftJR Δ = Polynomial.C (MvPolynomial.C (Polynomial.C c0)) - liftJR cEps := by
      dsimp only [Δ]; rw [map_sub, hC0]
    rw [hΔ]; dsimp only [Y0]; rw [map_add]; ring
  have hFmodel_coeff (r : ℕ) (hr : r ≤ g) :
      (MvPolynomial.C (Polynomial.X ^ (L-2*r)) : JR) ∣ F_model.coeff r := by

    have hdvd_mul (d0 : JR) (A P : Polynomial JR) (hP : ∀ t ≤ r, d0 ∣ P.coeff t) :
        ∀ t ≤ r, d0 ∣ (A * P).coeff t := by
      intro t ht
      rw [Polynomial.coeff_mul]
      refine Finset.dvd_sum fun x hx => ?_
      rw [Finset.mem_antidiagonal] at hx
      exact dvd_mul_of_dvd_right (hP x.2 (by omega)) _
    dsimp only [F_model]
    refine hdvd_mul _ _ _ (fun t ht => ?_) r le_rfl
    rw [Polynomial.finsetSum_coeff]
    refine Finset.dvd_sum fun m _ => ?_
    refine hdvd_mul _ _ _ (fun s hs => ?_) t ht

    let algJR : Algebra F (Polynomial JR) := (Polynomial.C.comp (sfToJR.comp inc)).toAlgebra
    letI : Algebra F (Polynomial JR) := algJR
    have hbaseF2 : ∀ x : F, baseJR (Polynomial.C x) = algebraMap F (Polynomial JR) x := fun x => by
      change Polynomial.C (MvPolynomial.C (Polynomial.map inc (Polynomial.C x))) =
        Polynomial.C (MvPolynomial.C (Polynomial.C (inc x)))
      rw [Polynomial.map_C]
    rw [hY0_sub, eval₂_add_hasseY baseJR hbaseF2
      (Polynomial.C (MvPolynomial.C Polynomial.X * MvPolynomial.X 0)) (liftJR Δ)
      (Polynomial.C Y1) (Polynomial.C Y2) D (V m) (hVD m)]
    rw [Polynomial.finsetSum_coeff]
    refine Finset.dvd_sum fun j _ => ?_
    by_cases hj : j ≤ r
    · have hevalC :
          MvPolynomial.eval₂Hom baseJR
            ![Polynomial.C (MvPolynomial.C Polynomial.X * MvPolynomial.X 0), Polynomial.C Y1, Polynomial.C Y2]
            (hasseY j (V m)) =
          Polynomial.C (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.mapRingHom inc))
            ![MvPolynomial.C Polynomial.X * MvPolynomial.X 0, Y1, Y2] (hasseY j (V m))) := by
        have hcomp : MvPolynomial.eval₂Hom baseJR
            ![Polynomial.C (MvPolynomial.C Polynomial.X * MvPolynomial.X 0), Polynomial.C Y1, Polynomial.C Y2] =
            Polynomial.C.comp (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Polynomial.mapRingHom inc))
              ![MvPolynomial.C Polynomial.X * MvPolynomial.X 0, Y1, Y2]) := by
          apply MvPolynomial.ringHom_ext
          · intro p
            rw [MvPolynomial.eval₂Hom_C]
            change Polynomial.C _ = Polynomial.C (MvPolynomial.eval₂Hom _ _ (MvPolynomial.C p))
            rw [MvPolynomial.eval₂Hom_C]
          · intro k
            fin_cases k
            · rw [MvPolynomial.eval₂Hom_X']
              change Polynomial.C _ = Polynomial.C (MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 0))
              rw [MvPolynomial.eval₂Hom_X']; rfl
            · rw [MvPolynomial.eval₂Hom_X']
              change Polynomial.C _ = Polynomial.C (MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 1))
              rw [MvPolynomial.eval₂Hom_X']; rfl
            · rw [MvPolynomial.eval₂Hom_X']
              change Polynomial.C _ = Polynomial.C (MvPolynomial.eval₂Hom _ _ (MvPolynomial.X 2))
              rw [MvPolynomial.eval₂Hom_X']; rfl
        exact RingHom.congr_fun hcomp (hasseY j (V m))
      have hY1 : Y1 = MvPolynomial.X 0 + MvPolynomial.C Polynomial.X * MvPolynomial.X 1 := add_comm _ _
      have hY2 : Y2 = MvPolynomial.X 1 + MvPolynomial.C Polynomial.X * MvPolynomial.X 2 := add_comm _ _
      rw [hevalC, hY1, hY2, Polynomial.coeff_mul_C]
      refine dvd_mul_of_dvd_right (dvd_trans ?_ (fwdX_C_dvd_of_localTrunc_zero inc (L-2*j) (hasseY j (V m)) (hVker m j (hj.trans hr)))) _
      exact map_dvd MvPolynomial.C (pow_dvd_pow Polynomial.X (by omega))
    ·
      have hdvd_X : Polynomial.X ^ (r + 1) ∣ (liftJR Δ) ^ j := by
        have h1 : Polynomial.X ∣ liftJR Δ := by
          have := map_dvd liftJR hX_dvd_Δ
          simpa [liftJR] using this
        exact dvd_trans (pow_dvd_pow Polynomial.X (by omega : r + 1 ≤ j)) (pow_dvd_pow_of_dvd h1 j)
      obtain ⟨U, hU⟩ := dvd_mul_of_dvd_left hdvd_X
        (MvPolynomial.eval₂Hom baseJR
          ![Polynomial.C (MvPolynomial.C Polynomial.X * MvPolynomial.X 0), Polynomial.C Y1, Polynomial.C Y2]
          (hasseY j (V m)))
      rw [hU, Polynomial.coeff_X_pow_mul', if_neg (by omega)]
      exact dvd_zero _

  intro r hr
  rw [← hFQ_coeff r]
  have hdiff0 : (FQ - F_model).coeff r = 0 := by
    obtain ⟨U, hU⟩ := hFQ_mod
    rw [hU, Polynomial.coeff_X_pow_mul', if_neg (by omega)]
  have heq : FQ.coeff r = F_model.coeff r := sub_eq_zero.mp (by rwa [← Polynomial.coeff_sub])
  rw [heq]
  exact hFmodel_coeff r hr
end SimplePoleKerSec
end
end Koala7000.Plucker
end

end

section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.


set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
namespace Koala7000.Plucker
noncomputable section
open Polynomial MvPolynomial Finset
open Koala7000.TriNodeRank (TriSupport triCount LocalJet localShear localTrunc coeff_localTrunc)
open Koala6971.Order2 (TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul)
open K1_14_1 (otherBlock)
open K1_14_1_7 (Seed SeedFrac Exponent residue)
open scoped Polynomial BigOperators
section SimplePoleKerSec
variable {F : Type} [Field F]
set_option maxSynthPendingDepth 16 in
def chosenCount (w t u L _g q k : ℕ) := min (uCount w t u L 0 q k) (thinCount w t u L q k)
theorem exists_chosen_kernel (w t u L g q k : ℕ) :
    let cols := ((Finset.range (min q t + 1)) ×ˢ (Finset.range (u + 1))).filter
      (fun ji => ji.2 ≤ ji.1 ∧ ji.1 + ji.2 ≤ w ∧ w ≤ k + ji.1 + ji.2 ∧ k + ji.1 + ji.2 < w + L)
    ∃ v : Fin (chosenCount w t u L g q k) → (cols → F),
      LinearIndependent F v ∧
      ∀ idx : Fin (chosenCount w t u L g q k), ∀ r ≤ g,
        localTrunc F (L-2*r) (localShear F (hasseY r
          (∑ ji : cols, v idx ji •
            MvPolynomial.monomial (jetMon3 (q - ji.1.1) (ji.1.1 - ji.1.2) ji.1.2)
              (Polynomial.monomial (k + ji.1.1 + ji.1.2 - w) (1 : F))))) = 0 := by

  obtain ⟨v,hv,hk⟩ := exists_thin_kernel (F:=F) w t u L g q k
  have hl : chosenCount w t u L g q k ≤ thinCount w t u L q k := min_le_right ..
  exact ⟨v ∘ Fin.castLE hl,hv.comp _ (Fin.castLE_injective hl),fun j => hk _⟩
def thinGradeU (D w : ℕ) (t₀ : ℕ) (u L g k : ℕ) : ℕ :=
  ∑ q ∈ Finset.range (D + 1), chosenCount w t₀ u L g q k
def thinGradeNum (D w : ℕ) (t₀ : ℕ) (u L g k : ℕ) : ℕ :=
  ∑ q ∈ Finset.range (D + 1), q * chosenCount w t₀ u L g q k
def thinGradeG (D w : ℕ) (t₀ : ℕ) (u L g k : ℕ) : ℕ :=
  thinGradeNum D w t₀ u L g k - greedyFill (fun q => cCount w t₀ u L q k) D (thinGradeU D w t₀ u L g k)
def thinU (D w : ℕ) (t₀ : ℕ) (u L g : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (w + L), thinGradeU D w t₀ u L g k
def thinG (D w : ℕ) (t₀ : ℕ) (u L g : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (w + L), thinGradeG D w t₀ u L g k
def ThinPoleKer (F : Type) [Field F] (i : Fin 2) (B L D w : ℕ) (t₀ : ℕ) (u g : ℕ) (a b c' : F) :
    Submodule F (SingleSeedSlice F i B L D w t₀ u) where
  carrier := {P | ∀ r ≤ g,
    (MvPolynomial.C (Polynomial.X ^ (L - 2*r)) : JetPolys2 (SeedFrac F)) ∣
      forward2Gen Polynomial.X (Polynomial.C (residue i a b c')) (sourceHasse2Gen i r P.1)}
  zero_mem' := fun r _ => by simp
  add_mem' := fun {P Q} hP hQ r hr => by
    change _ ∣ forward2Gen _ _ (sourceHasse2Gen i r (P.1 + Q.1))
    rw [map_add, map_add]
    exact dvd_add (hP r hr) (hQ r hr)
  smul_mem' := fun s {P} hP r hr => by
    change _ ∣ forward2Gen _ _ (sourceHasse2Gen i r (s • P.1))
    rw [map_smul, map_smul, Algebra.smul_def]
    exact dvd_mul_of_dvd_right (hP r hr) _
set_option maxSynthPendingDepth 16 in
private lemma linearIndependent_thinPoleKer_iff {F : Type} [Field F] {i : Fin 2}
    {B L D w : ℕ} {t₀ : ℕ} {u g : ℕ} {a b c' : F} {ι : Type*} [Fintype ι]
    (v : ι → ThinPoleKer F i B L D w t₀ u g a b c') :
    LinearIndependent F v ↔ ∀ f : ι → F, ∑ x : ι, f x • v x = 0 → ∀ x, f x = 0 :=
  Fintype.linearIndependent_iff
private theorem thin_pole_grade_kernel_ge (F : Type) [Field F] (i : Fin 2)
    (B L D w : ℕ) (t₀ : ℕ) (u g : ℕ) (a b c' : F) (hb : b ≠ 0) (k : Fin (w + L)) :
    ∃ (m : ℕ) (vecs : Fin m → ThinPoleKer F i B L D w t₀ u g a b c'),
      (B + 1) * thinGradeU D w t₀ u L g k.1 - thinGradeG D w t₀ u L g k.1 ≤ m ∧
      LinearIndependent F vecs ∧
      ∀ idx e aX s, sourceCoeff2 (vecs idx).1.1 e aX s ≠ 0 →
        aX + w = k.1 + (e 1 + 2 * e 2) := by
  classical
  let colsOf (q : ℕ) :=
    ((Finset.range (min q t₀ + 1)) ×ˢ (Finset.range (u + 1))).filter
      (fun ji => ji.2 ≤ ji.1 ∧ ji.1 + ji.2 ≤ w ∧ w ≤ k.1 + ji.1 + ji.2 ∧ k.1 + ji.1 + ji.2 < w + L)
  have hblk (q : Fin (D + 1)) := exists_chosen_kernel (F := F) w t₀ u L g q.1 k.1
  choose vblk hvblk_li hvblk_ker using hblk
  let SigIdx := Σ q : Fin (D + 1), Fin (chosenCount w t₀ u L g q.1 k.1)
  let s := thinGradeU D w t₀ u L g k.1
  have hcardSig : Fintype.card SigIdx = s := by
    simp only [SigIdx, s, thinGradeU, Fintype.card_sigma, Fintype.card_fin]
    exact Fin.sum_univ_eq_sum_range (fun q => chosenCount w t₀ u L g q k.1) (D + 1)
  let eqvSig : Fin s ≃ SigIdx := (Fintype.equivFinOfCardEq hcardSig).symm
  let V (idx : Fin s) : LocalJet F :=
    let q := (eqvSig idx).1
    let jx := (eqvSig idx).2
    ∑ ji : colsOf q.1, vblk q jx ji •
      MvPolynomial.monomial (jetMon3 (q.1 - ji.1.1) (ji.1.1 - ji.1.2) ji.1.2)
        (Polynomial.monomial (k.1 + ji.1.1 + ji.1.2 - w) (1 : F))
  let degV (idx : Fin s) : ℕ := (eqvSig idx).1.1

  have hV_supp (idx : Fin s) (e : Fin 3 →₀ ℕ) (aX : ℕ) (hnz : ((V idx).coeff e).coeff aX ≠ 0) :
      TriSupport D w t₀ u e ∧ e 0 + e 1 + e 2 = degV idx ∧ aX < L ∧ aX + w = k.1 + (e 1 + 2 * e 2) := by
    set q := (eqvSig idx).1
    set jx := (eqvSig idx).2
    change ((∑ ji : colsOf q.1, vblk q jx ji •
      (MvPolynomial.monomial (jetMon3 (q.1 - ji.1.1) (ji.1.1 - ji.1.2) ji.1.2)
        (Polynomial.monomial (k.1 + ji.1.1 + ji.1.2 - w) (1 : F)) : LocalJet F)).coeff e).coeff aX ≠ 0 at hnz
    rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff] at hnz
    obtain ⟨ji, _, hji_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    have hji := ji.2
    simp only [colsOf, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hji
    rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial] at hji_nz
    split_ifs at hji_nz with heq
    · subst heq
      rw [Polynomial.coeff_smul, Polynomial.coeff_monomial, Finsupp.single_apply] at hji_nz
      split_ifs at hji_nz with haeq
      · subst haeq
        have hqeq : q.1 - ji.1.1 + (ji.1.1 - ji.1.2) + ji.1.2 = q.1 := by omega
        refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
        · simp only [jetMon3_zero, jetMon3_one, jetMon3_two]; omega
        · simp only [jetMon3_zero, jetMon3_one, jetMon3_two]; omega
        · simp only [jetMon3_two]; omega
        · simp only [jetMon3_one, jetMon3_two]; omega
        · simp only [jetMon3_zero, jetMon3_one, jetMon3_two, degV]; omega
        · omega
        · simp only [jetMon3_one, jetMon3_two]; omega
      · simp at hji_nz
    · simp at hji_nz

  have hV_li : LinearIndependent F V := by
    rw [Fintype.linearIndependent_iff]
    intro c hc idx
    set q := (eqvSig idx).1
    have hq_sum : ∑ jx : Fin (chosenCount w t₀ u L g q.1 k.1), c (eqvSig.symm ⟨q, jx⟩) • vblk q jx = 0 := by
      ext ji
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hji := ji.2
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hji
      let e0 := jetMon3 (q.1 - ji.1.1) (ji.1.1 - ji.1.2) ji.1.2
      let a0 := k.1 + ji.1.1 + ji.1.2 - w
      have hval := congrArg (fun H : LocalJet F => (H.coeff e0).coeff a0) hc
      rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff,
        show ((0 : LocalJet F).coeff e0).coeff a0 = 0 from by simp] at hval
      rw [← hval]
      rw [← Equiv.sum_comp eqvSig.symm, Fintype.sum_sigma]
      rw [Finset.sum_eq_single q]
      · apply Finset.sum_congr rfl; intro jx _
        rw [MvPolynomial.coeff_smul, Polynomial.coeff_smul, smul_eq_mul]
        congr 1
        dsimp only [V]
        rw [Equiv.apply_symm_apply, MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
        rw [Finset.sum_eq_single ji]
        · simp [e0, a0]
        · intro ji' _ hjine
          have hene : jetMon3 (q.1 - ji'.1.1) (ji'.1.1 - ji'.1.2) ji'.1.2 ≠ e0 := by
            intro h; apply hjine; apply Subtype.ext
            have h1 := congrArg (fun g : Fin 3 →₀ ℕ => g 1) h
            have h2 := congrArg (fun g : Fin 3 →₀ ℕ => g 2) h
            simp only [e0, jetMon3_one, jetMon3_two] at h1 h2
            have hji' := ji'.2
            simp only [colsOf, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hji'
            exact Prod.ext (by omega) h2
          simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, hene]
        · intro h'; exact (h' (Finset.mem_univ _)).elim
      · intro q' _ hqne
        apply Finset.sum_eq_zero; intro jx _
        rw [MvPolynomial.coeff_smul, Polynomial.coeff_smul, smul_eq_mul]
        have h0 : ((V (eqvSig.symm ⟨q', jx⟩)).coeff e0).coeff a0 = 0 := by
          by_contra hnz
          have hs := hV_supp (eqvSig.symm ⟨q', jx⟩) e0 a0 hnz
          have hdeg_e0 : e0 0 + e0 1 + e0 2 = q.1 := by
            simp only [e0, jetMon3_zero, jetMon3_one, jetMon3_two]; omega
          have : q'.1 = q.1 := by simpa [degV, hdeg_e0] using hs.2.1.symm
          exact hqne (Fin.ext this)
        rw [h0, mul_zero]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    have h0 := Fintype.linearIndependent_iff.mp (hvblk_li q) _ hq_sum (eqvSig idx).2
    rw [show (⟨q, (eqvSig idx).2⟩ : SigIdx) = eqvSig idx from Sigma.eta _, Equiv.symm_apply_apply] at h0
    exact h0

  by_cases ha0 : a = 0
  ·
    let m := (B + 1) * s
    let eqvM : Fin m ≃ Fin (B + 1) × Fin s := (finProdFinEquiv).symm
    let toSrc (p : Fin (B + 1)) (idx : Fin s) : TrueSource2 F :=
      MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.C (R := F))) (V idx) *
        MvPolynomial.C (Polynomial.C (MvPolynomial.X i ^ p.1))
    have hcoeff_toSrc (p : Fin (B + 1)) (idx : Fin s) (e : Fin 3 →₀ ℕ) (aX : ℕ) (sv : Fin 2 →₀ ℕ) :
        sourceCoeff2 (toSrc p idx) e aX sv =
          if sv = Finsupp.single i p.1 then ((V idx).coeff e).coeff aX else 0 := by
      simp only [sourceCoeff2, toSrc, mul_comm _ (MvPolynomial.C _), MvPolynomial.coeff_C_mul,
        Polynomial.coeff_C_mul, MvPolynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul',
        MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul]
      by_cases h : Finsupp.single i p.1 = sv
      · rw [if_pos h, if_pos h.symm, mul_one]
      · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
    let vecs : Fin m → ThinPoleKer F i B L D w t₀ u g a b c' := fun t_idx =>
      let p := (eqvM t_idx).1
      let idx := (eqvM t_idx).2
      ⟨⟨toSrc p idx, fun e aX sv hnz => by
          rw [hcoeff_toSrc] at hnz
          split_ifs at hnz with hsv
          · subst hsv
            have hs := hV_supp idx e aX hnz
            refine ⟨hs.1, hs.2.2.1, by simp; omega, ?_⟩
            fin_cases i <;> simp [otherBlock]
          · exact (hnz rfl).elim⟩,
        fun r hr => by
          have hhasse : sourceHasse2Gen i r (toSrc p idx) =
              if r ≤ p.1 then
                (p.1.choose r : F) • (MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.C (R := F))) (V idx) *
                  MvPolynomial.C (Polynomial.C (MvPolynomial.X i ^ (p.1 - r))))
              else 0 := by
            apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro aX; apply MvPolynomial.ext; intro sv
            change (((sourceHasse2Gen i r (toSrc p idx)).coeff e).coeff aX).coeff sv = _
            rw [coeff_sourceHasse2Gen]
            have hsc : (((toSrc p idx).coeff e).coeff aX) =
                (((V idx).coeff e).coeff aX) • (MvPolynomial.X i ^ p.1 : Seed F) := by
              apply MvPolynomial.ext; intro sv'
              change sourceCoeff2 (toSrc p idx) e aX sv' = _
              rw [hcoeff_toSrc, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_smul,
                MvPolynomial.coeff_monomial, smul_eq_mul]
              by_cases h : sv' = Finsupp.single i p.1
              · rw [if_pos h, if_pos h.symm, mul_one]
              · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
            rw [hsc, map_smul, MvPolynomial.coeff_smul]
            have hseed_pow : K1_14_1_3.seedCoeff (R := F) i r (MvPolynomial.X i ^ p.1) =
                if r ≤ p.1 then (p.1.choose r : F) • (MvPolynomial.X i ^ (p.1 - r) : Seed F) else 0 := by
              change (K1_14_1_3.translation i (MvPolynomial.X i ^ p.1)).coeff r = _
              have htr : K1_14_1_3.translation i (MvPolynomial.X i ^ p.1 : Seed F) =
                  (Polynomial.C (MvPolynomial.X i) + Polynomial.X) ^ p.1 := by
                simp [K1_14_1_3.translation]
              rw [htr, add_comm, add_pow, Polynomial.finsetSum_coeff]
              by_cases hrp : r ≤ p.1
              · rw [if_pos hrp, Finset.sum_eq_single r]
                · rw [← map_pow Polynomial.C,
                    show (p.1.choose r : Polynomial (Seed F)) = Polynomial.C (p.1.choose r : Seed F) from by simp,
                    mul_assoc, ← map_mul, mul_comm (Polynomial.X ^ r), Polynomial.coeff_C_mul_X_pow,
                    if_pos rfl, MvPolynomial.smul_eq_C_mul, mul_comm]
                  simp
                · intro j _ hjne
                  rw [← map_pow Polynomial.C,
                    show (p.1.choose j : Polynomial (Seed F)) = Polynomial.C (p.1.choose j : Seed F) from by simp,
                    mul_assoc, ← map_mul, mul_comm (Polynomial.X ^ j), Polynomial.coeff_C_mul_X_pow,
                    if_neg (Ne.symm hjne)]
                · intro h'; exact (h' (Finset.mem_range.mpr (by omega))).elim
              · rw [if_neg hrp]
                apply Finset.sum_eq_zero; intro j hj
                rw [Finset.mem_range] at hj
                rw [← map_pow Polynomial.C,
                  show (p.1.choose j : Polynomial (Seed F)) = Polynomial.C (p.1.choose j : Seed F) from by simp,
                  mul_assoc, ← map_mul, mul_comm (Polynomial.X ^ j), Polynomial.coeff_C_mul_X_pow,
                  if_neg (by omega)]
            rw [hseed_pow]
            split_ifs with hrp
            · rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, Polynomial.coeff_smul,
                MvPolynomial.coeff_smul, mul_comm _ (MvPolynomial.C _), MvPolynomial.coeff_C_mul,
                Polynomial.coeff_C_mul, MvPolynomial.coeff_map, Polynomial.coe_mapRingHom,
                Polynomial.coeff_map, mul_comm (MvPolynomial.X i ^ (p.1 - r)) (MvPolynomial.C _),
                MvPolynomial.C_mul', MvPolynomial.coeff_smul, smul_eq_mul,
                smul_eq_mul, smul_eq_mul, smul_eq_mul]
              ring
            · simp
          rw [hhasse]
          split_ifs with hrp
          · rw [map_smul, map_mul, Algebra.smul_def]
            refine dvd_mul_of_dvd_right (dvd_mul_of_dvd_left ?_ _) _
            have hres0 : residue i a b c' = 0 := by simp [ha0, residue]
            rw [hres0, map_zero, forward2Gen_zero_map_localJet]
            have h0ker := hvblk_ker (eqvSig idx).1 (eqvSig idx).2 0 (Nat.zero_le g)
            have hhasse0 : hasseY 0 (V idx) = V idx := by
              conv_lhs => rw [(V idx).as_sum, map_sum]
              conv_rhs => rw [(V idx).as_sum]
              apply Finset.sum_congr rfl; intro e _
              rw [hasseY_monomial]; simp [Finsupp.single_zero]
            rw [hhasse0] at h0ker
            refine dvd_trans ?_ (fwdX_C_dvd_of_localTrunc_zero (algebraMap F (SeedFrac F)) L (V idx) h0ker)
            exact map_dvd MvPolynomial.C (pow_dvd_pow Polynomial.X (Nat.sub_le L _))
          · simp⟩
    refine ⟨m, vecs, by dsimp only [m, s]; omega, ?_, ?_⟩
    · rw [linearIndependent_thinPoleKer_iff]
      intro cf hc' t_idx
      set p := (eqvM t_idx).1

      have hV0 : ∑ idx : Fin s, cf (eqvM.symm (p, idx)) • V idx = 0 := by
        apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro aX
        rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff,
          show ((0 : LocalJet F).coeff e).coeff aX = 0 from by simp]
        have hval := congrArg (fun P : ThinPoleKer F i B L D w t₀ u g a b c' =>
          sourceCoeff2 P.1.1 e aX (Finsupp.single i p.1)) hc'
        simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero, sourceCoeff2,
          MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, Polynomial.finsetSum_coeff,
          Polynomial.coeff_smul, smul_eq_mul] at hval
        rw [show (((0 : TrueSource2 F).coeff e).coeff aX).coeff (Finsupp.single i p.1) = 0 from by simp] at hval
        rw [← hval, ← Equiv.sum_comp eqvM.symm, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single p]
        · apply Finset.sum_congr rfl; intro idx _
          rw [MvPolynomial.coeff_smul, Polynomial.coeff_smul, smul_eq_mul]
          congr 1
          change ((V idx).coeff e).coeff aX =
            sourceCoeff2 (toSrc (eqvM (eqvM.symm (p, idx))).1 (eqvM (eqvM.symm (p, idx))).2) e aX (Finsupp.single i p.1)
          rw [Equiv.apply_symm_apply, hcoeff_toSrc, if_pos rfl]
        · intro p' _ hpne
          apply Finset.sum_eq_zero; intro idx _
          change cf (eqvM.symm (p', idx)) *
            sourceCoeff2 (toSrc (eqvM (eqvM.symm (p', idx))).1 (eqvM (eqvM.symm (p', idx))).2) e aX (Finsupp.single i p.1) = 0
          rw [Equiv.apply_symm_apply, hcoeff_toSrc]
          have hne : Finsupp.single i p.1 ≠ Finsupp.single i p'.1 := fun h =>
            hpne (Fin.ext (by simpa using (congrArg (fun f : Fin 2 →₀ ℕ => f i) h).symm))
          rw [if_neg hne, mul_zero]
        · intro h'; exact (h' (Finset.mem_univ _)).elim
      have h0 := Fintype.linearIndependent_iff.mp hV_li _ hV0 (eqvM t_idx).2
      rw [show (p, (eqvM t_idx).2) = eqvM t_idx from Prod.eta _, Equiv.symm_apply_apply] at h0
      exact h0
    · intro t_idx e aX sv hnz
      change sourceCoeff2 (toSrc (eqvM t_idx).1 (eqvM t_idx).2) e aX sv ≠ 0 at hnz
      rw [hcoeff_toSrc] at hnz
      split_ifs at hnz with hsv
      · exact (hV_supp (eqvM t_idx).2 e aX hnz).2.2.2
      · exact (hnz rfl).elim
  ·

    let GradeRows : Finset ((Fin 3 →₀ ℕ) × ℕ) :=
      ((triSupportFinset D w t₀ u) ×ˢ (Finset.range L)).filter
        (fun ea => ea.2 + w = k.1 + (ea.1 1 + 2 * ea.1 2))
    let M : Fin s → GradeRows → Polynomial F := fun idx r =>
      translateYNegCoeff (V idx) r.1.1 r.1.2

    have hnzM : ∃ σ : Fin s ↪ GradeRows, (Matrix.of fun idx j => M idx (σ j)).det ≠ 0 := by

      have hli0 : LinearIndependent F (fun idx : Fin s => fun r : GradeRows => (M idx r).eval 0) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        apply Fintype.linearIndependent_iff.mp hV_li c
        apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro aX
        rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff,
          show ((0 : LocalJet F).coeff e).coeff aX = 0 from by simp]
        by_cases hmem : (e, aX) ∈ GradeRows
        · have h0 := congrFun hc ⟨(e, aX), hmem⟩
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, M,
            translateYNegCoeff_eval_zero] at h0
          simpa [MvPolynomial.coeff_smul, Polynomial.coeff_smul] using h0
        · apply Finset.sum_eq_zero; intro idx _
          rw [MvPolynomial.coeff_smul, Polynomial.coeff_smul, smul_eq_mul]
          have h0 : ((V idx).coeff e).coeff aX = 0 := by
            by_contra hnz
            have hs := hV_supp idx e aX hnz
            exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨mem_triSupportFinset.mpr hs.1, Finset.mem_range.mpr hs.2.2.1⟩, hs.2.2.2⟩)
          rw [h0, mul_zero]
      obtain ⟨σ, hσ⟩ := exists_det_ne_zero_of_linearIndependent _ hli0
      refine ⟨σ, fun h0 => hσ ?_⟩
      have hmap := RingHom.map_det (Polynomial.evalRingHom (0 : F)) (Matrix.of fun idx j => M idx (σ j))
      rw [h0, map_zero] at hmap
      simpa [Matrix.map] using hmap.symm

    have hM_deg (idx : Fin s) (r : GradeRows) :
        (M idx r).natDegree ≤ degV idx - (r.1.1 0 + r.1.1 1 + r.1.1 2) ∧
        (degV idx < r.1.1 0 + r.1.1 1 + r.1.1 2 → M idx r = 0) := by
      unfold M translateYNegCoeff
      constructor
      · refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, fun d hd => ?_⟩
        dsimp only [Function.comp_apply]
        split_ifs with h
        · by_cases hnz : ((V idx).coeff d).coeff r.1.2 = 0
          · simp [hnz]
          · have hs := hV_supp idx d r.1.2 hnz
            have hsub : d 0 - r.1.1 0 = degV idx - (r.1.1 0 + r.1.1 1 + r.1.1 2) := by omega
            rw [hsub]
            exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _)
        · simp
      · intro hlt
        apply Finset.sum_eq_zero; intro d hd
        split_ifs with h
        · by_cases hnz : ((V idx).coeff d).coeff r.1.2 = 0
          · simp [hnz]
          · have hs := hV_supp idx d r.1.2 hnz; omega
        · rfl
    have hdegM (σ : Fin s ↪ GradeRows) :
        (Matrix.of fun idx j => M idx (σ j)).det.natDegree ≤ thinGradeG D w t₀ u L g k.1 := by
      rw [Matrix.det_apply]
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun π _ => ?_⟩
      dsimp only [Function.comp_apply]
      rw [Units.smul_def, zsmul_eq_mul,
        show ((π.sign : ℤ) : Polynomial F) = Polynomial.C ((π.sign : ℤ) : F) from by simp]
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      by_cases hvalid : ∀ j : Fin s, (σ j).1.1 0 + (σ j).1.1 1 + (σ j).1.1 2 ≤ degV (π j)
      · have hprod_le : (∏ j : Fin s, M (π j) (σ j)).natDegree ≤
            ∑ j : Fin s, (degV (π j) - ((σ j).1.1 0 + (σ j).1.1 1 + (σ j).1.1 2)) :=
          (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun j _ => (hM_deg (π j) (σ j)).1)

        have hsum_degV : ∑ j : Fin s, degV (π j) = thinGradeNum D w t₀ u L g k.1 := by
          rw [Equiv.sum_comp π degV, ← Equiv.sum_comp eqvSig.symm]
          simp only [degV, Equiv.apply_symm_apply]
          rw [Fintype.sum_sigma]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
          exact Fin.sum_univ_eq_sum_range (fun q => q * chosenCount w t₀ u L g q k.1) (D + 1)

        have hsum_degR : greedyFill (fun q => cCount w t₀ u L q k.1) D s ≤
            ∑ j : Fin s, ((σ j).1.1 0 + (σ j).1.1 1 + (σ j).1.1 2) := by
          apply greedyFill_le_inj D (fun r : GradeRows => r.1.1 0 + r.1.1 1 + r.1.1 2)
          · intro r
            have hr := (Finset.mem_product.mp (Finset.mem_filter.mp r.2).1).1
            exact (mem_triSupportFinset.mp hr).1
          · intro q hqD

            let proj : GradeRows → ℕ × ℕ := fun r => (r.1.1 1 + r.1.1 2, r.1.1 2)
            have hcard_le : (Finset.univ.filter (fun r : GradeRows => r.1.1 0 + r.1.1 1 + r.1.1 2 = q)).card ≤
                (colsOf q).card := by
              refine Finset.card_le_card_of_injOn proj ?_ ?_
              · intro r hr
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr
                have hr2 := r.2
                simp only [GradeRows, Finset.mem_filter, Finset.mem_product, mem_triSupportFinset,
                  TriSupport, Finset.mem_range] at hr2
                rw [hr] at hr2
                simp only [Finset.mem_coe, colsOf, Finset.mem_filter, Finset.mem_product,
                  Finset.mem_range, proj]
                refine ⟨⟨by omega, by omega⟩, by omega, by omega, by omega, by omega⟩
              · intro r1 hr1 r2 hr2 hproj
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
                have h1 := (Finset.mem_filter.mp r1.2).2
                have h2 := (Finset.mem_filter.mp r2.2).2
                have hp1 := congrArg Prod.fst hproj
                have hp2 := congrArg Prod.snd hproj
                dsimp only [proj] at hp1 hp2
                apply Subtype.ext; apply Prod.ext
                · ext idx'; fin_cases idx'
                  · change r1.1.1 0 = r2.1.1 0; omega
                  · change r1.1.1 1 = r2.1.1 1; omega
                  · change r1.1.1 2 = r2.1.1 2; omega
                · omega
            exact hcard_le
        have hsub_sum : ∑ j : Fin s, (degV (π j) - ((σ j).1.1 0 + (σ j).1.1 1 + (σ j).1.1 2)) +
            ∑ j : Fin s, ((σ j).1.1 0 + (σ j).1.1 1 + (σ j).1.1 2) =
            ∑ j : Fin s, degV (π j) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hvalid j)
        unfold thinGradeG
        dsimp only [Matrix.of_apply, s] at hprod_le hsum_degV hsum_degR hsub_sum ⊢
        omega
      · push Not at hvalid
        obtain ⟨j0, hj0⟩ := hvalid
        have h0 : ∏ j : Fin s, M (π j) (σ j) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j0) ((hM_deg (π j0) (σ j0)).2 hj0)
        simp [h0]

    obtain ⟨N, hNspan, hNli, hNdeg⟩ := poly_column_reduction M hnzM hdegM
    choose cN hcN using hNspan


    let ShiftIdx := Σ idx : Fin s, Fin (B + 1 - colDeg (N idx))
    let m := Fintype.card ShiftIdx
    let eqvM : Fin m ≃ ShiftIdx := (Fintype.equivFinOfCardEq rfl).symm
    have hm_ge : (B + 1) * s - thinGradeG D w t₀ u L g k.1 ≤ m := by
      have h1 := nat_sub_sum_ge B (fun idx : Fin s => colDeg (N idx))
      rw [mul_comm s (B + 1)] at h1
      have hcard : m = ∑ idx : Fin s, (B + 1 - colDeg (N idx)) := by
        simp [m, ShiftIdx, Fintype.card_sigma]
      omega
    let polyEntryOf (x : ShiftIdx) (e : Fin 3 →₀ ℕ) (aX : ℕ) : Polynomial F :=
      if h : (e, aX) ∈ GradeRows then Polynomial.X ^ (x.2 : ℕ) * N x.1 ⟨(e, aX), h⟩ else 0
    have hpoly_deg (x : ShiftIdx) (e : Fin 3 →₀ ℕ) (aX : ℕ) : (polyEntryOf x e aX).natDegree ≤ B := by
      dsimp only [polyEntryOf]
      split_ifs with h
      · have h1 := Polynomial.natDegree_mul_le (p := Polynomial.X ^ (x.2 : ℕ)) (q := N x.1 ⟨(e, aX), h⟩)
        have h2 := Polynomial.natDegree_X_pow_le (R := F) (x.2 : ℕ)
        have h3 := natDegree_le_colDeg (N x.1) ⟨(e, aX), h⟩
        have h4 : (x.2 : ℕ) < B + 1 - colDeg (N x.1) := x.2.2
        omega
      · simp
    let toSrc (x : ShiftIdx) : TrueSource2 F :=
      ∑ r ∈ GradeRows,
        MvPolynomial.monomial r.1 (Polynomial.monomial r.2
          (embedUnivarSeed i (mobiusHomog B a b c' (polyEntryOf x r.1 r.2))))
    have htoSrc_coeff (x : ShiftIdx) (e : Fin 3 →₀ ℕ) (aX : ℕ) :
        ((toSrc x).coeff e).coeff aX = embedUnivarSeed i (mobiusHomog B a b c' (polyEntryOf x e aX)) := by
      dsimp only [toSrc]
      rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
      by_cases h : (e, aX) ∈ GradeRows
      · rw [Finset.sum_eq_single (e, aX)]
        · simp
        · intro r _ hrne
          by_cases h1 : r.1 = e
          · have h2 : r.2 ≠ aX := fun h2 => hrne (Prod.ext h1 h2)
            simp [MvPolynomial.coeff_monomial, h1, Polynomial.coeff_monomial, h2]
          · simp [MvPolynomial.coeff_monomial, h1]
        · intro h'; exact (h' h).elim
      · rw [Finset.sum_eq_zero]
        · simp [polyEntryOf, h, mobiusHomog, embedUnivarSeed]
        · intro r hr
          have hrne : r ≠ (e, aX) := fun heq => h (heq ▸ hr)
          by_cases h1 : r.1 = e
          · have h2 : r.2 ≠ aX := fun h2 => hrne (Prod.ext h1 h2)
            simp [MvPolynomial.coeff_monomial, h1, Polynomial.coeff_monomial, h2]
          · simp [MvPolynomial.coeff_monomial, h1]
    have htoSrc_slice (x : ShiftIdx) : toSrc x ∈ SingleSeedSlice F i B L D w t₀ u := by
      intro e aX sv hnz
      change (((toSrc x).coeff e).coeff aX).coeff sv ≠ 0 at hnz
      rw [htoSrc_coeff, embedUnivarSeed_coeff] at hnz
      split_ifs at hnz with ho
      · have hmem : (e, aX) ∈ GradeRows := by
          by_contra hnot
          simp [polyEntryOf, hnot, mobiusHomog] at hnz
        have hdeg_mob := mobiusHomog_natDegree_le B a b c' (polyEntryOf x e aX)
        have hsv : sv i ≤ B := by
          by_contra hgt; push Not at hgt
          exact hnz (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_mob hgt))
        have hgr := Finset.mem_filter.mp hmem
        have hp := Finset.mem_product.mp hgr.1
        exact ⟨mem_triSupportFinset.mp hp.1, Finset.mem_range.mp hp.2, hsv, ho⟩
      · exact (hnz rfl).elim
    have htoSrc_ker (x : ShiftIdx) :
        (⟨toSrc x, htoSrc_slice x⟩ : SingleSeedSlice F i B L D w t₀ u) ∈ ThinPoleKer F i B L D w t₀ u g a b c' := by
      apply thin_centered_mem_ker i B L D g a b c' hb V
        (fun idx e he => by
          obtain ⟨aX, haX⟩ : ∃ aX, ((V idx).coeff e).coeff aX ≠ 0 := by
            by_contra! hall; apply MvPolynomial.mem_support_iff.mp he
            apply Polynomial.ext; intro aX; simpa using hall aX
          have hs := hV_supp idx e aX haX
          have hD := (eqvSig idx).1.2; dsimp only [degV] at hs; omega)
        (fun idx r hr => hvblk_ker (eqvSig idx).1 (eqvSig idx).2 r hr)
        (fun idx => Polynomial.X ^ (x.2 : ℕ) * cN x.1 idx)
        (polyEntryOf x)
        (hpoly_deg x)
        (toSrc x)
        (htoSrc_coeff x)
      intro R _ _ u0 y z v base hbase

      have hsum_GR :
          ∑ e ∈ (toSrc x).support, ∑ aX ∈ ((toSrc x).coeff e).support,
            Polynomial.aeval u0 (polyEntryOf x e aX) * base (Polynomial.monomial aX 1) * y ^ e 0 * z ^ e 1 * v ^ e 2 =
          ∑ r ∈ GradeRows,
            Polynomial.aeval u0 (polyEntryOf x r.1 r.2) * base (Polynomial.monomial r.2 1) * y ^ r.1 0 * z ^ r.1 1 * v ^ r.1 2 := by
        let S_sup := (toSrc x).support.biUnion fun e => ((toSrc x).coeff e).support.image fun aX => (e, aX)
        have hsub : S_sup ⊆ GradeRows := by
          intro r hr
          simp only [S_sup, Finset.mem_biUnion, Finset.mem_image] at hr
          obtain ⟨e, _, aX, haX, rfl⟩ := hr
          by_contra hnot
          apply Polynomial.mem_support_iff.mp haX
          rw [htoSrc_coeff]; simp [polyEntryOf, hnot, mobiusHomog, embedUnivarSeed]
        have hL : ∑ e ∈ (toSrc x).support, ∑ aX ∈ ((toSrc x).coeff e).support,
            Polynomial.aeval u0 (polyEntryOf x e aX) * base (Polynomial.monomial aX 1) * y ^ e 0 * z ^ e 1 * v ^ e 2 =
            ∑ r ∈ S_sup,
              Polynomial.aeval u0 (polyEntryOf x r.1 r.2) * base (Polynomial.monomial r.2 1) * y ^ r.1 0 * z ^ r.1 1 * v ^ r.1 2 := by
          unfold S_sup
          rw [Finset.sum_biUnion]
          · apply Finset.sum_congr rfl; intro e _
            rw [Finset.sum_image]
            intro a1 _ a2 _ h; exact congrArg Prod.snd h
          · intro e1 _ e2 _ hne
            change Disjoint _ _; rw [Finset.disjoint_left]
            intro r h1 h2; simp only [Finset.mem_image] at h1 h2
            obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, heq⟩ := h2
            exact hne (congrArg Prod.fst heq).symm
        rw [hL]
        refine Finset.sum_subset hsub fun r hr hnot => ?_
        have h0 : ((toSrc x).coeff r.1).coeff r.2 = 0 := by
          by_contra hnz
          apply hnot
          simp only [S_sup, Finset.mem_biUnion, Finset.mem_image]
          exact ⟨r.1, MvPolynomial.mem_support_iff.mpr fun h => hnz (by simp [h]),
            r.2, Polynomial.mem_support_iff.mpr hnz, rfl⟩
        rw [htoSrc_coeff] at h0
        have hp0 : polyEntryOf x r.1 r.2 = 0 := by
          have hmob0 : mobiusHomog B a b c' (polyEntryOf x r.1 r.2) = mobiusHomog B a b c' 0 := by
            apply embedUnivarSeed_injective i
            rw [h0]; simp [mobiusHomog, embedUnivarSeed]
          exact mobiusHomog_injective B ha0 hb c' (hpoly_deg x r.1 r.2) (by simp) hmob0
        rw [hp0, map_zero, zero_mul, zero_mul, zero_mul, zero_mul]
      rw [hsum_GR]

      have hterm (r : (Fin 3 →₀ ℕ) × ℕ) (hr : r ∈ GradeRows) :
          Polynomial.aeval u0 (polyEntryOf x r.1 r.2) * base (Polynomial.monomial r.2 1) * y ^ r.1 0 * z ^ r.1 1 * v ^ r.1 2 =
          ∑ idx : Fin s,
            Polynomial.aeval u0 (Polynomial.X ^ (x.2 : ℕ) * cN x.1 idx) *
              (Polynomial.aeval u0 (translateYNegCoeff (V idx) r.1 r.2) *
                base (Polynomial.monomial r.2 1) * y ^ r.1 0 * z ^ r.1 1 * v ^ r.1 2) := by
        simp only [polyEntryOf, dif_pos hr, hcN x.1 ⟨r, hr⟩, Finset.mul_sum, map_sum,
          map_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro idx _; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro idx _
      rw [← Finset.mul_sum]
      congr 1
      apply translateYNegCoeff_eval_identity (V idx) GradeRows _ u0 y z v base hbase
      intro d hd aX haX m hm
      have hs := hV_supp idx d aX (Polynomial.mem_support_iff.mp haX)
      simp only [GradeRows, Finset.mem_filter, Finset.mem_product, mem_triSupportFinset,
        TriSupport, Finset.mem_range, jetMon3_zero, jetMon3_one, jetMon3_two]
      have hdTri := hs.1; unfold TriSupport at hdTri
      exact ⟨⟨⟨by omega, by omega, hdTri.2.2.1, hdTri.2.2.2⟩, hs.2.2.1⟩, hs.2.2.2⟩
    let vecs : Fin m → ThinPoleKer F i B L D w t₀ u g a b c' := fun t_idx =>
      ⟨⟨toSrc (eqvM t_idx), htoSrc_slice (eqvM t_idx)⟩, htoSrc_ker (eqvM t_idx)⟩
    refine ⟨m, vecs, hm_ge, ?_, ?_⟩
    ·
      have hli_shift := reduced_shifts_linearIndependent (B := B) N hNli
      rw [linearIndependent_thinPoleKer_iff]
      intro cf hc' t_idx
      have hrel : ∑ x : ShiftIdx, cf (eqvM.symm x) • (fun r : GradeRows => Polynomial.X ^ (x.2 : ℕ) * N x.1 r) = 0 := by
        funext r
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
        have hdeg_sum : (∑ x : ShiftIdx, cf (eqvM.symm x) • (Polynomial.X ^ (x.2 : ℕ) * N x.1 r)).natDegree ≤ B := by
          refine (Polynomial.natDegree_sum_le _ _).trans ?_
          rw [Finset.fold_max_le]
          refine ⟨Nat.zero_le _, fun x _ => ?_⟩
          dsimp only [Function.comp_apply]
          have h1 := Polynomial.natDegree_smul_le (cf (eqvM.symm x)) (Polynomial.X ^ (x.2 : ℕ) * N x.1 r)
          have h2 := hpoly_deg x r.1.1 r.1.2
          simp only [polyEntryOf, dif_pos r.2] at h2
          exact h1.trans h2
        apply mobiusHomog_injective B ha0 hb c' hdeg_sum (by simp)
        apply embedUnivarSeed_injective i
        have hval := congrArg (fun P : ThinPoleKer F i B L D w t₀ u g a b c' =>
          ((P.1.1.coeff r.1.1).coeff r.1.2)) hc'
        simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero, MvPolynomial.coeff_sum,
          MvPolynomial.coeff_smul, Polynomial.finsetSum_coeff, Polynomial.coeff_smul] at hval
        rw [show ((0 : TrueSource2 F).coeff r.1.1).coeff r.1.2 = 0 from by simp] at hval
        have hmob_sum : mobiusHomog B a b c' (∑ x : ShiftIdx, cf (eqvM.symm x) • (Polynomial.X ^ (x.2 : ℕ) * N x.1 r)) =
            ∑ x : ShiftIdx, cf (eqvM.symm x) • mobiusHomog B a b c' (polyEntryOf x r.1.1 r.1.2) := by
          have hadd : ∀ s0 : Finset ShiftIdx,
              mobiusHomog B a b c' (∑ x ∈ s0, cf (eqvM.symm x) • (Polynomial.X ^ (x.2 : ℕ) * N x.1 r)) =
                ∑ x ∈ s0, cf (eqvM.symm x) • mobiusHomog B a b c' (Polynomial.X ^ (x.2 : ℕ) * N x.1 r) := by
            intro s0; induction s0 using Finset.induction_on with
            | empty => simp [mobiusHomog]
            | insert x s0 hx ih =>
              rw [Finset.sum_insert hx, mobiusHomog_add, mobiusHomog_smul, ih, Finset.sum_insert hx]
          rw [hadd]
          apply Finset.sum_congr rfl; intro x _; simp [polyEntryOf, dif_pos r.2]
        rw [hmob_sum, show mobiusHomog B a b c' 0 = 0 from by simp [mobiusHomog],
          show embedUnivarSeed i (0 : Polynomial F) = 0 from by simp [embedUnivarSeed],
          show embedUnivarSeed i (∑ x : ShiftIdx, cf (eqvM.symm x) • mobiusHomog B a b c' (polyEntryOf x r.1.1 r.1.2)) =
            ∑ x : ShiftIdx, cf (eqvM.symm x) • embedUnivarSeed i (mobiusHomog B a b c' (polyEntryOf x r.1.1 r.1.2)) from by
            simp only [embedUnivarSeed, map_sum, map_smul]]
        rw [← hval, ← Equiv.sum_comp eqvM.symm]
        apply Finset.sum_congr rfl; intro x _
        congr 1
        change embedUnivarSeed i (mobiusHomog B a b c' (polyEntryOf x r.1.1 r.1.2)) =
          ((toSrc (eqvM (eqvM.symm x))).coeff r.1.1).coeff r.1.2
        rw [Equiv.apply_symm_apply, htoSrc_coeff]
      have h0 := Fintype.linearIndependent_iff.mp hli_shift _ hrel (eqvM t_idx)
      rw [Equiv.symm_apply_apply] at h0
      exact h0
    · intro t_idx e aX sv hnz
      change (((toSrc (eqvM t_idx)).coeff e).coeff aX).coeff sv ≠ 0 at hnz
      rw [htoSrc_coeff] at hnz
      have hmem : (e, aX) ∈ GradeRows := by
        by_contra hnot; simp [polyEntryOf, hnot, mobiusHomog, embedUnivarSeed] at hnz
      exact (Finset.mem_filter.mp hmem).2
set_option maxSynthPendingDepth 16 in
theorem thin_pole_kernel_finrank_ge (F : Type) [Field F] (i : Fin 2)
    (B L D w : ℕ) (t₀ : ℕ) (u g : ℕ) (a b c' : F) (hb : b ≠ 0) :
    (B + 1) * thinU D w t₀ u L g - thinG D w t₀ u L g ≤
      Module.finrank F (ThinPoleKer F i B L D w t₀ u g a b c') := by
  classical

  choose mG vecsG hmG hliG hsuppG using fun k : Fin (w + L) =>
    thin_pole_grade_kernel_ge F i B L D w t₀ u g a b c' hb k
  let AllIdx := Σ k : Fin (w + L), Fin (mG k)
  let allVecs : AllIdx → ThinPoleKer F i B L D w t₀ u g a b c' := fun p => vecsG p.1 p.2
  let toAmb : ThinPoleKer F i B L D w t₀ u g a b c' →ₗ[F] TrueSource2 F :=
    (SingleSeedSlice F i B L D w t₀ u).subtype.comp (ThinPoleKer F i B L D w t₀ u g a b c').subtype
  have hli_amb : LinearIndependent F (toAmb ∘ allVecs) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p

    have hk0 : ∑ j : Fin (mG p.1), c ⟨p.1, j⟩ • toAmb (vecsG p.1 j) = 0 := by
      apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro aX; apply MvPolynomial.ext; intro sv
      rw [show (((∑ j : Fin (mG p.1), c ⟨p.1, j⟩ • toAmb (vecsG p.1 j)).coeff e).coeff aX).coeff sv =
          ∑ j : Fin (mG p.1), c ⟨p.1, j⟩ * sourceCoeff2 (vecsG p.1 j).1.1 e aX sv from by
        simp only [toAmb, LinearMap.comp_apply, Submodule.coe_subtype, sourceCoeff2, MvPolynomial.coeff_sum,
          MvPolynomial.coeff_smul, Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul]]
      rw [show (((0 : TrueSource2 F).coeff e).coeff aX).coeff sv = 0 from by simp]
      by_cases hgr : aX + w = p.1.1 + (e 1 + 2 * e 2)
      · have hval := congrArg (fun P : TrueSource2 F => sourceCoeff2 P e aX sv) hc
        rw [show sourceCoeff2 (∑ q : AllIdx, c q • (toAmb ∘ allVecs) q) e aX sv =
            ∑ q : AllIdx, c q * sourceCoeff2 (vecsG q.1 q.2).1.1 e aX sv from by
          simp only [sourceCoeff2, Function.comp_apply, toAmb, LinearMap.comp_apply,
            Submodule.coe_subtype, allVecs, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
            Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul]] at hval
        rw [show sourceCoeff2 (0 : TrueSource2 F) e aX sv = 0 from by simp [sourceCoeff2]] at hval
        rw [Fintype.sum_sigma] at hval
        rw [Finset.sum_eq_single p.1] at hval
        · exact hval
        · intro k' _ hkne
          apply Finset.sum_eq_zero; intro j _
          have h0 : sourceCoeff2 (vecsG k' j).1.1 e aX sv = 0 := by
            by_contra hnz
            exact hkne (Fin.ext (by have := hsuppG k' j e aX sv hnz; omega))
          rw [h0, mul_zero]
        · intro h'; exact (h' (Finset.mem_univ _)).elim
      · apply Finset.sum_eq_zero; intro j _
        have h0 : sourceCoeff2 (vecsG p.1 j).1.1 e aX sv = 0 := by
          by_contra hnz; exact hgr (hsuppG p.1 j e aX sv hnz)
        rw [h0, mul_zero]
    have hker_toAmb : LinearMap.ker toAmb = ⊥ := by
      rw [LinearMap.ker_eq_bot]
      intro x y h; exact Subtype.ext (Subtype.ext h)
    have hliG_amb : LinearIndependent F (fun j => toAmb (vecsG p.1 j)) :=
      (hliG p.1).map' toAmb hker_toAmb
    exact Fintype.linearIndependent_iff.mp hliG_amb (fun j => c ⟨p.1, j⟩) hk0 p.2
  have hli_all : LinearIndependent F allVecs := hli_amb.of_comp toAmb
  haveI : Module.Finite F (SingleSeedSlice F i B L D w t₀ u) :=
    finite_singleSeedSlice F i B L D w t₀ u
  haveI : IsNoetherian F (SingleSeedSlice F i B L D w t₀ u) :=
    isNoetherian_of_isNoetherianRing_of_finite F _
  haveI : Module.Finite F (ThinPoleKer F i B L D w t₀ u g a b c') :=
    Module.Finite.of_injective (ThinPoleKer F i B L D w t₀ u g a b c').subtype Subtype.val_injective
  have hcard_le : Fintype.card AllIdx ≤ Module.finrank F (ThinPoleKer F i B L D w t₀ u g a b c') :=
    hli_all.fintype_card_le_finrank
  have hsum_ge : (B + 1) * thinU D w t₀ u L g - thinG D w t₀ u L g ≤ Fintype.card AllIdx := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have h1 : ∑ k : Fin (w + L), ((B + 1) * thinGradeU D w t₀ u L g k.1 - thinGradeG D w t₀ u L g k.1) ≤
        ∑ k : Fin (w + L), mG k :=
      Finset.sum_le_sum fun k _ => hmG k
    have h2 : ∑ k : Fin (w + L), ((B + 1) * thinGradeU D w t₀ u L g k.1) ≤
        (∑ k : Fin (w + L), ((B + 1) * thinGradeU D w t₀ u L g k.1 - thinGradeG D w t₀ u L g k.1)) +
        ∑ k : Fin (w + L), thinGradeG D w t₀ u L g k.1 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ => by omega
    have hU : ∑ k : Fin (w + L), ((B + 1) * thinGradeU D w t₀ u L g k.1) = (B + 1) * thinU D w t₀ u L g := by
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range]; rfl
    have hG : ∑ k : Fin (w + L), thinGradeG D w t₀ u L g k.1 = thinG D w t₀ u L g := by
      rw [Fin.sum_univ_eq_sum_range]; rfl
    omega
  exact hsum_ge.trans hcard_le
end SimplePoleKerSec
end
end Koala7000.Plucker
end

end

section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.


set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
namespace Koala7000.Plucker
noncomputable section
open Polynomial MvPolynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt otherBlock seedInField)
open K1_14_1_7 (Parameter GenericField Seed SeedFrac Exponent specialPoint genericPoint liftAt residue)
open K1_14_1_7_3 (BlockLift blockLift movingBlock movingBlock_spec movingBlock_degree generic_injective constGeneric genericBlock deriv_eval_ne_zero constant_eval_ne_zero generic_den generic_centre other_invol sum_other specialSeed seedEmbed seedEmbed_ne_zero)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2 physical2 evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2 seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum triIndexSum triPhysical_codim_le)
open scoped Polynomial BigOperators

set_option maxSynthPendingDepth 16 in
private lemma linearEquiv_finrank_eq_of_injective {F : Type} [Field F]
    {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [Module.Finite F V] [Module.Finite F W]
    (f : V →ₗ[F] W) (hinj : Function.Injective f) (hdim : Module.finrank F V = Module.finrank F W) :
    Function.Bijective f :=
  ⟨hinj, LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim |>.mp hinj⟩
set_option maxSynthPendingDepth 16 in
private lemma finrank_ker_add_rank_matrix {F : Type} [Field F] {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    A.rank + Module.finrank F (LinearMap.ker A.mulVecLin) = n := by
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at h
  exact h
set_option maxSynthPendingDepth 16 in
theorem thinSlice_pole_codim_le_of_simple
    {h : ℕ} (hlo : 0 < h) (hhi : h < K1.p) (D : PoleData h) (Crt : CRTLift D)
    (i : Fin 2) (B Lpole Dcap w : ℕ) (t₀ : ℕ) (u g K_low : ℕ)
    (hK : ∀ (a b c' : GenericField), b ≠ 0 →
      K_low ≤ Module.finrank GenericField (ThinPoleKer GenericField i B Lpole Dcap w t₀ u g a b c')) :
    Module.finrank L (SingleSeedSlice L i B (h * Lpole) Dcap w t₀ u) ≤
      h * ((B + 1) * Lpole * triCount Dcap w t₀ u - K_low) +
      Module.finrank L
        (SingleSeedSlice L i B (h * Lpole) Dcap w t₀ u ⊓
          thinBlockPoleSpace Crt i Lpole g : Submodule L Source2) := by
  classical
  have hoth_ne : otherBlock i ≠ i := by fin_cases i <;> decide
  let BL : BlockLift D Crt i := blockLift hlo D Crt i
  let H_param : Polynomial Parameter := movingBlock D i
  let H_seed : Polynomial (Seed Parameter) := H_param.map MvPolynomial.C
  have hH_seed_monic (Lpole : ℕ) : (H_seed ^ Lpole).Monic :=
    (((movingBlock_degree hlo D i).monic).map MvPolynomial.C).pow Lpole

  let BasisIdx : Finset ((Fin 3 →₀ ℕ) × ℕ × ℕ) :=
    (triSupportFinset Dcap w t₀ u) ×ˢ ((Finset.range (h * Lpole)) ×ˢ (Finset.range (B + 1)))
  let basisParam (col : BasisIdx) : TrueSource2 Parameter :=
    MvPolynomial.monomial col.1.1
      (Polynomial.monomial col.1.2.1 (MvPolynomial.monomial (Finsupp.single i col.1.2.2) (1 : Parameter)))
  let basisField (F : Type) [Field F] (col : BasisIdx) : TrueSource2 F :=
    MvPolynomial.monomial col.1.1
      (Polynomial.monomial col.1.2.1 (MvPolynomial.monomial (Finsupp.single i col.1.2.2) (1 : F)))
  have hmap_basis (F : Type) [Field F] (φ : Parameter →+* F) (col : BasisIdx) :
      mapSourceRing φ (basisParam col) = basisField F col := by
    simp [mapSourceRing, basisParam, basisField]
  let outParam (r : Fin (g + 1)) (col : BasisIdx) : TrueSource2 Parameter :=
    modPolySource (H_seed ^ (Lpole - 2*r.1)) (clearedFwd2 Dcap H_seed BL.num BL.den (sourceHasse2Ring i r.1 (basisParam col)))
  let RowIdx : Finset (Fin (g + 1) × (Fin 3 →₀ ℕ) × ℕ × Exponent) :=
    Finset.univ.biUnion fun r : Fin (g + 1) =>
      Finset.univ.biUnion fun col : BasisIdx =>
        (outParam r col).support.biUnion fun e =>
          ((outParam r col).coeff e).support.biUnion fun a =>
            (((outParam r col).coeff e).coeff a).support.image fun s => (r, e, a, s)
  let eCol : BasisIdx ≃ Fin BasisIdx.card := Fintype.equivFinOfCardEq (Fintype.card_coe BasisIdx)
  let eRow : RowIdx ≃ Fin RowIdx.card := Fintype.equivFinOfCardEq (Fintype.card_coe RowIdx)
  let M : Matrix (Fin RowIdx.card) (Fin BasisIdx.card) Parameter :=
    Matrix.of fun row col =>
      let r0 := (eRow.symm row).1
      sourceCoeff2 (outParam r0.1 (eCol.symm col)) r0.2.1 r0.2.2.1 r0.2.2.2

  have hker_iff (F : Type) [Field F] (φ : Parameter →+* F) (hden : MvPolynomial.map φ BL.den ≠ 0)
      (v : Fin BasisIdx.card → F) :
      (M.map φ).mulVecLin v = 0 ↔
        ∀ r ≤ g,
          (MvPolynomial.C (((H_param.map φ).map (algebraMap F (SeedFrac F))) ^ (Lpole - 2*r)) : JetPolys2 (SeedFrac F)) ∣
            forward2Gen (H_param.map φ) (liftAt φ BL.num BL.den)
              (sourceHasse2Gen i r (∑ col : Fin BasisIdx.card, v col • basisField F (eCol.symm col))) := by
    set P_F : TrueSource2 F := ∑ col : Fin BasisIdx.card, v col • basisField F (eCol.symm col)
    set H_F : Polynomial (Seed F) := H_seed.map (MvPolynomial.map φ)
    have hH_F_monic (Lpole : ℕ) : (H_F ^ Lpole).Monic := by
      have hm := (hH_seed_monic Lpole).map (MvPolynomial.map φ)
      rwa [Polynomial.map_pow] at hm

    have hmulVec_iff : (M.map φ).mulVecLin v = 0 ↔
        ∀ r : Fin (g + 1),
          ∑ col : Fin BasisIdx.card, v col • mapSourceRing φ (outParam r (eCol.symm col)) = 0 := by
      constructor
      · intro hv r
        apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a; apply MvPolynomial.ext; intro s
        change sourceCoeff2 (∑ col, v col • mapSourceRing φ (outParam r (eCol.symm col))) e a s = 0
        simp only [sourceCoeff2, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
          Polynomial.finsetSum_coeff, Polynomial.coeff_smul, MvPolynomial.coeff_sum,
          MvPolynomial.coeff_smul, smul_eq_mul]
        by_cases hmem : (r, e, a, s) ∈ RowIdx
        · have hrow := congrFun hv (eRow ⟨(r, e, a, s), hmem⟩)
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
            Pi.zero_apply, M, Matrix.of_apply, Equiv.symm_apply_apply] at hrow
          rw [← hrow]
          apply Finset.sum_congr rfl; intro col _
          change v col * sourceCoeff2 (mapSourceRing φ (outParam r (eCol.symm col))) e a s =
            φ (sourceCoeff2 (outParam r (eCol.symm col)) e a s) * v col
          rw [coeff_mapSourceRing]; ring
        · apply Finset.sum_eq_zero; intro col _
          have h0 : sourceCoeff2 (outParam r (eCol.symm col)) e a s = 0 := by
            by_contra hnz
            apply hmem
            simp only [RowIdx, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
            refine ⟨r, eCol.symm col, e, MvPolynomial.mem_support_iff.mpr fun h => hnz (by simp [sourceCoeff2, h]),
              a, Polynomial.mem_support_iff.mpr fun h => hnz (by simp [sourceCoeff2, h]),
              s, MvPolynomial.mem_support_iff.mpr hnz, rfl⟩
          rw [show (((mapSourceRing φ (outParam r (eCol.symm col))).coeff e).coeff a).coeff s =
              sourceCoeff2 (mapSourceRing φ (outParam r (eCol.symm col))) e a s from rfl,
            coeff_mapSourceRing, h0, map_zero, mul_zero]
      · intro hsum
        funext row
        have hval := congrArg (fun X0 : TrueSource2 F =>
          sourceCoeff2 X0 (eRow.symm row).1.2.1 (eRow.symm row).1.2.2.1 (eRow.symm row).1.2.2.2)
          (hsum (eRow.symm row).1.1)
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
          Pi.zero_apply, M, Matrix.of_apply]
        simp only [sourceCoeff2, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
          Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul] at hval
        rw [show (((0 : TrueSource2 F).coeff _).coeff _).coeff _ = 0 from by simp] at hval
        rw [← hval]
        apply Finset.sum_congr rfl; intro col _
        change φ (sourceCoeff2 (outParam (eRow.symm row).1.1 (eCol.symm col)) _ _ _) * v col =
          v col * sourceCoeff2 (mapSourceRing φ (outParam (eRow.symm row).1.1 (eCol.symm col))) _ _ _
        rw [coeff_mapSourceRing]; ring
    rw [hmulVec_iff]

    have hstep (r : Fin (g + 1)) :
        (∑ col : Fin BasisIdx.card, v col • mapSourceRing φ (outParam r (eCol.symm col)) = 0) ↔
          (MvPolynomial.C (((H_param.map φ).map (algebraMap F (SeedFrac F))) ^ (Lpole - 2*r.1)) : JetPolys2 (SeedFrac F)) ∣
            forward2Gen (H_param.map φ) (liftAt φ BL.num BL.den) (sourceHasse2Gen i r.1 P_F) := by
      have hH_F_monic := hH_F_monic (Lpole - 2*r.1)
      have hH_seed_monic := hH_seed_monic (Lpole - 2*r.1)
      let toJet : TrueSource2 F →+* JetPolys2 (SeedFrac F) :=
        MvPolynomial.map (Polynomial.mapRingHom (algebraMap (Seed F) (SeedFrac F)))
      have htoJet_inj : Function.Injective toJet :=
        MvPolynomial.map_injective _ (Polynomial.map_injective _ (IsFractionRing.injective (Seed F) (SeedFrac F)))
      have hH_jet : (H_F ^ (Lpole - 2*r.1)).map (algebraMap (Seed F) (SeedFrac F)) =
          ((H_param.map φ).map (algebraMap F (SeedFrac F))) ^ (Lpole - 2*r.1) := by
        rw [Polynomial.map_pow]
        congr 1
        simp only [H_F, H_seed, Polynomial.map_map]
        apply congrArg (fun ψ : Parameter →+* SeedFrac F => H_param.map ψ)
        apply RingHom.ext; intro x
        simp only [RingHom.comp_apply, MvPolynomial.map_C]
        rw [IsScalarTower.algebraMap_apply F (Seed F) (SeedFrac F), MvPolynomial.algebraMap_eq]

      have hterm_jet (col : Fin BasisIdx.card) :
          toJet (mapSourceRing φ (clearedFwd2 Dcap H_seed BL.num BL.den
              (sourceHasse2Ring i r.1 (basisParam (eCol.symm col))))) =
            MvPolynomial.C (Polynomial.C (seedEmbed φ BL.den ^ Dcap)) *
              forward2Gen (H_param.map φ) (liftAt φ BL.num BL.den)
                (sourceHasse2Gen i r.1 (basisField F (eCol.symm col))) := by
        have hcomp : toJet.comp (mapSourceRing φ) = MvPolynomial.map (Polynomial.mapRingHom (seedEmbed φ)) := by
          apply MvPolynomial.ringHom_ext
          · intro p
            simp only [RingHom.comp_apply, toJet, mapSourceRing, MvPolynomial.map_C,
              Polynomial.coe_mapRingHom, Polynomial.map_map]; rfl
          · intro j; simp [toJet, mapSourceRing]
        rw [← RingHom.comp_apply, hcomp, map_clearedFwd2_eq φ Dcap H_param BL.num BL.den hden]
        · rw [map_sourceHasse2Ring, hmap_basis, sourceHasse2Ring_eq_gen]
        · intro e he
          have hmem := (eCol.symm col).2
          simp only [BasisIdx, Finset.mem_product, mem_triSupportFinset, TriSupport] at hmem
          by_cases heq : e = (eCol.symm col).1.1
          · subst heq; exact hmem.1.1
          · exfalso
            have h0 : (sourceHasse2Ring i r.1 (basisParam (eCol.symm col))).coeff e = 0 := by
              apply Polynomial.ext; intro a
              rw [coeff_sourceHasse2Ring]
              have : (basisParam (eCol.symm col)).coeff e = 0 := by
                simp [basisParam, MvPolynomial.coeff_monomial, Ne.symm heq]
              rw [this, Polynomial.coeff_zero, map_zero]
            exact MvPolynomial.mem_support_iff.mp he h0
      have hsum_mod :
          ∑ col : Fin BasisIdx.card, v col • mapSourceRing φ (outParam r (eCol.symm col)) =
            modPolySource (H_F ^ (Lpole - 2*r.1))
              (∑ col : Fin BasisIdx.card,
                v col • mapSourceRing φ (clearedFwd2 Dcap H_seed BL.num BL.den
                  (sourceHasse2Ring i r.1 (basisParam (eCol.symm col))))) := by
        have hmod_sum : ∀ (S : Finset (Fin BasisIdx.card)) (f : Fin BasisIdx.card → TrueSource2 F),
            modPolySource (H_F ^ (Lpole - 2*r.1)) (∑ x ∈ S, f x) = ∑ x ∈ S, modPolySource (H_F ^ (Lpole - 2*r.1)) (f x) := by
          intro S f; induction S using Finset.induction_on with
          | empty => simp [modPolySource]
          | insert x S hx ih => rw [Finset.sum_insert hx, modPolySource_add _ hH_F_monic, ih, Finset.sum_insert hx]
        rw [hmod_sum]
        apply Finset.sum_congr rfl; intro col _
        rw [modPolySource_smul _ hH_F_monic]
        congr 1
        dsimp only [outParam]
        rw [map_modPolySource φ (H_seed ^ (Lpole - 2*r.1)) hH_seed_monic, Polynomial.map_pow]
      set W_F : TrueSource2 F :=
        ∑ col : Fin BasisIdx.card,
          v col • mapSourceRing φ (clearedFwd2 Dcap H_seed BL.num BL.den
            (sourceHasse2Ring i r.1 (basisParam (eCol.symm col))))
      have hW_jet : toJet W_F =
          MvPolynomial.C (Polynomial.C (seedEmbed φ BL.den ^ Dcap)) *
            forward2Gen (H_param.map φ) (liftAt φ BL.num BL.den) (sourceHasse2Gen i r.1 P_F) := by
        have hsmul_toJet (c : F) (X0 : TrueSource2 F) : toJet (c • X0) = c • toJet X0 := by
          apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a
          simp only [toJet, MvPolynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
            MvPolynomial.coeff_smul, Polynomial.coeff_smul]
          rw [MvPolynomial.smul_eq_C_mul, map_mul, Algebra.smul_def]
          congr 1
        dsimp only [W_F, P_F]
        rw [map_sum, map_sum, map_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro col _
        rw [hsmul_toJet, hterm_jet, map_smul, map_smul, mul_smul_comm]
      rw [hsum_mod]
      have hdF_ne : seedEmbed φ BL.den ^ Dcap ≠ 0 :=
        pow_ne_zero Dcap (seedEmbed_ne_zero φ hden)
      constructor
      · intro hmod0
        have hdvd_W : (MvPolynomial.C (((H_param.map φ).map (algebraMap F (SeedFrac F))) ^ (Lpole - 2*r.1)) :
            JetPolys2 (SeedFrac F)) ∣ toJet W_F := by
          have hcoeff : ∀ e, ((H_param.map φ).map (algebraMap F (SeedFrac F))) ^ (Lpole - 2*r.1) ∣ (toJet W_F).coeff e := by
            intro e
            have he0 : W_F.coeff e %ₘ (H_F ^ (Lpole - 2*r.1)) = 0 := by
              have := congrArg (fun X0 : TrueSource2 F => X0.coeff e) hmod0
              rwa [coeff_modPolySource _ hH_F_monic, AddMonoidAlgebra.coeff_zero] at this
            have hd := (Polynomial.modByMonic_eq_zero_iff_dvd hH_F_monic).mp he0
            have hm := map_dvd (Polynomial.mapRingHom (algebraMap (Seed F) (SeedFrac F))) hd
            simpa only [toJet, MvPolynomial.coeff_map, Polynomial.coe_mapRingHom, hH_jet] using hm
          let Hp := ((H_param.map φ).map (algebraMap F (SeedFrac F))) ^ (Lpole - 2*r.1)
          have hHp_monic : Hp.Monic := (((movingBlock_degree hlo D i).monic.map φ).map _).pow (Lpole - 2*r.1)
          refine ⟨∑ e ∈ (toJet W_F).support, MvPolynomial.monomial e ((toJet W_F).coeff e /ₘ Hp), ?_⟩
          apply MvPolynomial.ext; intro e
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
          simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
          split_ifs with he
          · have hrem := (Polynomial.modByMonic_eq_zero_iff_dvd hHp_monic).mpr (hcoeff e)
            have hdiv := Polynomial.modByMonic_add_div ((toJet W_F).coeff e) Hp
            rw [hrem, zero_add] at hdiv; exact hdiv.symm
          · simp [show (toJet W_F).coeff e = 0 by simpa using he]
        rw [hW_jet] at hdvd_W
        obtain ⟨Q0, hQ0⟩ := hdvd_W
        refine ⟨MvPolynomial.C (Polynomial.C (seedEmbed φ BL.den ^ Dcap)⁻¹) * Q0, ?_⟩
        have hmul := congrArg (fun X0 : JetPolys2 (SeedFrac F) =>
          MvPolynomial.C (Polynomial.C (seedEmbed φ BL.den ^ Dcap)⁻¹) * X0) hQ0
        have hinv : (MvPolynomial.C (Polynomial.C (seedEmbed φ BL.den ^ Dcap)⁻¹) : JetPolys2 (SeedFrac F)) *
            MvPolynomial.C (Polynomial.C (seedEmbed φ BL.den ^ Dcap)) = 1 := by
          rw [← map_mul MvPolynomial.C, ← map_mul Polynomial.C, inv_mul_cancel₀ hdF_ne, map_one, map_one]
        calc forward2Gen (H_param.map φ) (liftAt φ BL.num BL.den) (sourceHasse2Gen i r.1 P_F)
            = 1 * forward2Gen (H_param.map φ) (liftAt φ BL.num BL.den) (sourceHasse2Gen i r.1 P_F) := (one_mul _).symm
          _ = MvPolynomial.C (Polynomial.C (seedEmbed φ BL.den ^ Dcap)⁻¹) *
                (MvPolynomial.C (Polynomial.C (seedEmbed φ BL.den ^ Dcap)) *
                  forward2Gen (H_param.map φ) (liftAt φ BL.num BL.den) (sourceHasse2Gen i r.1 P_F)) := by
              rw [← mul_assoc, hinv]
          _ = MvPolynomial.C (Polynomial.C (seedEmbed φ BL.den ^ Dcap)⁻¹) *
                (MvPolynomial.C (((H_param.map φ).map (algebraMap F (SeedFrac F))) ^ (Lpole - 2*r.1)) * Q0) := hmul
          _ = _ := by ring
      · intro hdvd
        apply MvPolynomial.ext; intro e
        rw [coeff_modPolySource _ hH_F_monic, show (0 : TrueSource2 F).coeff e = 0 from by simp]
        apply Polynomial.map_injective (algebraMap (Seed F) (SeedFrac F))
          (IsFractionRing.injective (Seed F) (SeedFrac F))
        rw [Polynomial.map_zero, Polynomial.map_modByMonic _ hH_F_monic, hH_jet]
        have hHp_monic : (((H_param.map φ).map (algebraMap F (SeedFrac F))) ^ (Lpole - 2*r.1)).Monic :=
          (((movingBlock_degree hlo D i).monic.map φ).map _).pow (Lpole - 2*r.1)
        apply (Polynomial.modByMonic_eq_zero_iff_dvd hHp_monic).mpr
        have hd2 : (MvPolynomial.C (((H_param.map φ).map (algebraMap F (SeedFrac F))) ^ (Lpole - 2*r.1)) :
            JetPolys2 (SeedFrac F)) ∣ toJet W_F := by
          rw [hW_jet]; exact dvd_mul_of_dvd_right hdvd _
        obtain ⟨Q0, hQ0⟩ := hd2
        have hc := congrArg (fun X0 : JetPolys2 (SeedFrac F) => X0.coeff e) hQ0
        rw [MvPolynomial.coeff_C_mul] at hc
        change ((toJet W_F).coeff e) = _ at hc
        change _ ∣ (toJet W_F).coeff e
        rw [hc]; exact dvd_mul_right _ _
    constructor
    · intro h r hr; exact (hstep ⟨r, by omega⟩).mp (h ⟨r, by omega⟩)
    · intro h r; exact (hstep r).mpr (h r.1 (by omega))

  let toSlice (F : Type) [Field F] : (Fin BasisIdx.card → F) →ₗ[F] SingleSeedSlice F i B (h * Lpole) Dcap w t₀ u :=
    { toFun := fun v => ⟨∑ col : Fin BasisIdx.card, v col • basisField F (eCol.symm col), by
        refine Submodule.sum_mem _ fun col _ => Submodule.smul_mem _ _ ?_
        intro e a s hne
        have hx := (eCol.symm col).2
        simp only [BasisIdx, Finset.mem_product, mem_triSupportFinset, Finset.mem_range] at hx
        simp only [sourceCoeff2, basisField, MvPolynomial.coeff_monomial] at hne
        split_ifs at hne with h1
        · subst h1
          rw [Polynomial.coeff_monomial, Finsupp.single_apply] at hne
          split_ifs at hne with h2
          · subst h2
            rw [MvPolynomial.coeff_monomial] at hne
            split_ifs at hne with h3
            · subst h3; exact ⟨hx.1, hx.2.1, by simp; omega, Finsupp.single_eq_of_ne hoth_ne⟩
            · exact (hne rfl).elim
          · simp at hne
        · simp at hne⟩
      map_add' := fun v1 v2 => by
        apply Subtype.ext; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        apply Subtype.ext; simp [Finset.smul_sum, smul_smul] }
  have htoSlice_inj (F : Type) [Field F] : Function.Injective (toSlice F) := by
    intro v1 v2 hv
    funext col
    have hval := congrArg (fun P : SingleSeedSlice F i B (h * Lpole) Dcap w t₀ u =>
      sourceCoeff2 P.1 (eCol.symm col).1.1 (eCol.symm col).1.2.1
        (Finsupp.single i (eCol.symm col).1.2.2)) hv
    have hcoeff (v : Fin BasisIdx.card → F) :
        sourceCoeff2 (toSlice F v).1 (eCol.symm col).1.1 (eCol.symm col).1.2.1
          (Finsupp.single i (eCol.symm col).1.2.2) = v col := by
      simp only [toSlice, LinearMap.coe_mk, AddHom.coe_mk, sourceCoeff2, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_smul, Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul]
      rw [Finset.sum_eq_single col]
      · simp [basisField]
      · intro col' _ hne
        by_cases h1 : (eCol.symm col').1.1 = (eCol.symm col).1.1
        · by_cases h2 : (eCol.symm col').1.2.1 = (eCol.symm col).1.2.1
          · have h3 : Finsupp.single i (eCol.symm col').1.2.2 ≠ Finsupp.single i (eCol.symm col).1.2.2 := by
              intro heq
              have h3' := congrArg (fun f : Exponent => f i) heq
              simp only [Finsupp.single_eq_same] at h3'
              exact hne (eCol.symm.injective (Subtype.ext (Prod.ext h1 (Prod.ext h2 h3'))))
            simp [basisField, h1, h2, h3]
          · simp [basisField, h1, h2]
        · simp [basisField, h1]
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    rw [hcoeff v1, hcoeff v2] at hval; exact hval
  have hBasis_card : BasisIdx.card = (B + 1) * (h * Lpole) * triCount Dcap w t₀ u := by
    simp only [BasisIdx, Finset.card_product, card_triSupportFinset, Finset.card_range]; ring
  have htoSlice_bij (F : Type) [Field F] : Function.Bijective (toSlice F) := by
    haveI : Module.Finite F (SingleSeedSlice F i B (h * Lpole) Dcap w t₀ u) :=
      (singleSeedSlice_finite_and_finrank F i B (h * Lpole) Dcap w t₀ u).1
    refine ⟨htoSlice_inj F, ?_⟩
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj (htoSlice_inj F), Module.finrank_fin_fun,
      (singleSeedSlice_finite_and_finrank F i B (h * Lpole) Dcap w t₀ u).2, hBasis_card]

  have hspec_ker : Module.finrank L (LinearMap.ker (M.map specialPoint).mulVecLin) ≤
      Module.finrank L (SingleSeedSlice L i B (h * Lpole) Dcap w t₀ u ⊓
        thinBlockPoleSpace Crt i Lpole g : Submodule L Source2) := by
    haveI : Module.Finite L (SingleSeedSlice L i B (h * Lpole) Dcap w t₀ u) :=
      (singleSeedSlice_finite_and_finrank L i B (h * Lpole) Dcap w t₀ u).1
    haveI : Module.Finite L (SingleSeedSlice L i B (h * Lpole) Dcap w t₀ u ⊓
        thinBlockPoleSpace Crt i Lpole g : Submodule L Source2) :=
      Module.Finite.of_injective (Submodule.inclusion inf_le_left)
        (Submodule.inclusion_injective inf_le_left)
    let incl : LinearMap.ker (M.map specialPoint).mulVecLin →ₗ[L]
        (SingleSeedSlice L i B (h * Lpole) Dcap w t₀ u ⊓
          thinBlockPoleSpace Crt i Lpole g : Submodule L Source2) :=
      { toFun := fun v => ⟨(toSlice L v.1).1, (toSlice L v.1).2, fun r hr => by
          have hv := (hker_iff L specialPoint BL.specialDen v.1).mp (LinearMap.mem_ker.mp v.2) r hr
          rw [movingBlock_spec, BL.specialLift, ← sourceHasse2_eq_gen] at hv
          exact hv⟩
        map_add' := fun x y => by
          apply Subtype.ext
          change (toSlice L (x.1 + y.1)).1 = (toSlice L x.1).1 + (toSlice L y.1).1
          rw [map_add]; rfl
        map_smul' := fun c x => by
          apply Subtype.ext
          change (toSlice L (c • x.1)).1 = c • (toSlice L x.1).1
          rw [map_smul]; rfl }
    have hinj : Function.Injective incl := fun x y hxy =>
      Subtype.ext (htoSlice_inj L (Subtype.ext (congrArg
        (fun z : (SingleSeedSlice L i B (h * Lpole) Dcap w t₀ u ⊓
          thinBlockPoleSpace Crt i Lpole g : Submodule L Source2) => (z : Source2)) hxy)))
    exact LinearMap.finrank_le_finrank_of_injective hinj

  have hgen_ker : h * K_low ≤
      Module.finrank GenericField (LinearMap.ker (M.map genericPoint).mulVecLin) := by
    obtain ⟨α, hα_inj, hα_prod, hα_root⟩ := genericBlock_splits_simple hlo hhi D i

    let crtMap : SingleSeedSlice GenericField i B (h * Lpole) Dcap w t₀ u →ₗ[GenericField]
        (Fin h → SingleSeedSlice GenericField i B Lpole Dcap w t₀ u) :=
      LinearMap.pi fun t_idx =>
        { toFun := fun P => ⟨modXGen Lpole (shiftXGen (α t_idx) P.1), fun e a s hnz => by
            simp only [sourceCoeff2, coeff_modXGen] at hnz
            split_ifs at hnz with hlt
            ·
              have hne_coeff : (((shiftXGen (α t_idx) P.1).coeff e).coeff a).coeff s ≠ 0 := hnz
              have hP_supp : TriSupport Dcap w t₀ u e ∧ s i ≤ B ∧ s (otherBlock i) = 0 := by
                have hP_e : ∃ b, sourceCoeff2 P.1 e b s ≠ 0 := by
                  by_contra h0; push Not at h0
                  apply hne_coeff
                  have hzero : ((Polynomial.taylor (MvPolynomial.C (α t_idx)) (P.1.coeff e)).coeff a).coeff s = 0 := by
                    rw [(P.1.coeff e).as_sum_support, map_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
                    apply Finset.sum_eq_zero; intro b _
                    have hmon : Polynomial.taylor (MvPolynomial.C (α t_idx)) (Polynomial.monomial b ((P.1.coeff e).coeff b)) =
                        Polynomial.C ((P.1.coeff e).coeff b) * (Polynomial.X + Polynomial.C (MvPolynomial.C (α t_idx))) ^ b := by
                      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.taylorAlgHom_apply,
                        map_mul, map_pow, Polynomial.taylorAlgHom_apply, Polynomial.taylorAlgHom_apply,
                        Polynomial.taylor_C, Polynomial.taylor_X]
                    rw [hmon, Polynomial.coeff_C_mul]
                    have hc_const : ∃ c0 : GenericField,
                        (((Polynomial.X + Polynomial.C (MvPolynomial.C (α t_idx) : Seed GenericField)) ^ b).coeff a) =
                          MvPolynomial.C c0 := by
                      rw [add_pow, Polynomial.finsetSum_coeff]
                      by_cases hab : a ≤ b
                      · refine ⟨(b.choose a : GenericField) * (α t_idx) ^ (b - a), ?_⟩
                        rw [Finset.sum_eq_single a]
                        · rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
                            Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, Polynomial.coeff_C_zero,
                            ← map_pow MvPolynomial.C, ← MvPolynomial.C_eq_natCast, ← map_mul MvPolynomial.C]; ring_nf
                        · intro j _ hja
                          rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
                            Polynomial.coeff_X_pow_mul']
                          split_ifs with hja'
                          · rw [Polynomial.coeff_C, if_neg (by omega)]
                          · rfl
                        · intro h'; exact (h' (Finset.mem_range.mpr (by omega))).elim
                      · refine ⟨0, ?_⟩
                        rw [map_zero]; apply Finset.sum_eq_zero; intro j hj
                        rw [Finset.mem_range] at hj
                        rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
                          Polynomial.coeff_X_pow_mul', if_pos (by omega), Polynomial.coeff_C, if_neg (by omega)]
                    obtain ⟨c0, hc0⟩ := hc_const
                    rw [hc0, mul_comm, MvPolynomial.coeff_C_mul, show ((P.1.coeff e).coeff b).coeff s = 0 from h0 b, mul_zero]
                  exact hzero
                obtain ⟨b, hb⟩ := hP_e
                have hp := P.2 e b s hb
                exact ⟨hp.1, hp.2.2.1, hp.2.2.2⟩
              exact ⟨hP_supp.1, hlt, hP_supp.2.1, hP_supp.2.2⟩
            · simp at hnz⟩
          map_add' := fun P Q => by apply Subtype.ext; simp [map_add]
          map_smul' := fun c P => by apply Subtype.ext; simp [map_smul] }

    have hcrt_inj : Function.Injective crtMap := by
      rw [injective_iff_map_eq_zero]
      intro P hP
      apply Subtype.ext
      apply MvPolynomial.ext; intro e
      apply Polynomial.ext; intro a
      apply MvPolynomial.ext; intro s
      change sourceCoeff2 P.1 e a s = 0

      let f : Polynomial GenericField := (P.1.coeff e).map (MvPolynomial.eval₂Hom (RingHom.id GenericField) fun _ => 0)

      let coeffS : Polynomial (Seed GenericField) →ₗ[GenericField] Polynomial GenericField :=
        { toFun := fun q => ∑ b ∈ q.support, Polynomial.monomial b ((q.coeff b).coeff s)
          map_add' := fun q1 q2 => by
            apply Polynomial.ext; intro b
            simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply, Polynomial.coeff_add]
            rw [Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq']
            by_cases h1 : b ∈ q1.support <;> by_cases h2 : b ∈ q2.support <;> by_cases h12 : b ∈ (q1 + q2).support <;>
              simp_all [Polynomial.notMem_support_iff]
            have h0 := congrArg (fun p : Seed GenericField => p.coeff s) h12
            simpa [MvPolynomial.coeff_add] using h0.symm
          map_smul' := fun c q => by
            apply Polynomial.ext; intro b
            simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply,
              Polynomial.coeff_smul, RingHom.id_apply, smul_eq_mul]
            rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
            by_cases h1 : b ∈ q.support <;> by_cases h2 : b ∈ (c • q).support <;>
              simp_all [Polynomial.notMem_support_iff, MvPolynomial.coeff_smul, smul_eq_mul] }
      have hcoeffS_coeff (q : Polynomial (Seed GenericField)) (b : ℕ) :
          (coeffS q).coeff b = (q.coeff b).coeff s := by
        simp only [coeffS, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.finsetSum_coeff,
          Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq']
        split_ifs with hb
        · rfl
        · rw [Polynomial.notMem_support_iff.mp hb]; simp
      set q0 : Polynomial GenericField := coeffS (P.1.coeff e)

      have hq0_deg : ∀ b, h * Lpole ≤ b → q0.coeff b = 0 := by
        intro b hb
        rw [hcoeffS_coeff]
        by_contra hnz
        exact not_lt_of_ge hb (P.2 e b s hnz).2.1

      have hdvd_each : ∀ t_idx : Fin h, (Polynomial.X - Polynomial.C (α t_idx)) ^ Lpole ∣ q0 := by
        intro t_idx
        have ht0 := congrFun hP t_idx
        have hmod0 : modXGen Lpole (shiftXGen (α t_idx) P.1) = 0 := congrArg Subtype.val ht0
        have htay_q0 : ∀ k < Lpole, (Polynomial.taylor (α t_idx) q0).coeff k = 0 := by
          intro k hk
          have hck := congrArg (fun X0 : TrueSource2 GenericField => ((X0.coeff e).coeff k).coeff s) hmod0
          simp only [coeff_modXGen, if_pos hk] at hck
          have h00 : (((0 : TrueSource2 GenericField).coeff e).coeff k).coeff s = 0 := by simp
          rw [h00] at hck

          have heq : (Polynomial.taylor (α t_idx) q0).coeff k =
              ((Polynomial.taylor (MvPolynomial.C (α t_idx)) (P.1.coeff e)).coeff k).coeff s := by
            have hcoeffS_tay : coeffS (Polynomial.taylor (MvPolynomial.C (α t_idx)) (P.1.coeff e)) =
                Polynomial.taylor (α t_idx) q0 := by

              have hmon (b : ℕ) (v : Seed GenericField) :
                  coeffS (Polynomial.taylor (MvPolynomial.C (α t_idx)) (Polynomial.monomial b v)) =
                    Polynomial.taylor (α t_idx) (coeffS (Polynomial.monomial b v)) := by
                apply Polynomial.ext; intro j
                rw [hcoeffS_coeff]
                have hm1 : Polynomial.taylor (MvPolynomial.C (α t_idx)) (Polynomial.monomial b v) =
                    Polynomial.C v * (Polynomial.X + Polynomial.C (MvPolynomial.C (α t_idx))) ^ b := by
                  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.taylorAlgHom_apply,
                    map_mul, map_pow, Polynomial.taylorAlgHom_apply, Polynomial.taylorAlgHom_apply,
                    Polynomial.taylor_C, Polynomial.taylor_X]
                have hm2 : coeffS (Polynomial.monomial b v) = Polynomial.monomial b (v.coeff s) := by
                  apply Polynomial.ext; intro l
                  rw [hcoeffS_coeff, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
                  by_cases hbl : b = l <;> simp [hbl]
                have hm3 : Polynomial.taylor (α t_idx) (Polynomial.monomial b (v.coeff s)) =
                    Polynomial.C (v.coeff s) * (Polynomial.X + Polynomial.C (α t_idx)) ^ b := by
                  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.taylorAlgHom_apply,
                    map_mul, map_pow, Polynomial.taylorAlgHom_apply, Polynomial.taylorAlgHom_apply,
                    Polynomial.taylor_C, Polynomial.taylor_X]
                rw [hm1, hm2, hm3, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
                  add_pow, add_pow, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
                by_cases hjb : j ≤ b
                · rw [Finset.sum_eq_single j, Finset.sum_eq_single j]
                  · rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
                      Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, Polynomial.coeff_C_zero,
                      ← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
                      Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, Polynomial.coeff_C_zero,
                      ← map_pow MvPolynomial.C, ← MvPolynomial.C_eq_natCast, ← map_mul MvPolynomial.C,
                      mul_comm v, MvPolynomial.coeff_C_mul]; ring
                  · intro l _ hlj
                    rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
                      Polynomial.coeff_X_pow_mul']
                    split_ifs <;> [rw [Polynomial.coeff_C, if_neg (by omega)]; rfl]
                  · intro h'; exact (h' (Finset.mem_range.mpr (by omega))).elim
                  · intro l _ hlj
                    rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
                      Polynomial.coeff_X_pow_mul']
                    split_ifs <;> [rw [Polynomial.coeff_C, if_neg (by omega)]; rfl]
                  · intro h'; exact (h' (Finset.mem_range.mpr (by omega))).elim
                · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
                  · simp
                  · intro l hl; rw [Finset.mem_range] at hl
                    rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
                      Polynomial.coeff_X_pow_mul', if_pos (by omega), Polynomial.coeff_C, if_neg (by omega)]
                  · intro l hl; rw [Finset.mem_range] at hl
                    rw [← map_pow Polynomial.C, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul Polynomial.C,
                      Polynomial.coeff_X_pow_mul', if_pos (by omega), Polynomial.coeff_C, if_neg (by omega)]
              conv_lhs => rw [(P.1.coeff e).as_sum_support, map_sum, map_sum]
              conv_rhs => rw [show q0 = coeffS (P.1.coeff e) from rfl, (P.1.coeff e).as_sum_support, map_sum, map_sum]
              exact Finset.sum_congr rfl fun b _ => hmon b _
            rw [← hcoeffS_tay, hcoeffS_coeff]
          rw [heq]; exact hck
        have hdvd_X : Polynomial.X ^ Lpole ∣ Polynomial.taylor (α t_idx) q0 := by
          rw [Polynomial.X_pow_dvd_iff]; exact htay_q0
        have h1 := map_dvd (Polynomial.taylorAlgHom (R := GenericField) (-(α t_idx))).toRingHom hdvd_X
        simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Polynomial.taylorAlgHom_apply,
          map_pow, Polynomial.taylor_X, map_neg, sub_eq_add_neg, Polynomial.taylor_taylor,
          neg_add_cancel, Polynomial.taylor_zero] using h1

      have hdvd_prod : (∏ t_idx : Fin h, (Polynomial.X - Polynomial.C (α t_idx)) ^ Lpole) ∣ q0 := by
        apply Finset.prod_dvd_of_coprime
        · intro t1 _ t2 _ hne
          apply IsCoprime.pow
          exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun h => hne (hα_inj h))))
        · intro t_idx _; exact hdvd_each t_idx
      have hpow_prod : ∏ t_idx : Fin h, (Polynomial.X - Polynomial.C (α t_idx)) ^ Lpole =
          (∏ t_idx : Fin h, (Polynomial.X - Polynomial.C (α t_idx))) ^ Lpole := Finset.prod_pow _ _ _
      rw [hpow_prod, ← hα_prod] at hdvd_prod
      have hq0_zero : q0 = 0 := by
        by_contra hqne
        have hdeg_le : ((genericBlock D i) ^ Lpole).natDegree ≤ q0.natDegree :=
          Polynomial.natDegree_le_of_dvd hdvd_prod hqne
        have hdeg_H : ((genericBlock D i) ^ Lpole).natDegree = h * Lpole := by
          rw [Polynomial.natDegree_pow, ((movingBlock_degree hlo D i).monic.natDegree_map _).trans
            (movingBlock_degree hlo D i).natDegree_eq, mul_comm]
        have hlt : q0.natDegree < h * Lpole := by
          by_contra hge; push Not at hge
          exact Polynomial.leadingCoeff_ne_zero.mpr hqne (hq0_deg q0.natDegree hge)
        omega
      have hc := congrArg (fun f : Polynomial GenericField => f.coeff a) hq0_zero
      rwa [hcoeffS_coeff, Polynomial.coeff_zero] at hc

    have hcrt_bij : Function.Bijective crtMap := by
      haveI : Module.Finite GenericField (SingleSeedSlice GenericField i B (h * Lpole) Dcap w t₀ u) :=
        (singleSeedSlice_finite_and_finrank GenericField i B (h * Lpole) Dcap w t₀ u).1
      haveI : Module.Finite GenericField (SingleSeedSlice GenericField i B Lpole Dcap w t₀ u) :=
        (singleSeedSlice_finite_and_finrank GenericField i B Lpole Dcap w t₀ u).1
      apply linearEquiv_finrank_eq_of_injective crtMap hcrt_inj
      rw [(singleSeedSlice_finite_and_finrank GenericField i B (h * Lpole) Dcap w t₀ u).2,
        Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, (singleSeedSlice_finite_and_finrank GenericField i B Lpole Dcap w t₀ u).2]
      ring

    let K_at (t_idx : Fin h) : Submodule GenericField (SingleSeedSlice GenericField i B Lpole Dcap w t₀ u) :=
      ThinPoleKer GenericField i B Lpole Dcap w t₀ u g
        (-((D.offset i).map constGeneric).eval (α t_idx))
        (((D.constant i).map constGeneric).eval (α t_idx))
        (((D.slope i).map constGeneric).eval (α t_idx))
    let K_prod : Submodule GenericField (Fin h → SingleSeedSlice GenericField i B Lpole Dcap w t₀ u) :=
      Submodule.pi Set.univ fun t_idx => K_at t_idx

    let crtEquiv := LinearEquiv.ofBijective crtMap hcrt_bij
    let sliceEquiv := LinearEquiv.ofBijective (toSlice GenericField) (htoSlice_bij GenericField)
    let K_pre : Submodule GenericField (Fin BasisIdx.card → GenericField) :=
      K_prod.comap (crtEquiv.toLinearMap.comp sliceEquiv.toLinearMap)
    have hK_le : K_pre ≤ LinearMap.ker (M.map genericPoint).mulVecLin := by
      intro v hv
      rw [LinearMap.mem_ker, hker_iff GenericField genericPoint (generic_den BL.specialDen) v]
      intro r hr
      set P_F := (toSlice GenericField v).1

      have hdvd_t (t_idx : Fin h) :
          (MvPolynomial.C ((Polynomial.X - Polynomial.C (algebraMap GenericField (SeedFrac GenericField) (α t_idx))) ^ (Lpole - 2*r) :
              Polynomial (SeedFrac GenericField)) : JetPolys2 (SeedFrac GenericField)) ∣
            forward2Gen (genericBlock D i) (liftAt genericPoint BL.num BL.den) (sourceHasse2Gen i r P_F) := by
        have hker_mod := hv t_idx (Set.mem_univ _) r hr

        have hker_full : (MvPolynomial.C (Polynomial.X ^ (Lpole - 2*r) : Polynomial (SeedFrac GenericField)) :
              JetPolys2 (SeedFrac GenericField)) ∣
            forward2Gen Polynomial.X
              (Polynomial.C (residue i (-((D.offset i).map constGeneric).eval (α t_idx))
                (((D.constant i).map constGeneric).eval (α t_idx))
                (((D.slope i).map constGeneric).eval (α t_idx))))
              (shiftXGen (α t_idx) (sourceHasse2Gen i r P_F)) := by
          rw [shiftXGen_sourceHasse2Gen]
          have hsub := dvd_sub_modXGen Lpole (shiftXGen (α t_idx) P_F)

          have hsub_hasse : (MvPolynomial.C (Polynomial.X ^ Lpole : Polynomial (Seed GenericField)) :
                TrueSource2 GenericField) ∣
              (sourceHasse2Gen i r (shiftXGen (α t_idx) P_F) -
                sourceHasse2Gen i r (modXGen Lpole (shiftXGen (α t_idx) P_F))) := by
            rw [← map_sub]
            obtain ⟨W0, hW0⟩ := hsub
            refine ⟨sourceHasse2Gen i r W0, ?_⟩
            apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a
            rw [coeff_sourceHasse2Gen, hW0, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
              Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
            split_ifs
            · rw [coeff_sourceHasse2Gen]
            · rw [map_zero]
          have hsub_fwd := map_dvd (forward2Gen Polynomial.X
            (Polynomial.C (residue i (-((D.offset i).map constGeneric).eval (α t_idx))
              (((D.constant i).map constGeneric).eval (α t_idx))
              (((D.slope i).map constGeneric).eval (α t_idx))))).toRingHom hsub_hasse
          have hC_X : forward2Gen Polynomial.X
              (Polynomial.C (residue i (-((D.offset i).map constGeneric).eval (α t_idx))
                (((D.constant i).map constGeneric).eval (α t_idx))
                (((D.slope i).map constGeneric).eval (α t_idx))))
              (MvPolynomial.C (Polynomial.X ^ Lpole : Polynomial (Seed GenericField))) =
              MvPolynomial.C (Polynomial.X ^ Lpole) := by
            change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C _) = _
            rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Polynomial.coe_mapRingHom,
              Polynomial.map_pow, Polynomial.map_X]
          change forward2Gen Polynomial.X
              (Polynomial.C (residue i (-((D.offset i).map constGeneric).eval (α t_idx))
                (((D.constant i).map constGeneric).eval (α t_idx))
                (((D.slope i).map constGeneric).eval (α t_idx))))
              (MvPolynomial.C (Polynomial.X ^ Lpole : Polynomial (Seed GenericField))) ∣
            forward2Gen Polynomial.X
              (Polynomial.C (residue i (-((D.offset i).map constGeneric).eval (α t_idx))
                (((D.constant i).map constGeneric).eval (α t_idx))
                (((D.slope i).map constGeneric).eval (α t_idx))))
              (sourceHasse2Gen i r (shiftXGen (α t_idx) P_F) -
                sourceHasse2Gen i r (modXGen Lpole (shiftXGen (α t_idx) P_F))) at hsub_fwd
          rw [hC_X, map_sub] at hsub_fwd
          have hcrt_val : ((crtEquiv.toLinearMap.comp sliceEquiv.toLinearMap) v t_idx).1 =
              modXGen Lpole (shiftXGen (α t_idx) P_F) := rfl
          rw [hcrt_val] at hker_mod
          have hsmall : (MvPolynomial.C (Polynomial.X ^ (Lpole-2*r) : Polynomial (SeedFrac GenericField)) :
              JetPolys2 (SeedFrac GenericField)) ∣ MvPolynomial.C (Polynomial.X ^ Lpole) :=
            map_dvd MvPolynomial.C (pow_dvd_pow Polynomial.X (Nat.sub_le _ _))
          have hadd := dvd_add (dvd_trans hsmall hsub_fwd) hker_mod
          simpa [sub_add_cancel] using hadd
        exact forward2Gen_factor_shift (α t_idx) (Lpole - 2*r) (genericBlock D i)
          (liftAt genericPoint BL.num BL.den)
          (residue i (-((D.offset i).map constGeneric).eval (α t_idx))
            (((D.constant i).map constGeneric).eval (α t_idx))
            (((D.slope i).map constGeneric).eval (α t_idx)))
          (hα_root t_idx)
          (generic_centre_single hlo D Crt i (α t_idx) (hα_root t_idx)
            (constant_eval_ne_zero hlo D i (hα_root t_idx)))
          (sourceHasse2Gen i r P_F) hker_full

      have hprod_map : ((genericBlock D i).map (algebraMap GenericField (SeedFrac GenericField))) ^ (Lpole - 2*r) =
          ∏ t_idx : Fin h, (Polynomial.X - Polynomial.C (algebraMap GenericField (SeedFrac GenericField) (α t_idx))) ^ (Lpole - 2*r) := by
        rw [hα_prod, Polynomial.map_prod, ← Finset.prod_pow]
        apply Finset.prod_congr rfl; intro t_idx _
        rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      change (MvPolynomial.C (((genericBlock D i).map (algebraMap GenericField (SeedFrac GenericField))) ^ (Lpole - 2*r))) ∣ _
      rw [hprod_map, map_prod]
      apply Finset.prod_dvd_of_coprime
      · intro t1 _ t2 _ hne
        have hne' : algebraMap GenericField (SeedFrac GenericField) (α t1) ≠
            algebraMap GenericField (SeedFrac GenericField) (α t2) :=
          fun h => hne (hα_inj ((algebraMap GenericField (SeedFrac GenericField)).injective h))
        exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne'))).pow.map MvPolynomial.C
      · intro t_idx _; exact hdvd_t t_idx

    haveI : Module.Finite GenericField (SingleSeedSlice GenericField i B Lpole Dcap w t₀ u) :=
      (singleSeedSlice_finite_and_finrank GenericField i B Lpole Dcap w t₀ u).1
    haveI : Module.Finite GenericField (Fin h → SingleSeedSlice GenericField i B Lpole Dcap w t₀ u) :=
      Module.Finite.pi
    have hK_dim : Module.finrank GenericField K_pre = Module.finrank GenericField K_prod := by
      let eAll := sliceEquiv.trans crtEquiv
      let eqvPre : K_pre ≃ₗ[GenericField] K_prod :=
        { toFun := fun x => ⟨eAll x.1, x.2⟩
          invFun := fun y => ⟨eAll.symm y.1, by
            change eAll (eAll.symm y.1) ∈ K_prod
            simpa using y.2⟩
          left_inv := fun x => Subtype.ext (eAll.symm_apply_apply x.1)
          right_inv := fun y => Subtype.ext (eAll.apply_symm_apply y.1)
          map_add' := fun x y => Subtype.ext (map_add eAll x.1 y.1)
          map_smul' := fun c x => Subtype.ext (map_smul eAll c x.1) }
      exact eqvPre.finrank_eq
    have hKprod_dim : Module.finrank GenericField K_prod =
        ∑ t_idx : Fin h, Module.finrank GenericField (K_at t_idx) := by
      let eqv : K_prod ≃ₗ[GenericField] (∀ t_idx : Fin h, K_at t_idx) :=
        { toFun := fun x t_idx => ⟨x.1 t_idx, x.2 t_idx (Set.mem_univ _)⟩
          invFun := fun f => ⟨fun t_idx => (f t_idx).1, fun t_idx _ => (f t_idx).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have : ∀ t_idx : Fin h, Module.Finite GenericField (K_at t_idx) := fun t_idx =>
        Module.Finite.of_injective (K_at t_idx).subtype Subtype.val_injective
      rw [eqv.finrank_eq, Module.finrank_pi_fintype]
    have hsum_ge : h * K_low ≤
        ∑ t_idx : Fin h, Module.finrank GenericField (K_at t_idx) := by
      calc h * K_low
          = ∑ _t_idx : Fin h, K_low := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ ∑ t_idx : Fin h, Module.finrank GenericField (K_at t_idx) :=
            Finset.sum_le_sum fun t_idx _ =>
              hK _ _ _ (constant_eval_ne_zero hlo D i (hα_root t_idx))
    have hle_ker : Module.finrank GenericField K_pre ≤
        Module.finrank GenericField (LinearMap.ker (M.map genericPoint).mulVecLin) :=
      Submodule.finrank_mono hK_le
    omega

  have hrank_le : (M.map specialPoint).rank ≤ (M.map genericPoint).rank :=
    K1_14_1_7.specialization_rank_le M
  have hspec_rn := finrank_ker_add_rank_matrix (M.map specialPoint)
  have hgen_rn := finrank_ker_add_rank_matrix (M.map genericPoint)
  have hslice_dim := (singleSeedSlice_finite_and_finrank L i B (h * Lpole) Dcap w t₀ u).2
  have hle_sub : K_low ≤ (B + 1) * Lpole * triCount Dcap w t₀ u := by
    have h1 : h * K_low ≤ h * ((B + 1) * Lpole * triCount Dcap w t₀ u) := by
      have : BasisIdx.card = h * ((B + 1) * Lpole * triCount Dcap w t₀ u) := by rw [hBasis_card]; ring
      omega
    exact Nat.le_of_mul_le_mul_left h1 hlo
  have hmul_sub : h * ((B + 1) * Lpole * triCount Dcap w t₀ u - K_low) =
      BasisIdx.card - h * K_low := by
    rw [Nat.mul_sub, hBasis_card]; congr 1; ring
  omega
set_option maxSynthPendingDepth 16 in
theorem thinSlice_pole_codim_le
    {h : ℕ} (hlo : 0 < h) (hhi : h < K1.p) (D : PoleData h) (Crt : CRTLift D)
    (i : Fin 2) (B Lpole Dcap w : ℕ) (t₀ : ℕ) (u g : ℕ) :
    Module.finrank L (SingleSeedSlice L i B (h * Lpole) Dcap w t₀ u) ≤
      h * ((B + 1) * Lpole * triCount Dcap w t₀ u -
        ((B + 1) * thinU Dcap w t₀ u Lpole g - thinG Dcap w t₀ u Lpole g)) +
      Module.finrank L
        (SingleSeedSlice L i B (h * Lpole) Dcap w t₀ u ⊓
          thinBlockPoleSpace Crt i Lpole g : Submodule L Source2) :=
  thinSlice_pole_codim_le_of_simple hlo hhi D Crt i B Lpole Dcap w t₀ u g
    ((B + 1) * thinU Dcap w t₀ u Lpole g - thinG Dcap w t₀ u Lpole g)
    (fun a b c' hb => thin_pole_kernel_finrank_ge GenericField i B Lpole Dcap w t₀ u g a b c' hb)
end
end Koala7000.Plucker
end

end

section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.


set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
namespace Koala7000.Plucker
noncomputable section
open Polynomial MvPolynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt otherBlock seedInField)
open K1_14_1_7 (Parameter GenericField Seed SeedFrac Exponent specialPoint genericPoint liftAt residue)
open K1_14_1_7_3 (BlockLift blockLift movingBlock movingBlock_spec movingBlock_degree generic_injective constGeneric genericBlock deriv_eval_ne_zero constant_eval_ne_zero generic_den generic_centre other_invol sum_other specialSeed seedEmbed seedEmbed_ne_zero)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2 physical2 evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2 seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum triIndexSum triPhysical_codim_le)
open scoped Polynomial BigOperators

set_option maxSynthPendingDepth 16 in
theorem thinBlockPole_codim_le
    {h : ℕ} (hlo : 0 < h) (hhi : h < K1.p) (D : PoleData h) (Crt : CRTLift D)
    (i : Fin 2) (Lpole Dcap w : ℕ) (t₀ : ℕ) (u g A₀ A₁ : ℕ)
    {U : Submodule L Source2} [Module.Finite L U]
    (hU : U ≤ TriRectAmbient Dcap w t₀ u A₀ A₁) :
    let A_act := if i = 0 then A₀ else A₁
    let A_oth := if i = 0 then A₁ else A₀
    Module.finrank L U ≤
      (A_oth + 1) * h * ((A_act + 1) * Lpole * triCount Dcap w t₀ u -
        ((A_act + 1) * thinU Dcap w t₀ u Lpole g - thinG Dcap w t₀ u Lpole g)) +
      Module.finrank L (U ⊓ thinBlockPoleSliceSpace Crt i Lpole g : Submodule L Source2) := by
  classical
  dsimp only
  set A_act := if i = 0 then A₀ else A₁
  set A_oth := if i = 0 then A₁ else A₀
  have hrect_bounds (s : Exponent) (hs : RectParam A₀ A₁ s) : s i ≤ A_act ∧ s (otherBlock i) ≤ A_oth := by
    fin_cases i
    · simpa [A_act, A_oth, otherBlock, RectParam] using hs
    · simp only [A_act, A_oth, otherBlock, RectParam] at hs ⊢; exact ⟨hs.2, hs.1⟩
  let H_pow : Polynomial SeedPoly := ((D.block i).map MvPolynomial.C) ^ Lpole
  have hH_pow_monic : H_pow.Monic := ((D.monic i).map MvPolynomial.C).pow Lpole
  have hH_pow_deg : H_pow.natDegree = h * Lpole := by
    rw [Polynomial.natDegree_pow, ((D.monic i).natDegree_map MvPolynomial.C).trans (D.degree i), mul_comm]
  let Slice := SingleSeedSlice L i A_act (h * Lpole) Dcap w t₀ u
  let KerSlice : Submodule L Slice :=
    (Slice ⊓ thinBlockPoleSpace Crt i Lpole g : Submodule L Source2).comap Slice.subtype

  let sliceMap (m : Fin (A_oth + 1)) : U →ₗ[L] Slice :=
    { toFun := fun P => ⟨modPolySource H_pow (otherSlice i m.1 P.1), fun e a s hnz => by
        rw [sourceCoeff2, coeff_modPolySource H_pow hH_pow_monic] at hnz
        have ha : a < h * Lpole := by
          by_contra hge; push Not at hge
          apply hnz
          have hlt := Polynomial.degree_modByMonic_lt ((otherSlice i m.1 P.1).coeff e) hH_pow_monic
          have h0 : ((otherSlice i m.1 P.1).coeff e %ₘ H_pow).coeff a = 0 := by
            by_cases hm0 : (otherSlice i m.1 P.1).coeff e %ₘ H_pow = 0
            · simp [hm0]
            · apply Polynomial.coeff_eq_zero_of_natDegree_lt
              rw [Polynomial.degree_eq_natDegree hm0, Polynomial.degree_eq_natDegree hH_pow_monic.ne_zero,
                hH_pow_deg] at hlt
              have hlt' : ((otherSlice i m.1 P.1).coeff e %ₘ H_pow).natDegree < h * Lpole := by
                exact_mod_cast hlt
              omega
          rw [h0, MvPolynomial.coeff_zero]; rfl

        have hP_e : TriSupport Dcap w t₀ u e := by
          by_contra hnot
          apply hnz
          have he0 : (otherSlice i m.1 P.1).coeff e = 0 := by
            apply Polynomial.ext; intro b; apply MvPolynomial.ext; intro u0
            change coeffAt2 (otherSlice i m.1 P.1) e b u0 = 0
            rw [coeffAt2_otherSlice]
            split_ifs
            · exact hU P.2 e b _ (fun hc => hnot hc.1)
            · rfl
          rw [he0, Polynomial.zero_modByMonic, Polynomial.coeff_zero, MvPolynomial.coeff_zero]; rfl
        have hs_ok : s i ≤ A_act ∧ s (otherBlock i) = 0 := by

          by_contra hnot
          apply hnz
          have hzero_coeff (q : Polynomial SeedPoly) (hq : ∀ b, (q.coeff b).coeff s = 0) :
              ((q %ₘ H_pow).coeff a).coeff s = 0 := by

            let evS : Polynomial SeedPoly →ₗ[L] Polynomial L :=
              { toFun := fun r => ∑ b ∈ r.support, Polynomial.monomial b ((r.coeff b).coeff s)
                map_add' := fun r1 r2 => by
                  apply Polynomial.ext; intro b
                  have hterm (r : Polynomial SeedPoly) :
                      (∑ x ∈ r.support, Polynomial.monomial x ((r.coeff x).coeff s)).coeff b = (r.coeff b).coeff s := by
                    rw [Polynomial.finsetSum_coeff]
                    simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
                    rw [Finset.sum_ite_eq']
                    split_ifs with hb
                    · rfl
                    · rw [Polynomial.notMem_support_iff.mp hb, show (0 : SeedPoly).coeff s = 0 from by simp]
                  rw [Polynomial.coeff_add, hterm (r1 + r2), hterm r1, hterm r2,
                    Polynomial.coeff_add, MvPolynomial.coeff_add]
                map_smul' := fun c r => by
                  apply Polynomial.ext; intro b
                  have hterm (q0 : Polynomial SeedPoly) :
                      (∑ x ∈ q0.support, Polynomial.monomial x ((q0.coeff x).coeff s)).coeff b = (q0.coeff b).coeff s := by
                    rw [Polynomial.finsetSum_coeff]
                    simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
                    rw [Finset.sum_ite_eq']
                    split_ifs with hb
                    · rfl
                    · rw [Polynomial.notMem_support_iff.mp hb, show (0 : SeedPoly).coeff s = 0 from by simp]
                  rw [RingHom.id_apply, Polynomial.coeff_smul, hterm (c • r), hterm r,
                    Polynomial.coeff_smul, MvPolynomial.coeff_smul] }
            have hevS_coeff (r : Polynomial SeedPoly) (b : ℕ) : (evS r).coeff b = (r.coeff b).coeff s := by
              simp only [evS, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.finsetSum_coeff,
                Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq']
              split_ifs with hb
              · rfl
              · rw [Polynomial.notMem_support_iff.mp hb, MvPolynomial.coeff_zero]; rfl
            have hevS_mul (pL : Polynomial L) (r : Polynomial SeedPoly) :
                evS (pL.map MvPolynomial.C * r) = pL * evS r := by
              apply Polynomial.ext; intro b
              rw [hevS_coeff, Polynomial.coeff_mul, Polynomial.coeff_mul, MvPolynomial.coeff_sum]
              apply Finset.sum_congr rfl; rintro ⟨b1, b2⟩ _
              rw [Polynomial.coeff_map, MvPolynomial.coeff_C_mul, hevS_coeff]
            have hdiv := Polynomial.modByMonic_add_div q H_pow
            have hev_div := congrArg evS hdiv
            have hH_eq : H_pow = (D.block i ^ Lpole).map MvPolynomial.C := by
              simp [H_pow, Polynomial.map_pow]
            have hmul_div : evS (H_pow * (q /ₘ H_pow)) = D.block i ^ Lpole * evS (q /ₘ H_pow) := by
              rw [hH_eq, hevS_mul]
            rw [map_add, hmul_div] at hev_div
            have hq0 : evS q = 0 := by apply Polynomial.ext; intro b; rw [hevS_coeff, hq b, Polynomial.coeff_zero]
            rw [hq0] at hev_div
            have hdvd : D.block i ^ Lpole ∣ evS (q %ₘ H_pow) :=
              ⟨-(evS (q /ₘ H_pow)), by linear_combination hev_div⟩
            have hdeg_lt : (evS (q %ₘ H_pow)).degree < (D.block i ^ Lpole).degree := by
              by_cases hz : evS (q %ₘ H_pow) = 0
              · rw [hz, Polynomial.degree_zero,
                  Polynomial.degree_eq_natDegree (pow_ne_zero _ (D.monic i).ne_zero)]
                exact WithBot.bot_lt_coe _
              · rw [Polynomial.degree_eq_natDegree hz,
                  Polynomial.degree_eq_natDegree (pow_ne_zero _ (D.monic i).ne_zero),
                  Polynomial.natDegree_pow, D.degree i]
                have hlt' : (evS (q %ₘ H_pow)).natDegree < h * Lpole := by
                  by_contra hge; push Not at hge
                  have hlc := Polynomial.leadingCoeff_ne_zero.mpr hz
                  rw [Polynomial.leadingCoeff, hevS_coeff] at hlc
                  have hltm := Polynomial.degree_modByMonic_lt q hH_pow_monic
                  by_cases hm0 : q %ₘ H_pow = 0
                  · simp [hm0] at hlc
                  · rw [Polynomial.degree_eq_natDegree hm0,
                      Polynomial.degree_eq_natDegree hH_pow_monic.ne_zero, hH_pow_deg] at hltm
                    have hlt_nat : (q %ₘ H_pow).natDegree < h * Lpole := by exact_mod_cast hltm
                    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), MvPolynomial.coeff_zero] at hlc
                    exact hlc rfl
                have hcomm : h * Lpole = Lpole * h := mul_comm _ _
                exact_mod_cast (by omega : (evS (q %ₘ H_pow)).natDegree < Lpole * h)
            have hrem0 : evS (q %ₘ H_pow) = 0 := Polynomial.eq_zero_of_dvd_of_degree_lt hdvd hdeg_lt
            simpa [hevS_coeff] using congrArg (fun r : Polynomial L => r.coeff a) hrem0
          apply hzero_coeff
          intro b
          change coeffAt2 (otherSlice i m.1 P.1) e b s = 0
          rw [coeffAt2_otherSlice]
          split_ifs with hs0
          · apply hU P.2 e b (s + Finsupp.single (otherBlock i) m.1)
            intro hc
            have hbd := hrect_bounds _ hc.2
            have hsi : (s + Finsupp.single (otherBlock i) m.1) i = s i := by
              have hne : i ≠ otherBlock i := by fin_cases i <;> decide
              simp [Finsupp.single_eq_of_ne hne]
            rw [hsi] at hbd
            exact hnot ⟨hbd.1, hs0⟩
          · rfl
        exact ⟨hP_e, ha, hs_ok.1, hs_ok.2⟩⟩
      map_add' := fun P Q => by
        apply Subtype.ext
        change modPolySource H_pow (otherSlice i m.1 (P.1 + Q.1)) =
          modPolySource H_pow (otherSlice i m.1 P.1) + modPolySource H_pow (otherSlice i m.1 Q.1)
        rw [map_add, modPolySource_add _ hH_pow_monic]
      map_smul' := fun c P => by
        apply Subtype.ext
        change modPolySource H_pow (otherSlice i m.1 (c • P.1)) =
          c • modPolySource H_pow (otherSlice i m.1 P.1)
        rw [map_smul, modPolySource_smul _ hH_pow_monic] }
  let Φ : U →ₗ[L] (Fin (A_oth + 1) → Slice ⧸ KerSlice) :=
    LinearMap.pi fun m => KerSlice.mkQ.comp (sliceMap m)

  have hker_le : Module.finrank L (LinearMap.ker Φ) ≤
      Module.finrank L (U ⊓ thinBlockPoleSliceSpace Crt i Lpole g : Submodule L Source2) := by
    haveI : Module.Finite L (U ⊓ thinBlockPoleSliceSpace Crt i Lpole g : Submodule L Source2) :=
      Module.Finite.of_injective (Submodule.inclusion inf_le_left)
        (Submodule.inclusion_injective inf_le_left)
    let incl : LinearMap.ker Φ →ₗ[L]
        (U ⊓ thinBlockPoleSliceSpace Crt i Lpole g : Submodule L Source2) :=
      { toFun := fun x => ⟨x.1.1, x.1.2, fun m => by
          by_cases hm : m ≤ A_oth
          · have hq0 := congrFun (LinearMap.mem_ker.mp x.2) ⟨m, by omega⟩
            have hmem : sliceMap ⟨m, by omega⟩ x.1 ∈ KerSlice := (Submodule.Quotient.mk_eq_zero _).mp hq0
            have hmod_pole : modPolySource H_pow (otherSlice i m x.1.1) ∈ thinBlockPoleSpace Crt i Lpole g :=
              hmem.2

            intro r hr
            have hdiff_dvd : (MvPolynomial.C H_pow : Source2) ∣
                (otherSlice i m x.1.1 - modPolySource H_pow (otherSlice i m x.1.1)) := by
              refine ⟨∑ e ∈ (otherSlice i m x.1.1).support,
                MvPolynomial.monomial e (((otherSlice i m x.1.1).coeff e) /ₘ H_pow), ?_⟩
              apply MvPolynomial.ext; intro e
              rw [MvPolynomial.coeff_sub, coeff_modPolySource H_pow hH_pow_monic,
                MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
              simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
              split_ifs with he
              · have hdiv := Polynomial.modByMonic_add_div ((otherSlice i m x.1.1).coeff e) H_pow
                linear_combination -hdiv
              · have hz : (otherSlice i m x.1.1).coeff e = 0 := by simpa using he
                rw [hz, Polynomial.zero_modByMonic, sub_zero, mul_zero]
            have hdiff_hasse : (MvPolynomial.C H_pow : Source2) ∣
                (sourceHasse2 i r (otherSlice i m x.1.1) -
                  sourceHasse2 i r (modPolySource H_pow (otherSlice i m x.1.1))) := by
              rw [← map_sub]
              obtain ⟨Q0, hQ0⟩ := hdiff_dvd
              refine ⟨sourceHasse2 i r Q0, ?_⟩
              apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a
              rw [sourceHasse2_eq_gen, sourceHasse2_eq_gen, coeff_sourceHasse2Gen, hQ0,
                MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
                show H_pow = (D.block i ^ Lpole).map MvPolynomial.C from by simp [H_pow, Polynomial.map_pow],
                Polynomial.coeff_mul, Polynomial.coeff_mul, map_sum]
              apply Finset.sum_congr rfl; rintro ⟨a1, a2⟩ _
              rw [Polynomial.coeff_map, ← MvPolynomial.smul_eq_C_mul, ← MvPolynomial.smul_eq_C_mul,
                map_smul, coeff_sourceHasse2Gen]
            have hdiff_fwd := map_dvd (forward2Gen (D.block i) (singleLift i Crt)).toRingHom hdiff_hasse
            have hC_H : forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.C H_pow) =
                MvPolynomial.C (((D.block i).map (algebraMap L SeedField)) ^ Lpole) := by
              change MvPolynomial.eval₂Hom _ _ (MvPolynomial.C H_pow) = _
              rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Polynomial.coe_mapRingHom]
              congr 1; simp only [H_pow, Polynomial.map_pow, Polynomial.map_map]
              congr 1
            change forward2Gen (D.block i) (singleLift i Crt) (MvPolynomial.C H_pow) ∣ _ at hdiff_fwd
            rw [hC_H, map_sub] at hdiff_fwd
            have hsmall : (MvPolynomial.C (((D.block i).map (algebraMap L SeedField)) ^ (Lpole-2*r)) : RawSource2) ∣
                MvPolynomial.C (((D.block i).map (algebraMap L SeedField)) ^ Lpole) :=
              map_dvd MvPolynomial.C (pow_dvd_pow _ (Nat.sub_le _ _))
            simpa [sub_add_cancel] using dvd_add (dvd_trans hsmall hdiff_fwd) (hmod_pole r hr)
          ·
            have hzero : otherSlice i m x.1.1 = 0 := by
              apply MvPolynomial.ext; intro e; apply Polynomial.ext; intro a; apply MvPolynomial.ext; intro s
              change coeffAt2 (otherSlice i m x.1.1) e a s = 0
              rw [coeffAt2_otherSlice]
              split_ifs with hs0
              · apply hU x.1.2 e a (s + Finsupp.single (otherBlock i) m)
                intro hc
                have hbd := (hrect_bounds _ hc.2).2
                simp [hs0] at hbd; omega
              · rfl
            rw [hzero]; exact Submodule.zero_mem _⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective incl := fun x y hxy =>
      Subtype.ext (Subtype.ext (congrArg (fun z : (U ⊓ thinBlockPoleSliceSpace Crt i Lpole g : Submodule L Source2) => (z : Source2)) hxy))
    exact LinearMap.finrank_le_finrank_of_injective hinj

  haveI : Module.Finite L Slice := (singleSeedSlice_finite_and_finrank L i A_act (h * Lpole) Dcap w t₀ u).1
  have hquot_le : Module.finrank L (Slice ⧸ KerSlice) ≤
      h * ((A_act + 1) * Lpole * triCount Dcap w t₀ u -
        ((A_act + 1) * thinU Dcap w t₀ u Lpole g - thinG Dcap w t₀ u Lpole g)) := by
    have hadd := Submodule.finrank_quotient_add_finrank KerSlice
    have hker_eq : Module.finrank L KerSlice =
        Module.finrank L (Slice ⊓ thinBlockPoleSpace Crt i Lpole g : Submodule L Source2) := by
      let eqv : KerSlice ≃ₗ[L] (Slice ⊓ thinBlockPoleSpace Crt i Lpole g : Submodule L Source2) :=
        { toFun := fun x => ⟨x.1.1, x.1.2, x.2.2⟩
          invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact eqv.finrank_eq
    have hcodim : Module.finrank L Slice ≤
        h * ((A_act + 1) * Lpole * triCount Dcap w t₀ u -
          ((A_act + 1) * thinU Dcap w t₀ u Lpole g - thinG Dcap w t₀ u Lpole g)) +
        Module.finrank L (Slice ⊓ thinBlockPoleSpace Crt i Lpole g : Submodule L Source2) :=
      thinSlice_pole_codim_le hlo hhi D Crt i A_act Lpole Dcap w t₀ u g
    rw [hker_eq] at hadd
    omega
  haveI : Module.Finite L (Slice ⧸ KerSlice) := Module.Finite.of_surjective KerSlice.mkQ (Submodule.mkQ_surjective _)
  have htarget : Module.finrank L (Fin (A_oth + 1) → Slice ⧸ KerSlice) ≤
      (A_oth + 1) * h * ((A_act + 1) * Lpole * triCount Dcap w t₀ u -
        ((A_act + 1) * thinU Dcap w t₀ u Lpole g - thinG Dcap w t₀ u Lpole g)) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_assoc]
    exact Nat.mul_le_mul_left (A_oth + 1) hquot_le
  have hnull := Φ.finrank_range_add_finrank_ker
  have hrange := (LinearMap.range Φ).finrank_le.trans htarget
  omega
end
end Koala7000.Plucker
end

end

section


set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Koala7000.Plucker
open Finset Koala7054.Columns Koala7000.TriNodeRank
variable {D w q k : ℕ}

/-- Columns not paid by the original zero-order rank bound. -/
def fringe (D w q k : ℕ) := (layer q w).filter fun i =>
  q+k+i.1 < w+(D+w) ∧ w+(D+w) ≤ q+k+i.1+i.2

lemma thinRows_bound (t u : ℕ) (hq : q ≤ D) :
    thinRows w t u (D+w) q k ≤ rCount w (D+w) 0 q k + (fringe D w q k).card := by
  unfold thinRows
  generalize hs : Finset.filter (discard w (D+w) q k) _ = s
  have hm (i : ℕ × ℕ) (hi : i ∈ s) :
      i.2 ≤ i.1 ∧ i.1 ≤ q ∧ i.1+i.2 ≤ w ∧ (k < w ∨ q+k+i.1 < w+(D+w)) := by
    rw [←hs] at hi
    simp only [mem_filter, mem_product, mem_range, discard] at hi
    omega
  let P := fun i : ℕ × ℕ => q+k+i.1+i.2 < w+(D+w)
  rw [←card_filter_add_card_filter_not (s:=s) P]
  apply Nat.add_le_add
  · unfold rCount
    refine Finset.card_le_card_of_injOn (fun i => (i.1-i.2,i.2)) ?_ ?_
    · intro i hi
      simp only [SetLike.mem_coe,mem_filter,P] at hi
      have := hm i hi.1
      simp only [SetLike.mem_coe,mem_filter,mem_product,mem_range]
      omega
    · intro i hi j hj h
      simp only [SetLike.mem_coe,mem_filter] at hi hj
      have := hm i hi.1
      have := hm j hj.1
      simp only [Prod.mk.injEq] at h
      ext <;> omega
  · apply card_le_card
    intro i hi
    simp only [mem_filter,P] at hi
    have := hm i hi.1
    simp only [fringe,mem_filter,layer_mem]
    omega

def thinLoss (D w : ℕ) : ℕ := ∑ q ∈ range (D+1), ∑ i ∈ layer q w, i.2

lemma fringe_sum (D w q : ℕ) :
    ∑ k ∈ range (w+(D+w)), (fringe D w q k).card ≤ ∑ i ∈ layer q w, i.2 := by
  simp only [fringe,card_eq_sum_ones,sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  rw [←sum_filter,←card_eq_sum_ones,←card_range i.2]
  refine card_le_card_of_injOn (fun k => w+(D+w)-1-(q+k+i.1)) ?_ ?_
  · intro k hk
    simp only [SetLike.mem_coe,mem_filter,mem_range,card_range] at hk ⊢
    omega
  · intro k hk j hj e
    simp only [SetLike.mem_coe,mem_filter,mem_range,card_range] at hk hj e
    omega

lemma thinLoss_eq (hw : w ≤ D) :
    (thinLoss D w : ℤ) = (triIndexSum D w w (w/2) : ℤ) -
      2 * (triDegreeSum D w w (w/2) : ℤ) + D * (triCount D w w (w/2) : ℤ) := by
  have he : (triIndexSum D w w (w/2) : ℤ) =
      (∑ a ∈ range (w+1), (atoms D w a : ℤ) * a) + (thinLoss D w : ℤ) := by
    unfold thinLoss triIndexSum
    simp only [←layer_depth, Nat.cast_sum,depth,Nat.cast_add, sum_add_distrib]
    rw [strip_sum (f:=fun _ i => (i.1:ℤ))]
    simp [atoms, sum_const, Nat.card_Ico,mul_assoc]
  rw [he, support_degree hw,support_count,Nat.cast_sum,Finset.mul_sum]
  simp only [mul_add, sum_add_distrib, mul_comm (D:ℤ)]
  ring

lemma thinLoss_value : thinLoss 88021 28892 = 73943983647320536 := by
  have h := thinLoss_eq (w:=28892) (D:=88021) (by decide)
  rw [Atlas71.Physical.count,Atlas71.Physical.degree,Atlas71.Physical.income] at h
  exact_mod_cast (show (thinLoss 88021 28892 : ℤ) = 73943983647320536 by rw [h]; norm_num)

lemma thinGreedy_lipschitz (c : ℕ → ℕ) (m q z y : ℕ) (h : q+m ≤ D+1) (hzy : z ≤ y) :
    greedyFillGo c m q y ≤ greedyFillGo c m q z + D*(y-z) := by
  induction m generalizing q z y with
  | zero => simp [greedyFillGo]
  | succ m ih =>
    simp only [greedyFillGo]
    have ht := ih (q+1) (z-min z (c q)) (y-min y (c q)) (by omega) (by omega)
    have hh := Nat.mul_le_mul_right (min y (c q) - min z (c q)) (show q ≤ D by omega)
    have hr : y-z = min y (c q) - min z (c q) + ((y-min y (c q))-(z-min z (c q))) := by omega
    rw [hr, Nat.mul_add]
    rw [Nat.mul_sub, Nat.mul_sub] at hh
    have hz := Nat.mul_le_mul_left q (show min z (c q) ≤ min y (c q) by omega)
    have hx := Nat.mul_le_mul_left D (show min z (c q) ≤ min y (c q) by omega)
    rw [Nat.mul_sub D (min y (c q))]
    omega

theorem thin_comparison (D w : ℕ) (t₀ : ℕ) (u g : ℕ) :
    pluckerU D w t₀ u (D+w) 0 ≤ thinU D w t₀ u (D+w) g + thinLoss D w ∧
    thinG D w t₀ u (D+w) g ≤ pluckerG D w t₀ u (D+w) 0 + D * thinLoss D w := by
  let δ := fun k => ∑ q ∈ range (D+1), (fringe D w q k).card
  have hs : ∑ k ∈ range (w+(D+w)), δ k ≤ thinLoss D w := by
    unfold δ thinLoss
    rw [sum_comm]
    exact sum_le_sum fun q _ => fringe_sum D w q
  have hu (k : ℕ) : gradeU D w t₀ u (D+w) 0 k ≤ thinGradeU D w t₀ u (D+w) g k + δ k := by
    unfold gradeU thinGradeU δ
    rw [←sum_add_distrib]
    refine sum_le_sum fun q hq => ?_
    have := thinRows_bound (w:=w) (k:=k) t₀ u (Nat.le_of_lt_succ (mem_range.mp hq))
    unfold chosenCount thinCount uCount
    omega
  constructor
  · refine le_trans ?_ (Nat.add_le_add_left hs _)
    unfold pluckerU thinU
    rw [←sum_add_distrib]
    exact sum_le_sum fun k _ => hu k
  · refine le_trans ?_ (Nat.add_le_add_left (Nat.mul_le_mul_left D hs) _)
    unfold thinG pluckerG
    rw [Finset.mul_sum,←sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    have hz : thinGradeU D w t₀ u (D+w) g k ≤ gradeU D w t₀ u (D+w) 0 k :=
      sum_le_sum fun q _ => min_le_left _ _
    have hn : thinGradeNum D w t₀ u (D+w) g k ≤ gradeNum D w t₀ u (D+w) 0 k :=
      sum_le_sum fun q _ => Nat.mul_le_mul_left q (min_le_left _ _)
    have hf := thinGreedy_lipschitz (D:=D) (fun q => cCount w t₀ u (D+w) q k)
      (D+1) 0 _ _ (by omega) hz
    have hd := Nat.mul_le_mul_left D (Nat.sub_le_iff_le_add'.mpr (hu k))
    unfold thinGradeG gradeG greedyFill
    omega

end Koala7000.Plucker

end

section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 180000
set_option maxSynthPendingDepth 16
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Atlas71.Crop.Diag
noncomputable section
open K1 (I)
open K1_14 (L)
open K1_14_1 (PoleData CRTLift)
open Koala6971.Order2 (Source2 physical2 coeffAt2)
open Koala7000.TriNodeRank Koala7000.Plucker
open Atlas71.Physical (balance impose)
open scoped Classical

def thinImpose {h : ℕ} {Dpole : PoleData h} (Crt : CRTLift Dpole)
    (word : I → L) (S D w g f : ℕ) :=
  physical2 word S ⊓ thinBlockPoleSliceSpace Crt 0 (D+w) g ⊓
    singleBlockPoleSliceSpace Crt 1 (D+w) f
def thinBalance (h S T k D w : ℕ) (t₀ : ℕ) (u g f A B : ℕ) : ℤ :=
  ((A + 1 : ℤ) * (B + 1 : ℤ) *
        (((S : ℤ) * T) * triCount D w t₀ u - (k : ℤ) * triDegreeSum D w t₀ u +
        triIndexSum D w t₀ u - (Fintype.card K1.I : ℤ) * triRank S D w t₀ u) +
      (B + 1 : ℤ) * (h : ℤ) * ((A + 1 : ℤ) * thinU D w t₀ u (D + w) g - thinG D w t₀ u (D + w) g) +
      (A + 1 : ℤ) * (h : ℤ) * ((B + 1 : ℤ) * pluckerU D w t₀ u (D + w) f - pluckerG D w t₀ u (D + w) f))

theorem thinBalance_bound (h S T k D w : ℕ) (t₀ : ℕ) (u g A B : ℕ) :
    balance h S T k D w t₀ u 0 0 A B -
      ((B:ℤ)+1)*h*((A:ℤ)+1+D)*(thinLoss D w:ℤ) ≤ thinBalance h S T k D w t₀ u g 0 A B := by
  obtain ⟨h₁,h₂⟩ := thin_comparison D w t₀ u g
  have h₃ := Int.ofNat_le.mpr h₁
  have h₄ := Int.ofNat_le.mpr h₂
  push_cast at h₃ h₄
  unfold thinBalance balance
  have hp := mul_le_mul_of_nonneg_left h₃ (show (0:ℤ) ≤ ((B:ℤ)+1)*h*((A:ℤ)+1) by positivity)
  have hq := mul_le_mul_of_nonneg_left h₄ (show (0:ℤ) ≤ ((B:ℤ)+1)*h by positivity)
  linear_combination hp+hq


theorem mixed_rank_up
    {h : ℕ} (hlo : 0 < h) (hhi : h < K1.p) (Dpole : PoleData h) (Crt : CRTLift Dpole)
    (word : I → L) (S T k D w g f A B P : ℕ)
    (hw : 2*P ≤ w) (hd : w + 2*P ≤ D) (hs : 2*S + 8*P ≤ w + 2*D)
    (hW : D*(k-2*h) ≤ S*T+w) (hk : 2*h ≤ k) :
    36 * thinBalance h S T k D w w (w/2) g f A B +
      ((A:ℤ)+1)*(B+1)*rebate S D w P (k-2*h) (S*T) 0 ≤
      36 * (Module.finrank L ↥(TriWeightedAmbient D w w (w/2) A B k (S*T+2*h*(D+w)) ⊓
          thinImpose Crt word S D w g f) : ℤ) := by
  let t := w
  let u := w/2
  let Amb := TriWeightedAmbient D w t u A B k (S * T + 2 * h * (D + w))
  have ⟨hfin_Amb, hdim_Amb⟩ := triWeightedAmbient_finite_and_finrank D w t u A B k (S * T + 2 * h * (D + w))
  have : Module.Finite L Amb := hfin_Amb
  let U1 : Submodule L Source2 := Amb
  have hU1_le : U1 ≤ TriRectAmbient D w t u A B :=
    triWeightedAmbient_le_rect D w t u A B k (S * T + 2 * h * (D + w))
  have hcodim2 := thinBlockPole_codim_le hlo hhi Dpole Crt 0 (D + w) D w t u g A B hU1_le
  simp only [↓reduceIte] at hcodim2
  let U2 : Submodule L Source2 := U1 ⊓ thinBlockPoleSliceSpace Crt 0 (D + w) g
  have : Module.Finite L U2 := Module.Finite.of_injective (Submodule.inclusion inf_le_left)
    (Submodule.inclusion_injective inf_le_left)
  have hU2_le : U2 ≤ TriRectAmbient D w t u A B := inf_le_left.trans hU1_le
  have hcodim3 := singleBlockPole_codim_le hlo hhi Dpole Crt 1 (D + w) D w t u f A B hU2_le
  simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte] at hcodim3
  let U3 : Submodule L Source2 := U2 ⊓ singleBlockPoleSliceSpace Crt 1 (D + w) f
  have hthin (A g : ℕ) : (((A + 1) * (D + w) * triCount D w t u -
      ((A + 1) * thinU D w t u (D + w) g - thinG D w t u (D + w) g) : ℕ) : ℤ) ≤
        ((A + 1 : ℤ) * (D + w) * triCount D w t u -
          ((A + 1 : ℤ) * thinU D w t u (D + w) g - thinG D w t u (D + w) g)) := by
    set P0 := (A + 1) * thinU D w t u (D + w) g
    set G0 := thinG D w t u (D + w) g
    set M0 := (A + 1) * (D + w) * triCount D w t u
    have hbd : P0 - G0 ≤ M0 := by
      have h1 := thin_pole_kernel_finrank_ge L 0 A (D + w) D w t u g 0 1 0 one_ne_zero
      have ⟨hfin_s, hdim_s⟩ := singleSeedSlice_finite_and_finrank L 0 A (D + w) D w t u
      have := hfin_s
      exact h1.trans ((Submodule.finrank_le _).trans_eq hdim_s)
    change ((M0 - (P0 - G0) : ℕ) : ℤ) ≤ _
    have hP0 : (P0 : ℤ) = (A + 1 : ℤ) * thinU D w t u (D + w) g := by simp [P0]
    have hM0 : (M0 : ℤ) = (A + 1 : ℤ) * (D + w) * triCount D w t u := by simp [M0]
    rw [← hP0, ← hM0]; omega
  have hsub (A g : ℕ) : (((A + 1) * (D + w) * triCount D w t u - ((A + 1) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g) : ℕ) : ℤ) ≤
        ((A + 1 : ℤ) * (D + w) * triCount D w t u -
          ((A + 1 : ℤ) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g)) := by
    set P0 := (A + 1) * pluckerU D w t u (D + w) g
    set G0 := pluckerG D w t u (D + w) g
    set M0 := (A + 1) * (D + w) * triCount D w t u
    have hbd : P0 - G0 ≤ M0 := by
      have h1 := simple_pole_kernel_finrank_ge L 0 A (D + w) D w t u g 0 1 0 one_ne_zero
      have ⟨hfin_s, hdim_s⟩ := singleSeedSlice_finite_and_finrank L 0 A (D + w) D w t u
      have := hfin_s
      exact h1.trans ((Submodule.finrank_le _).trans_eq hdim_s)
    change ((M0 - (P0 - G0) : ℕ) : ℤ) ≤ _
    have hP0 : (P0 : ℤ) = (A + 1 : ℤ) * pluckerU D w t u (D + w) g := by simp [P0]
    have hM0 : (M0 : ℤ) = (A + 1 : ℤ) * (D + w) * triCount D w t u := by simp [M0]
    rw [← hP0, ← hM0]; omega
  have hc2 : (Module.finrank L U1 : ℤ) ≤
      ((B + 1 : ℤ) * (h : ℤ)) * (((A + 1) * (D + w) * triCount D w t u -
        ((A + 1) * thinU D w t u (D + w) g - thinG D w t u (D + w) g) : ℕ) : ℤ) +
      (Module.finrank L U2 : ℤ) := by
    exact_mod_cast hcodim2
  have hc3 : (Module.finrank L U2 : ℤ) ≤
      ((A + 1 : ℤ) * (h : ℤ)) * (((B + 1) * (D + w) * triCount D w t u -
        ((B + 1) * pluckerU D w t u (D + w) f - pluckerG D w t u (D + w) f) : ℕ) : ℤ) +
      (Module.finrank L U3 : ℤ) := by
    exact_mod_cast hcodim3
  have h2 : ((B + 1 : ℤ) * (h : ℤ)) * (((A + 1) * (D + w) * triCount D w t u -
        ((A + 1) * thinU D w t u (D + w) g - thinG D w t u (D + w) g) : ℕ) : ℤ) ≤
      ((B + 1 : ℤ) * (h : ℤ)) * ((A + 1 : ℤ) * (D + w) * triCount D w t u -
        ((A + 1 : ℤ) * thinU D w t u (D + w) g - thinG D w t u (D + w) g)) :=
    mul_le_mul_of_nonneg_left (hthin A g) (by positivity)
  have h3 : ((A + 1 : ℤ) * (h : ℤ)) * (((B + 1) * (D + w) * triCount D w t u -
        ((B + 1) * pluckerU D w t u (D + w) f - pluckerG D w t u (D + w) f) : ℕ) : ℤ) ≤
      ((A + 1 : ℤ) * (h : ℤ)) * ((B + 1 : ℤ) * (D + w) * triCount D w t u -
        ((B + 1 : ℤ) * pluckerU D w t u (D + w) f - pluckerG D w t u (D + w) f)) :=
    mul_le_mul_of_nonneg_left (hsub B f) (by positivity)
  have hdim_Amb' : ((A + 1 : ℤ) * (B + 1 : ℤ)) *
      (((S : ℤ) * T + 2 * (h : ℤ) * (D + w)) * triCount D w t u -
        (k : ℤ) * triDegreeSum D w t u + triIndexSum D w t u) ≤ (Module.finrank L Amb : ℤ) := by
    push_cast at hdim_Amb
    exact hdim_Amb
  have hU3 : U3 ≤ Amb := inf_le_left.trans inf_le_left
  have : Module.Finite L U3 := Module.Finite.of_injective (Submodule.inclusion hU3)
    (Submodule.inclusion_injective hU3)
  have heAmb : U3 ≤ TriWeightedAmbient D w w (w/2) A B ((k-2*h)+2*h) (S*T+2*h*(D+w)) := by
    rw [Nat.sub_add_cancel hk]
    exact hU3
  have hcod := contact_bound S D w P (k-2*h) (S*T) (2*h) A B word hw hd hs hW U3 heAmb
    (by
      intro F hF
      apply both_top Crt D w 0 f A B k (S*T+2*h*(D+w)) F
      refine ⟨⟨hF.1.1,?_⟩,hF.2⟩
      intro j r hr
      have hzero : r = 0 := Nat.eq_zero_of_le_zero hr
      subst r
      exact hF.1.2 j 0 (Nat.zero_le _))
  have heq :
      (TriWeightedAmbient D w w (w/2) A B k (S*T+2*h*(D+w)) ⊓ thinImpose Crt word S D w g f) =
        U3 ⊓ physical2 word S := by
    ext F
    constructor
    · intro hp
      exact ⟨⟨⟨hp.1,hp.2.1.2⟩,hp.2.2⟩,hp.2.1.1⟩
    · intro hp
      exact ⟨hp.1.1.1,⟨⟨hp.2,hp.1.1.2⟩,hp.1.2⟩⟩
  rw [heq]
  unfold thinBalance
  dsimp only [U1, t, u] at hc2 hc3 h2 h3 hdim_Amb'
  linarith only [hcod, hc2, hc3, h2, h3, hdim_Amb']

end
end Atlas71.Crop.Diag

end

section
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed
open Koala7000.Plucker
open Koala6971.Order2 (Source2)
open Koala7000.FloorBeforeFrob (Poly5 sourceToPoly5)
open Koala7000.IsolatedJet22J (BaseField)
open K1 (I K p)
open K1_14 (L)
open K1_14_1 (PoleData CRTLift)
open Module Finset
variable {h i j : ℕ} {U : Submodule L Source2}
variable {D₀ W₀ H₀ A₀ B₀ : ℕ}
def layer (D₀ W₀ H₀ A₀ B₀ : ℕ) (U : Submodule L Source2) (h i : ℕ) : Submodule L Source2 :=
  TriWeightedAmbient D₀ W₀ W₀ (W₀/2) A₀ B₀ (131071+h) (H₀ - i) ⊓ U
instance finite_layer (D₀ W₀ H₀ A₀ B₀ : ℕ) (U : Submodule L Source2) (h i : ℕ) : Module.Finite L (layer D₀ W₀ H₀ A₀ B₀ U h i) := by
  unfold layer
  have hf : Module.Finite L (TriWeightedAmbient D₀ W₀ W₀ (W₀/2) A₀
    B₀ (131071+h) (H₀ - i)) := (triWeightedAmbient_finite_and_finrank D₀ W₀ W₀ (W₀/2) A₀
    B₀ (131071+h) (H₀ - i)).1
  exact Submodule.finiteDimensional_of_le (K:=L) (V:=Source2)
    (S₂:=TriWeightedAmbient D₀ W₀ W₀ (W₀/2) A₀ B₀ (131071+h) (H₀-i)) inf_le_left
theorem layer_le (hij : i ≤ j) : layer D₀ W₀ H₀ A₀ B₀ U h j ≤ layer D₀ W₀ H₀ A₀ B₀ U h i := by
  exact inf_le_inf_right _ (down_amb (Nat.sub_le_sub_left hij _))
theorem vanish (U : Submodule L Source2) (h : ℕ) : layer D₀ W₀ H₀ A₀ B₀ U h (H₀) = ⊥ := by
  apply le_bot_iff.mp
  intro P hp
  apply (Submodule.mem_bot _).mpr
  have ht := hp.1
  rw [Nat.sub_self] at ht
  exact empty_amb (by omega) ht
def drop (D₀ W₀ H₀ A₀ B₀ : ℕ) (U : Submodule L Source2) (h i : ℕ) :=
  finrank L (layer D₀ W₀ H₀ A₀ B₀ U h i) - finrank L (layer D₀ W₀ H₀ A₀ B₀ U h (i+1))
theorem drops (U : Submodule L Source2) (h n : ℕ) :
    (∑ i ∈ range n, drop D₀ W₀ H₀ A₀ B₀ U h i) + finrank L (layer D₀ W₀ H₀ A₀ B₀ U h n) = finrank L (layer D₀ W₀ H₀ A₀ B₀ U h 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,add_assoc,drop,Nat.sub_add_cancel,ih]
    exact Submodule.finrank_mono (layer_le (Nat.le_succ _))
theorem full_sum (U : Submodule L Source2) (h : ℕ) :
    ∑ i ∈ range (H₀), drop D₀ W₀ H₀ A₀ B₀ U h i = finrank L (layer D₀ W₀ H₀ A₀ B₀ U h 0) := by
  have hx := drops (D₀:=D₀) (W₀:=W₀) (H₀:=H₀) (A₀:=A₀) (B₀:=B₀) U h (H₀)
  rw [vanish, finrank_bot,add_zero] at hx
  exact hx
theorem choose_layer (hi : i < H₀) :
    ∃ f : Fin (drop D₀ W₀ H₀ A₀ B₀ U h i) → Source2, (∀ a, f a ∈ layer D₀ W₀ H₀ A₀ B₀ U h i) ∧
      LinearIndependent BaseField (fun a (j l : ℕ) => slice (f a) j l) := by
  let W := H₀ - (i+1)
  let T := Amb D₀ W₀ A₀ B₀ (131071+h)
  have le : layer D₀ W₀ H₀ A₀ B₀ U h i ≤ T (W+1) := by
    rw [show W+1 = H₀-i by unfold W; omega]
    exact inf_le_left
  obtain ⟨n,f,hn,hf,ht⟩ := split_basis (E:=L) (M:=Source2) (layer D₀ W₀ H₀ A₀ B₀ U h i) (T W)
  have li := free_layer (fun a => le (hf a)) ht
  have eq : layer D₀ W₀ H₀ A₀ B₀ U h i ⊓ T W = layer D₀ W₀ H₀ A₀ B₀ U h (i+1) := by
    apply le_antisymm
    · exact fun _ h => ⟨h.2,h.1.2⟩
    · exact le_inf (layer_le (Nat.le_succ _)) inf_le_left
  rw [eq] at hn
  rw [show drop D₀ W₀ H₀ A₀ B₀ U h i = n by unfold drop; omega]
  exact ⟨f,hf,li⟩
open MvPolynomial (mem_restrictSupport_iff)
open Iris71.Geo (slots)
open Koala7000.FloorBeforeFrob (sourceToPoly5_caps)
variable {P : Source2}
theorem entry_box (hp : P ∈ layer D₀ W₀ H₀ A₀ B₀ U h i) :
    entry P ∈ boxSpace slots BaseField D₀ W₀ ![A₀,B₀] := by
  have hh := sourceToPoly5_caps (triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ hp.1)
  simp only [Koala7014.Bezout4Cap.cap4OfRow,min_eq_left (show W₀ ≤ W₀ + W₀/2 by omega)] at hh
  apply (mem_restrictSupport_iff _).mpr
  intro r hr
  obtain ⟨hd,_,hw,ha,hb⟩ := box5 (d:=D₀) (w:=W₀) (t:=W₀)
    (u:=W₀/2) (a:=A₀) (b:=B₀) hh hr
  refine ⟨hd,hw,?_⟩
  intro j; fin_cases j
  · exact ha
  · exact hb
end Atlas71.Physical.Mixed
end
end


section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Atlas71.Lift
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14_1 (PoleData CRTLift nodeL MarkResidues)

def HasMixedLift (g : Decoders) (w : K) (t : Finset K) (h τ C : ℕ) : Prop :=
  6 ≤ C ∧ C ≤ τ ∧
    ∃ D : PoleData h, Nonempty (CRTLift D) ∧ (∀ j i, (D.block j).eval (nodeL i) ≠ 0) ∧
      (∀ z ∈ t, MarkResidues D (z-w) (g z)) ∧
      ∃ b, 178315+2*b+2 ≤ 131071+h+τ ∧ ∀ i, SplitAt (D.block i) C b

end Atlas71.Lift
end

end
section

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Atlas71.Physical.Mixed
open Atlas71.Physical
open Atlas71.Lift
open Koala6971.Order2 (Source2)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData CRTLift nodeL)
open K1_13 (OrderAt)
open Koala7054.Contact (specialize mixed)
open Module Finset
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K}
variable {a h τ C : ℕ} {w : K} {U : Submodule L Source2}
variable {A₀ B₀ : ℕ}
structure Donor (D₀ W₀ H₀ A₀ B₀ : ℕ) (g : Decoders) (w : K) (t : Finset K) (h τ C₀ C₁ : ℕ)
    (amount : ℤ) (U : Submodule L Source2) : Prop where
  lo : 7 ≤ C₀
  le : C₀ ≤ C₁
  cap : C₁ ≤ τ
  hi : H₀ ≤ 7*K1.p
  rank : amount ≤ 36 * (finrank L (layer D₀ W₀ H₀ A₀ B₀ U h 0) : ℤ)
  contact : ∀ i < H₀, ∀ P ∈ layer D₀ W₀ H₀ A₀ B₀ U h i, ∀ z ∈ t,
    ∀ a b m : ℕ, τ*m+C₀*a+C₁*b ≤ i →
      OrderAt (specialize (mixed a b P) (z-w)) (liftPoly (g z)) (m+1)

open Atlas71.Crop Atlas71.Crop.Diag Koala7000.Plucker
def altitude (S D w h : ℕ) := S*178315+2*h*(D+w)
/-- The bound is scaled by 36 to avoid taking a floor on the diagonal refund. -/
def income (S D w P A B h : ℕ) : ℤ :=
  36 * (balance h S 178315 (131071+h) D w w (w/2) 0 0 A B -
        ((B:ℤ)+1)*h*((A:ℤ)+1+D)*(thinLoss D w:ℤ)) +
      ((A:ℤ)+1)*(B+1)*rebate S D w P (131071+h-2*h) (S*178315) 0

structure Fits (S D w P h : ℕ) : Prop where
  low : 7 ≤ 2*h
  high : altitude S D w h ≤ 7*K1.p
  width : 2*P ≤ w
  diameter : w + 2*P ≤ D
  size : 2*S + 8*P ≤ w + 2*D
  start : D*(131071+h-2*h) ≤ S*178315+w
  stop : 2*h ≤ 131071+h

theorem obtain_mixed (A₀ B₀ : ℕ) (c : Chord r g t B V F a w)
    (agree : ∀ z ∈ t, 178315 ≤ (marks r (g z)).card)
    (he : a+h = B.natDegree) (hlift : HasMixedLift g w t h τ C)
    {S D W P : ℕ} (fit : Fits S D W P h) (hsplitC : 2*h ≤ C) :
    ∃ U, Donor D W (altitude S D W h) A₀ B₀ g w t h τ (2*h) C (income S D W P A₀ B₀ h) U := by
  obtain ⟨_,hcap,Dpole,⟨Crt⟩,hnode,hres,q,hsize,hsplit⟩ := hlift
  obtain ⟨m₀⟩ := (hsplit 0).motion
  obtain ⟨m₁⟩ := (hsplit 1).motion
  let word : I → L := fun i => algebraMap K L (r i)
  have low := fit.low
  have hi := fit.high
  refine ⟨thinImpose Crt word S D W (altitude S D W h) 0,low,hsplitC,hcap,hi,?_,?_⟩
  · have hk := fit.stop
    have hp : h < K1.p := by change h < 2130706433; omega
    have hr := mixed_rank_up (by omega : 0 < h) hp Dpole Crt word S 178315 (131071+h)
      D W (altitude S D W h) 0 A₀ B₀ P fit.width fit.diameter fit.size fit.start fit.stop
    have hearn := thinBalance_bound h S 178315 (131071+h) D W W (W/2) (altitude S D W h) A₀ B₀
    refine le_trans ?_ hr
    exact add_le_add (mul_le_mul_of_nonneg_left hearn (by decide : (0:ℤ) ≤ 36)) le_rfl
  intro i ih P hP z hz u v m hm
  have hdeg : (liftPoly (g z)).natDegree ≤ 131071+h := by
    rw [liftPoly,Polynomial.natDegree_map]
    have hh := c.degree z hz
    omega
  have hit : ∀ j ∈ marks r (g z), (liftPoly (g z)).eval (nodeL j) = word j := by
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    dsimp only [liftPoly,nodeL,word]
    rw [Polynomial.eval_map_apply,hj']
  obtain ⟨ha,⟨hp,h₀⟩,h₁⟩ := hP
  exact order_mixed_motion m₀ m₁ ha (by omega) (by omega) hp hdeg (marks r (g z)) (agree z hz)
    hit (hres z hz) hnode h₀ h₁ hsize ih.le low hsplitC hcap (ih.trans_le hi)
    (Nat.sub_add_cancel ih.le).le hm

/-- Uniform principal gain (without thinLoss) for Peak/Sextic Uniform Book estimates. -/
def principalBook (S D w P A B h : ℕ) : ℤ :=
  36 * balance h S 178315 (131071+h) D w w (w/2) 0 0 A B +
    ((A:ℤ)+1)*(B+1)*rebate S D w P (131071+h-2*h) (S*178315) 0

theorem obtain_uniform_book (A₀ B₀ : ℕ) (c : Chord r g t B V F a w)
    (agree : ∀ z ∈ t, 178315 ≤ (marks r (g z)).card)
    (he : a+h = B.natDegree) (hlift : HasMixedLift g w t h τ C)
    {S D W P : ℕ} (fit : Fits S D W P h) (hhi6 : altitude S D W h ≤ 6*K1.p) (hsplitC : 2*h ≤ C) :
    ∃ U, Donor D W (altitude S D W h) A₀ B₀ g w t h τ C C (principalBook S D W P A₀ B₀ h) U := by
  obtain ⟨_,hcap,Dpole,⟨Crt⟩,hnode,hres,q,hsize,hsplit⟩ := hlift
  obtain ⟨m₀⟩ := (hsplit 0).motion
  obtain ⟨m₁⟩ := (hsplit 1).motion
  let word : I → L := fun i => algebraMap K L (r i)
  have low := fit.low
  have hi := fit.high
  refine ⟨impose Crt word S D W 0 0,low.trans hsplitC,le_rfl,hcap,hi,?_,?_⟩
  · have hk := fit.stop
    have hp : h < K1.p := by change h < 2130706433; omega
    exact Diag.physical_rank_up (by omega : 0 < h) hp Dpole Crt word S 178315 (131071+h)
      D W 0 0 A₀ B₀ P fit.width fit.diameter fit.size fit.start fit.stop
  intro i ih P hP z hz u v m hm
  have hdeg : (liftPoly (g z)).natDegree ≤ 131071+h := by
    rw [liftPoly,Polynomial.natDegree_map]
    have hh := c.degree z hz
    omega
  have hit : ∀ j ∈ marks r (g z), (liftPoly (g z)).eval (nodeL j) = word j := by
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    dsimp only [liftPoly,nodeL,word]
    rw [Polynomial.eval_map_apply,hj']
  obtain ⟨ha,⟨hp,h₀⟩,h₁⟩ := hP
  exact order_motion m₀ m₁ ha (by omega) (by omega) hp hdeg (marks r (g z)) (agree z hz)
    hit (hres z hz) hnode h₀ h₁ hsize (by omega) hcap (ih.trans_le hhi6)
    (Nat.sub_add_cancel ih.le).le (by rw [mul_add,←add_assoc]; exact hm)

end Atlas71.Physical.Mixed
end
end

section

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed
open Atlas71.Physical Koala7000.Plucker
open Koala6971.Order2 (Source2)
open Koala7000.IsolatedJet22J (BaseField p7000)
open K1 (I K p)
open K1_14 (L liftPoly)
open Koala73.Slices Koala73.Slices.Orbit
open Module Finset
open Koala7000.TriNodeRank (triCount)
open scoped Classical
variable {D₀ W₀ H₀ h i j A B C C₀ C₁ τ : ℕ} {U : Submodule L Source2} {R : ℤ}
variable {g : Decoders} {t : Finset K} {w z : K}
open Atlas71.Multi
open Atlas71.Multi Koala73.Geometry MvPolynomial
open Koala7054.Contact (specialize mixed seed_comm src)
open Koala7000.IsolatedJet22J (BaseField p7000)
open Koala6971.Order2 (Source2)
open K1_13 (OrderAt)
open K1_14 (L liftPoly)
open K1 (K)
open Iris71.Geo (physicalPoint slots point Ω)
open Koala73.Slices Koala73.Slices.Orbit
open scoped Classical

variable {P : Source2} {a b m : ℕ} {d : Fin 5 →₀ ℕ}
def windowWeights (τ C₀ C₁ : ℕ) : Fin 5 → ℕ := ![τ,τ,τ,C₀,C₁]
theorem window_formula (τ C₀ C₁ : ℕ) (d : Fin 5 →₀ ℕ) :
    Finsupp.weight (windowWeights τ C₀ C₁) d = τ*headSize d + C₀*d 3 + C₁*d 4 := by
  simp [Finsupp.weight_eq_sum,Fin.sum_univ_five,windowWeights,headSize]
  ring

theorem Donor.tag_support (s : Donor D₀ W₀ H₀ A B g w t h τ C₀ C₁ R U) (hi : i < H₀)
    (hp : P ∈ layer D₀ W₀ H₀ A B U h i) (hz : z ∈ t) (ht : tailSize d = m)
    (hm : τ*headSize d + C₀*(d 3+a) + C₁*(d 4+b) ≤ i)
    (hd : d ∈ (around (physicalPoint g w z) (entry (mixed a b P))).support) : False := by
  have hx : i < 7*p7000 := hi.trans_le s.hi
  have hh : 7 ≤ C₀ := s.lo
  have hh' : 7 ≤ C₁ := hh.trans s.le
  induction m generalizing a b d with
  | zero =>
    have hm' : headSize d < p7000 := by
      have h₀ := Nat.mul_le_mul_right (headSize d) (hh'.trans s.cap)
      omega
    have ht' := ht
    unfold tailSize at ht'
    exact jet_support ht rfl hm' (s.contact i hi P hp z hz a b _
      (by simpa only [show d 3 = 0 by omega,show d 4 = 0 by omega,zero_add] using hm)) hd
  | succ m ih =>
    have hc : m+1 < p7000 := by
      have h₀ := Nat.mul_le_mul_right (d 3+a) hh
      have h₁ := Nat.mul_le_mul_right (d 4+b) hh'
      unfold tailSize at ht
      omega
    unfold tailSize at ht
    by_cases hz₃ : 0 < d 3
    · have hd' := remove_support hd hz₃ (by omega)
      rw [z_mixed] at hd'
      refine ih ?_ ?_ hd'
      · simp [tailSize]; omega
      · simp [headSize] at hm ⊢
        rw [show d 3-1+(a+1)=d 3+a by omega]
        exact hm
    · have hd' := remove_support hd (by omega : 0 < d 4) (by omega)
      rw [v_mixed] at hd'
      refine ih ?_ ?_ hd'
      · simp [tailSize]; omega
      · simp [headSize] at hm ⊢
        rw [show d 4-1+(b+1)=d 4+b by omega]
        exact hm

theorem Donor.level_order (s : Donor D₀ W₀ H₀ A B g w t h τ C₀ C₁ R U) (hi : i < H₀)
    (hp : P ∈ layer D₀ W₀ H₀ A B U h i) (hz : z ∈ t) :
    WOrd (windowWeights τ C₀ C₁) (physicalPoint g w z) (entry P) (i+1) := by
  intro d hd
  rw [window_formula]
  by_contra! hc
  exact s.tag_support (a:=0) (b:=0) hi hp hz rfl (by simpa using Nat.le_of_lt_succ hc) hd
end Atlas71.Physical.Mixed
end
end

section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ ι K L : Type} [Field K] [Field L]
local notation "R" => MvPolynomial σ K
variable {w : σ → ℕ} {d : σ →₀ ℕ} {f g : MvPolynomial σ K} {s t : ℕ}
variable {I J : Ideal (MvPolynomial σ K)}
variable (D₀ W₀ : ℕ) (e : (Fin 3 ⊕ ι) ≃ σ) (A : ι → ℕ) (Γ : Set (σ → K))
def mixedSections (w : σ → ℕ) (t : ℕ) : Submodule K R where
  carrier := {f | f ∈ boxSpace e K D₀ W₀ A ∧ ∀ x ∈ Γ, WOrd w x f t}
  zero_mem' := ⟨Submodule.zero_mem _,fun _ _ => WOrd.zero _ _ _⟩
  add_mem' hf hg := ⟨Submodule.add_mem _ hf.1 hg.1,fun x hx => (hf.2 x hx).add (hg.2 x hx)⟩
  smul_mem' c _ hf := ⟨Submodule.smul_mem _ c hf.1,fun x hx => (hf.2 x hx).smul c⟩
theorem mixedSections_le (w : σ → ℕ) (t : ℕ) :
    mixedSections D₀ W₀ e A Γ w t ≤ boxSpace e K D₀ W₀ A := fun _ hf => hf.1
instance finite_mixedSections [Fintype σ] [Fintype ι] (w : σ → ℕ) (t : ℕ) :
    Module.Finite K (mixedSections D₀ W₀ e A Γ w t) := by
  have := (box_good e K D₀ W₀ A).2
  exact Submodule.finiteDimensional_of_le (mixedSections_le D₀ W₀ e A Γ w t)
theorem mixedSections_rank [Fintype σ] [Fintype ι] [Algebra L K] (ord : MonomialOrder σ)
    (n : ℕ) (p : Fin n → MvPolynomial σ L)
    (li : LinearIndependent L p) (hb : ∀ j, p j ∈ boxSpace e L D₀ W₀ A)
    (ho : ∀ j x, x ∈ Γ → ∃ y : σ → L, algebraMap L K ∘ y = x ∧ WOrd w y (p j) t) :
    n ≤ Module.finrank K (mixedSections D₀ W₀ e A Γ w t) := by
  let V := Submodule.span L (Set.range p)
  have hn : n = Module.finrank L V := by
    simpa [V] using (finrank_span_eq_card li).symm
  rw [hn]
  have : Module.Finite L V := Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))
  apply larger_rank K ord
  have h : V ≤ ((mixedSections D₀ W₀ e A Γ w t).restrictScalars L).comap
      (MvPolynomial.mapAlgHom (Algebra.ofId L K)).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change MvPolynomial.map (algebraMap L K) (p j) ∈ mixedSections D₀ W₀ e A Γ w t
    refine ⟨(mem_restrictSupport_iff _).mpr
      (Set.Subset.trans (support_map_subset _ _) ((mem_restrictSupport_iff _).mp (hb j))),?_⟩
    intro x hx
    obtain ⟨y,rfl,hy⟩ := ho j x hx
    exact hy.map _
  exact fun f hf => h hf
end Atlas71.Multi
end
end

section
set_option maxHeartbeats 2300000
set_option maxRecDepth 19000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed
open Atlas71.Multi Iris71.Geo Iris71.Geo.Radial Iris71.Geo.Radial.Quintic
open Koala7054.Columns Koala7000.Plucker
open Koala6971.Order2 (Source2)
open K1 (I K p)
open K1_14 (L)
open Koala73.Slices Koala73.Slices.Orbit
open Koala73.Geometry MvPolynomial Module Finset
open scoped Classical
variable {A B h i D₀ W₀ H₀ τ C₀ C₁ : ℕ} {U : Submodule L Source2} {R₀ : ℤ}
variable {g : Decoders} {w : K} {t : Finset K}

def bundle (g : Decoders) (w : K) (t : Finset K) (A B D₀ W₀ τ C₀ C₁ i : ℕ) : System :=
  mixedSections D₀ W₀ slots ![A-1,B-1] (marks5 g w t) (jetWeights τ C₀ C₁) (i+1)

theorem Donor.grade (s : Donor D₀ W₀ H₀ (A-1) (B-1) g w t h τ C₀ C₁ R₀ U) (hi : i < H₀) :
    drop D₀ W₀ H₀ (A-1) (B-1) U h i ≤ finrank Ω (bundle g w t A B D₀ W₀ τ C₀ C₁ i) := by
  obtain ⟨p,hp,li⟩ := choose_layer (D₀:=D₀) (W₀:=W₀) (A₀:=A-1) (B₀:=B-1) (U:=U) (h:=h) hi
  refine mixedSections_rank D₀ W₀ slots ![A-1,B-1] (marks5 g w t) MonomialOrder.lex _ (entry ∘ p)
    (entry_independent li) (fun j => entry_box (hp j)) ?_
  rintro j _ ⟨z,hz,rfl⟩
  exact ⟨physicalPoint g w z,rfl,s.level_order hi (hp j) hz⟩

theorem Donor.sum_rank (s : Donor D₀ W₀ H₀ (A-1) (B-1) g w t h τ C₀ C₁ R₀ U) :
    (R₀:ℚ) ≤ 36 * ∑ n ∈ range H₀, (finrank Ω (bundle g w t A B D₀ W₀ τ C₀ C₁ n):ℚ) := by
  have hx := s.rank
  rw [← full_sum] at hx
  have hy : ∑ i ∈ range H₀, drop D₀ W₀ H₀ (A-1) (B-1) U h i ≤
      ∑ i ∈ range H₀, finrank Ω (bundle g w t A B D₀ W₀ τ C₀ C₁ i) :=
    sum_le_sum fun _ hi => s.grade (mem_range.mp hi)
  have hz := hx.trans (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hy) (by decide))
  exact_mod_cast hz

set_option maxHeartbeats 250000 in
private lemma coordinate_bound {F : R} {e : Vector5} (ha : 0 < A) (hb : 0 < B)
    (hc : e ∈ box slots D₀ W₀ ![A-1,B-1]) :
    Quintic.allowed (Quintic.tray F A B D₀ W₀) 0 0 e := by
  have ha' : e 3 ≤ A-1 := hc.2.2 0
  have hb' : e 4 ≤ B-1 := hc.2.2 1
  exact ⟨hc.1,hc.2.1,lt_of_le_of_lt ha' (Nat.sub_lt ha Nat.one_pos),
    lt_of_le_of_lt hb' (Nat.sub_lt hb Nat.one_pos)⟩

set_option maxHeartbeats 250000 in
theorem bundle_box (F : R) (ha : 0 < A) (hb : 0 < B) :
    bundle g w t A B D₀ W₀ τ C₀ C₁ i ≤ Quintic.bin (Quintic.tray F A B D₀ W₀) 0 0 := by
  apply le_trans (mixedSections_le D₀ W₀ slots ![A-1,B-1] (marks5 g w t) (jetWeights τ C₀ C₁) (i+1))
  apply restrictSupport_mono
  intro e he
  exact coordinate_bound (F:=F) ha hb he

theorem bundle_contact (v : R) (hv : v ∈ bundle g w t A B D₀ W₀ τ C₀ C₁ i) (z : K) (hz : z ∈ t) :
    WOrd (jetWeights τ C₀ C₁) (point g w z) v (i+1) := hv.2 _ ⟨z,hz,rfl⟩

end Atlas71.Physical.Mixed
end
end

section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ : Finset K}
variable {d A B τ h c d₀ w₀ cut R₀ I₀ M S J : ℕ} {μ : ℚ}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}

/-- A single mixed lift and the diagonal rank inequality supply all weighted
sections needed by the two-variable estimate. -/
theorem count (l : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hx : planeX F = 5) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 11000) (hb : 0 < planeB F) (on₀ : On g s P Γ)
    (hprice : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*35 ≤ 1/100)
    (ch : Chord r g Γ B₀ V f a s) (agree : ∀ z ∈ Γ, 178315 ≤ (marks r (g z)).card)
    (he : a+h = B₀.natDegree) (hlift : HasMixedLift g s Γ h τ c)
    (fit : Mixed.Fits S d₀ w₀ J h) (ht : 2*h ≤ c) (hA : 0 < A) (hB : 0 < B)
    (hi : d₀ < 5*I₀ ∨ w₀ < I₀ ∨ A ≤ planeA F*I₀ ∨ B ≤ planeB F*I₀)
    (b : ℕ → ℕ → ℕ → ℚ)
    (hpay : ∀ i < I₀, Pricing (tray F A B d₀ w₀) i τ (2*h) c cut p7000 M R₀ μ (b i))
    (hsurplus : 36 * bill (tray F A B d₀ w₀) τ (2*h) c cut I₀ R₀ b <
      (income S d₀ w₀ J (A-1) (B-1) h:ℚ)) :
    Γ.card < M + 2900*p7000*planeB F := by
  obtain ⟨U,u⟩ := obtain_mixed (A-1) (B-1) ch agree he hlift fit ht
  have hh := fit.low
  refine bound l graph light hx hy ha ha' hb on₀ hprice hμ hr (by omega) ht u.cap
    (bundle g s Γ A B d₀ w₀ τ (2*h) c) (fun _ => bundle_box F hA hB)
    (fun _ _ hv _ hz => bundle_contact _ hv _ hz) ?_ b hpay (altitude S d₀ w₀ h) ?_
  · apply bin_empty
    simpa only [tray,hx,hy,one_mul,mul_zero,add_zero] using hi
  · exact lt_of_mul_lt_mul_left (hsurplus.trans_le u.sum_rank) (by norm_num)
end Iris71.Geo.Radial.Quintic
end
end


section
set_option maxHeartbeats 1350000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {i j k τ t c cut p M m n R₀ d e : ℕ} {μ : ℚ} {q : Tray}

/-- One rank test for a fixed slice, independent of the remaining normal orders. -/
def PriceAt (μ : ℚ) (d e m M : ℕ) (pay : ℚ) : Prop :=
  ∃ u s : ℚ, 0 ≤ u ∧ u < 1 ∧ μ*((1-s^2)*d) ≤ u*m ∧
    JetVolume7111.Enhanced d e m s (cost u) M u ∧ ticket d e s ≤ pay

structure Table (q : Tray) (i τ c cut p M R₀ : ℕ) (μ : ℚ) (b : ℕ → ℕ → ℚ) : Prop where
  nonneg : ∀ j ≤ limit q i, ∀ m < R₀, 0 ≤ b j m
  price : ∀ j k m : ℕ, j ≤ k → k ≤ limit q i → c*(k-j) < τ*(m+1) →
    let r := q.sizes i k j
    r 1 < p ∧ PriceAt μ (r 0) (r 1+p*r 2) (cut+m+1) M (if m < R₀ then b j m else 0)

lemma pricing_time (hc : 0 < c) (hu : 0 < τ) (hx : start i τ t cut ≤ n)
    (hj : j ≤ min (limit q i) ((n-start i τ t cut)/c)) :
    let k := min (limit q i) ((n-start i τ t cut)/c)
    let m := (n-(start i τ t cut+c*j))/τ
    start i τ t cut+c*j+τ*m ≤ n ∧ n < start i τ t cut+c*j+τ*(m+1) ∧
      c*(k-j) < τ*(m+1) ∧ t*i+c*j+τ*(cut+m+1-1) < n+1 := by
  intro k m
  have hk : c*k ≤ n-start i τ t cut := by
    rw [mul_comm]; exact (Nat.le_div_iff_mul_le hc).mp (min_le_right _ _)
  have hj' : c*j ≤ c*k := Nat.mul_le_mul_left _ hj
  have hm : τ*m ≤ n-(start i τ t cut+c*j) := Nat.mul_div_le _ _
  have hm' : n-(start i τ t cut+c*j) < τ*(m+1) := by
    rw [mul_comm τ (m+1)]; exact (Nat.div_lt_iff_lt_mul hu).mp (Nat.lt_succ_self _)
  rw [Nat.mul_sub,Nat.add_sub_cancel,Nat.mul_add τ cut m]
  unfold start at *
  omega

theorem Table.pricing {b : ℕ → ℕ → ℚ} (tab : Table q i τ c cut p7000 M R₀ μ b)
    (hc : 0 < c) (hu : 0 < τ) (hw : q.capW < p7000) (t : ℕ) :
    Pricing q i τ t c cut p7000 M R₀ μ b := by
  refine ⟨tab.nonneg,?_⟩
  intro n hn
  let k := min (limit q i) ((n-start i τ t cut)/c)
  let m := fun j => (n-(start i τ t cut+c*j))/τ
  have hk : k ≤ limit q i := min_le_left _ _
  have hh (j : ℕ) (hj : j ≤ k) := pricing_time (q:=q) hc hu hn hj
  have hp (j : ℕ) (hj : j ≤ k) := tab.price j k (m j) hj hk (hh j hj).2.2.1
  have hprice (j : ℕ) (hj : j ≤ k) := (hp j hj).2
  unfold PriceAt at hprice
  choose! u s hs using hprice
  have hkd : k ≤ q.depth i := hk.trans (min_le_left _ _)
  have hkw : 2*k ≤ q.room i := by unfold limit at hk;omega
  let row : Row q i τ t c (n+1) p7000 M μ :=
    ⟨k,fun j => cut+m j+1,u,s,hkd,hkw,fun j hj => factorial_ne
      (by unfold Tray.room at hkw;omega),fun j hj => (hh j hj).2.2.2,
      fun j hj => (hp j hj).1,fun _ _ => Nat.succ_pos _,fun j hj => (hs j hj).1,
      fun j hj => (hs j hj).2.1,fun j hj => (hs j hj).2.2.1,fun j hj => (hs j hj).2.2.2.1⟩
  refine ⟨row,rfl,?_⟩
  unfold Row.pay charge residual
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hk))
    (fun j hj _ => course_nn (tab.nonneg j (Nat.le_of_lt_succ (mem_range.mp hj))) _ _ _))
  apply sum_le_sum
  intro j hj
  have hj' : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
  refine (hs j hj').2.2.2.2.trans ?_
  have hn' := tab.nonneg j (hj'.trans hk)
  split
  next h => exact course_le hn' h (hh j hj').1 (hh j hj').2.1
  exact course_nn hn' _ _ _
end Iris71.Geo.Radial.Quintic
end
end

section
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {μ μ' u s v z x y : ℚ} {D E M d e m n p : ℕ}

/-- After the largest shift is reached a single zero-price test suffices
for the entire infinite tail. -/
private lemma continue_cut {a b L m n : ℚ} (ha : 0 ≤ a) (hL : 0 ≤ L) (hm : 0 < m)
    (hmn : m ≤ n) (hc : a + m*b < L*m^2) : a+n*b < L*n^2 := by
  have hb : b < L*m := by
    apply lt_of_mul_lt_mul_left _ hm.le
    linarith only [ha,hc]
  have ht := mul_nonneg (sub_nonneg.mpr hmn) (sub_nonneg.mpr hb.le)
  have hn := mul_nonneg (mul_nonneg hL (hm.le.trans hmn)) (sub_nonneg.mpr hmn)
  linarith only [ht,hn,hc]

structure Voucher (μ : ℚ) (D E m M : ℕ) (v u s z : ℚ) : Prop where
  positive : 0 < m
  lo : 0 ≤ s
  hi : s ≤ 1
  start : 0 ≤ u
  stop : u < 1
  cost_le : cost u ≤ z
  small : μ*((1-s^2)*D) ≤ u*m
  test : ((D:ℚ)*E*(1-s)*(z+2*s)+m*((D:ℚ)+E) < (M:ℚ)*(m:ℚ)^2 ∨
    (D:ℚ)*E*(1-s)*(z+1127/1000*s)+3*m*((D:ℚ)+E) < (M:ℚ)*(m:ℚ)^2) ∨
    (u ≤ 17/250 ∧ 0 < s ∧
      (D:ℚ)*E*JetVolume7111.Third.factor s+3*m*((D:ℚ)+E) < (M:ℚ)*(m:ℚ)^2)
  pay : ticket D E s ≤ v

lemma Voucher.apply (a : Voucher μ D E m M v u s z) (hn : m ≤ n) (hd : d ≤ D) (he : e ≤ E)
    (h0 : 0 ≤ μ') (hμ : μ' ≤ μ) : PriceAt μ' d e n M v := by
  have hμ₀ := h0.trans hμ
  have hx := a.lo
  have hy := a.hi
  have hu := a.start
  have hw : 0 ≤ 1-s := sub_nonneg.mpr hy
  have hw' : 0 ≤ 1-s^2 := by nlinarith
  have hz : 0 ≤ cost u := le_trans (by norm_num : (0:ℚ) ≤ 89/10) (le_max_left _ _)
  have hz' := hz.trans a.cost_le
  have hn' : (m:ℚ) ≤ n := Nat.cast_le.mpr hn
  have hd' : (d:ℚ) ≤ D := Nat.cast_le.mpr hd
  have he' : (e:ℚ) ≤ E := Nat.cast_le.mpr he
  refine ⟨u,s,hu,a.stop,?_,?_,?_⟩
  · refine le_trans ?_ (a.small.trans (mul_le_mul_of_nonneg_left hn' hu))
    gcongr
  · have := a.cost_le
    rcases a.test with (old|sharp)|⟨hsmall,hpos,cut⟩
    · left
      left
      refine lt_of_le_of_lt ?_ (continue_cut (by positivity) (by positivity)
        (Nat.cast_pos.mpr a.positive) hn' old)
      gcongr
    · refine Or.inl (Or.inr ⟨le_max_left _ _,hx,hy,?_⟩)
      rw [mul_assoc (3:ℚ) (m:ℚ) _,mul_left_comm (3:ℚ) (m:ℚ) _] at sharp
      rw [mul_assoc (3:ℚ) (n:ℚ) _,mul_left_comm (3:ℚ) (n:ℚ) _]
      refine lt_of_le_of_lt ?_ (continue_cut (by positivity) (by positivity)
        (Nat.cast_pos.mpr a.positive) hn' sharp)
      gcongr
    · refine Or.inr ⟨hsmall,hpos,hy,?_⟩
      have hf := JetVolume7111.Third.factor_nonneg hx hy
      rw [mul_assoc (3:ℚ) (m:ℚ) _,mul_left_comm (3:ℚ) (m:ℚ) _] at cut
      rw [mul_assoc (3:ℚ) (n:ℚ) _,mul_left_comm (3:ℚ) (n:ℚ) _]
      refine lt_of_le_of_lt ?_ (continue_cut (by positivity) (by positivity)
        (Nat.cast_pos.mpr a.positive) hn' cut)
      gcongr
  · apply le_trans _ a.pay
    unfold ticket
    split
    · exact le_rfl
    gcongr
end Iris71.Geo.Radial.Quintic
end
end

section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {D T m M p h l q K : ℕ}

def rate (p h : ℕ) : ℚ := ((9894+h:ℚ)*1000)/(129*p)
def units (D T l : ℕ) : ℕ :=
  if l = 0 then 0 else D*T*l*l+(T+1)*1024^2

/-- The angular parameters are on lattices of denominators 1024 and 10000.
The price checks are natural-number inequalities throughout. -/
structure Stamp (D T m M p h l q K : ℕ) : Prop where
  positive : 0 < m
  power : D < p
  angle : l ≤ 1024
  distance : q < 10000
  floor : 8900 ≤ K
  ceil : 10000*(4000*10000+4001*(10000-q)) ≤ K*(10000-q)^2
  small : (9894+h)*1000*D*(1024^2-l^2)*10000 ≤ q*129*p*m*1024^2
  test : (D*T*(1024-l)*(K*1024+2000*l)+(T+1)*m*1000*1024^2 < M*m*m*1000*1024^2 ∨
    D*T*(1024-l)*(K*1024+1127*l)+(T+1)*m*3000*1024^2 < M*m*m*1000*1024^2) ∨
    (q ≤ 680 ∧ 0 < l ∧
      D*T*(1024-l)*(8900*1024^4+4300*l^3*1024)+3*((T+1)*m*1000*1024^2)*1024^3 <
        M*m*m*1000*1024^2*1024^3+D*T*(1024-l)*(5200*l*1024^3+2100*l^2*1024^2+1200*l^4))

lemma Stamp.cost_le (a : Stamp D T m M p h l q K) :
    cost (q/10000) ≤ (K:ℚ)/1000 := by
  have hd : (q:ℚ) < 10000 := by exact_mod_cast a.distance
  have hf : (8900:ℚ) ≤ K := by exact_mod_cast a.floor
  have hc := Nat.cast_le (α:=ℚ) |>.mpr a.ceil
  push_cast [Nat.cast_sub a.distance.le] at hc
  have hh : 0 < 1-(q:ℚ)/10000 := by linarith
  unfold cost
  refine max_le (by linarith) ?_
  field_simp
  linarith only [hc]

lemma Stamp.smallness (a : Stamp D T m M p h l q K) :
    rate p h * ((1-((l:ℚ)/1024)^2)*D) ≤ (q:ℚ)/10000*m := by
  have hp := Nat.cast_pos (α:=ℚ) |>.mpr (Nat.zero_lt_of_lt a.power)
  have hh := Nat.cast_le (α:=ℚ) |>.mpr a.small
  have hs : l^2 ≤ 1048576 := Nat.pow_le_pow_left a.angle 2
  push_cast [Nat.cast_sub hs] at hh
  unfold rate
  field_simp
  linarith only [hh]

lemma Stamp.voucher (a : Stamp D T m M p h l q K) :
    Voucher (rate p h) D (p*T) m (p*M) ((p:ℚ)*units D T l/1024^2) (q/10000) (l/1024) (K/1000) := by
  have hd : (q:ℚ) < 10000 := by exact_mod_cast a.distance
  have hD : (D:ℚ)+1 ≤ p := by exact_mod_cast a.power
  have hl : (l:ℚ) ≤ 1024 := by exact_mod_cast a.angle
  refine ⟨a.positive,by positivity,by linarith,by positivity,by linarith,a.cost_le,a.smallness,?_,?_⟩
  · have hp := Nat.cast_pos (α:=ℚ) |>.mpr (Nat.zero_lt_of_lt a.power)
    have h₂ := mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α:=ℚ) m)
    rcases a.test with (ht|ht)|⟨hu,hs,ht⟩
    · left
      left
      have hh := Nat.cast_lt (α:=ℚ) |>.mpr ht
      push_cast [Nat.cast_sub a.angle] at hh
      have h₁ := mul_lt_mul_of_pos_left hh hp
      push_cast
      linarith only [h₁,h₂]
    · left
      right
      have hh := Nat.cast_lt (α:=ℚ) |>.mpr ht
      push_cast [Nat.cast_sub a.angle] at hh
      have h₁ := mul_lt_mul_of_pos_left hh hp
      push_cast
      linarith only [h₁,h₂]
    · have hq : (q:ℚ) ≤ 680 := by exact_mod_cast hu
      have hs' : (0:ℚ) < l := by exact_mod_cast hs
      refine Or.inr ⟨by linarith,by positivity,?_⟩
      have hh := Nat.cast_lt (α:=ℚ) |>.mpr ht
      push_cast [Nat.cast_sub a.angle] at hh
      have h₁ := mul_lt_mul_of_pos_left hh hp
      unfold JetVolume7111.Third.factor
      push_cast
      linarith only [h₁,h₂]
  · unfold ticket units
    by_cases h : l = 0
    · simp [h]
    simp only [div_eq_zero_iff,Nat.cast_eq_zero,h,false_or,OfNat.ofNat_ne_zero,ite_false]
    push_cast
    linarith only [hD]
end Iris71.Geo.Radial.Quintic
end
end

section
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {i j i₀ j₀ k m τ c c₀ τ₀ p lo hi δ b g : ℕ} {q : Tray}

/-- Maximal shift in a rectangle whose normal level is at most m.
The right endpoint is open, which saves one at exact quotients. -/
def shift (τ₀ c₀ m : ℕ) := (τ₀*(m+1)-1)/c₀
def reach (q : Tray) (i j δ : ℕ) :=
  width (q.depth i) (q.room i) j (min (limit q i-j) δ)
def tagCap (B lo hi i g : ℕ) :=
  B+hi*(g-i)-lo*(i-g)
def jetCap (q : Tray) (i j δ : ℕ) := q.depth i-j+4*reach q i j δ

theorem shift_le (hratio : τ*c₀ ≤ τ₀*c) (hc : 0 < c) (h₀ : 0 < c₀)
    (ht : c*(k-j) < τ*(m+1)) : k-j ≤ shift τ₀ c₀ m := by
  unfold shift
  apply (Nat.le_div_iff_mul_le h₀).mpr
  have hx := Nat.mul_lt_mul_of_pos_right ht h₀
  have hy := Nat.mul_le_mul_right (m+1) hratio
  have hz : (k-j)*c₀ < τ₀*(m+1) := by
    apply lt_of_mul_lt_mul_left _ hc.le
    linarith only [hx,hy]
  omega

theorem tag_le {B : ℕ} (hl : lo ≤ b) (hu : b ≤ hi) (hi₀ : i₀ ≤ i)
    (hB : b*i < B) (hg : g ≤ δ) :
    B-b*i-1+b*g+1 ≤ tagCap B lo hi i₀ δ := by
  have h₁ := Nat.mul_le_mul_left b hi₀
  have h₂ := Nat.mul_le_mul_left b hg
  have hB' : B-b*i-1+(b*i+1) = B := by
    rw [Nat.sub_sub,Nat.sub_add_cancel hB]
  unfold tagCap
  by_cases h : i₀ ≤ δ
  · have hh := Nat.mul_le_mul_right (δ-i₀) hu
    rw [Nat.mul_sub] at hh
    rw [Nat.sub_eq_zero_of_le h,mul_zero]
    omega
  · have hh := Nat.mul_le_mul_right (i₀-δ) hl
    have hx := Nat.mul_le_mul_left b (by omega : δ ≤ i₀)
    rw [Nat.mul_sub b] at hh
    rw [Nat.sub_eq_zero_of_le (by omega : δ ≤ i₀),mul_zero,add_zero]
    apply Nat.le_sub_of_add_le
    omega

private lemma subtract_le {a b c d : ℕ} (h : a ≤ b) (k : c ≤ d) : a-d ≤ b-c := by omega

theorem sizes_le (hl : lo ≤ q.b) (hu : q.b ≤ hi)
    (ha : 0 < q.A) (ha' : q.A+q.a*(q.capW+q.capW/2) ≤ p) (hb : q.b*i < q.B)
    (hi₀ : i₀ ≤ i) (hj₀ : j₀ ≤ j) (hk : k ≤ limit q i) (hδ : k-j ≤ δ) :
    let r := q.sizes i k j
    r 1 < p ∧ r 0 ≤ jetCap q i₀ j₀ δ ∧ r 1+p*r 2 ≤ p*tagCap q.B lo hi i₀ (reach q i₀ j₀ δ) := by
  have hw : q.room i ≤ q.room i₀ :=
    Nat.sub_le_sub_left (Nat.mul_le_mul_left q.y hi₀) q.capW
  have hd : q.depth i ≤ q.depth i₀ :=
    Nat.sub_le_sub_left (Nat.mul_le_mul_left q.x hi₀) q.capD
  let g := width (q.depth i) (q.room i) j (k-j)
  have hlim : limit q i ≤ limit q i₀ := min_le_min hd (Nat.div_le_div_right hw)
  have hk' : k ≤ limit q i₀ := hk.trans hlim
  have hle : k-j ≤ min (limit q i₀-j₀) δ := le_min (subtract_le hk' hj₀) hδ
  have hg : g ≤ reach q i₀ j₀ δ := by
    unfold g reach width
    exact min_le_min
      (Nat.add_le_add (subtract_le hw (Nat.mul_le_mul_left _ hj₀)) (subtract_le hle hj₀))
      (Nat.add_le_add (subtract_le hd hj₀) (Nat.mul_le_mul_left _ hle))
  have hg' : g ≤ q.capW+q.capW/2 := by
    have hw' : q.room i ≤ q.capW := Nat.sub_le _ _
    have hk'' : k ≤ q.capW/2 := (le_trans hk (min_le_right _ _)).trans (Nat.div_le_div_right hw')
    exact le_trans (min_le_left _ _) (Nat.add_le_add ((Nat.sub_le _ _).trans hw')
      ((Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans hk'')))
  have hc := Nat.mul_le_mul_left q.a hg'
  have ht := tag_le hl hu hi₀ hb hg
  have hr : q.left i+q.a*g < p := by unfold Tray.left;omega
  change q.left i+q.a*g < p ∧ q.depth i-j+4*g ≤ jetCap q i₀ j₀ δ ∧
    q.left i+q.a*g+p*(q.right i+q.b*g) ≤ _
  refine ⟨hr,?_,?_⟩
  · exact Nat.add_le_add (subtract_le hd hj₀) (Nat.mul_le_mul_left _ hg)
  refine le_trans ?_ (Nat.mul_le_mul_left p ht)
  rw [Nat.mul_succ]
  unfold Tray.right
  omega

end Iris71.Geo.Radial.Quintic
end
end

section
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {i j m n τ c c₀ τ₀ p lo hi δ cut M R₀ h : ℕ} {q : Tray} {μ : ℚ}

def quoteUnits (p x : ℕ) : ℚ := (p:ℚ)*x/1024^2

/-- A test at the bottom left corner of one cell, with any safe upper
bound on the vertical displacement. The zero-angle continuation can cover
all remaining normal orders. -/
def Covers (q : Tray) (lo hi τ₀ c₀ cut p M h i j m v : ℕ) : Prop :=
  ∃ i₀ j₀ m₀ δ l u K : ℕ, i₀ ≤ i ∧ j₀ ≤ j ∧ m₀ ≤ m ∧
    (shift τ₀ c₀ m ≤ δ ∨ limit q i₀-j₀ ≤ δ) ∧
    let d := jetCap q i₀ j₀ δ
    let e := tagCap q.B lo hi i₀ (reach q i₀ j₀ δ)
    Stamp d e (cut+m₀+1) M p h l u K ∧ units d e l ≤ v

theorem of_cells (hl : lo ≤ q.b) (hu : q.b ≤ hi)
    (ha : 0 < q.A) (ha' : q.A+q.a*(q.capW+q.capW/2) ≤ p) (hb : q.b*i < q.B)
    (hc₀ : 0 < c₀) (hc : 0 < c) (ht : τ*c₀ ≤ τ₀*c)
    (hm : 0 ≤ μ) (hr : μ ≤ rate p h) (b : ℕ → ℕ → ℕ)
    (hcell : ∀ j ≤ limit q i, ∀ m, Covers q lo hi τ₀ c₀ cut p M h i j m
      (if m < R₀ then b j m else 0)) :
    Table q i τ c cut p (p*M) R₀ μ (fun j m => quoteUnits p (b j m)) := by
  refine ⟨fun _ _ _ _ => by unfold quoteUnits;positivity,?_⟩
  intro j k m hj hk hcost
  obtain ⟨i₀,j₀,m₀,δ,l,u,K,hi₀,hj₀,hm₀,hδ,a,hv⟩ := hcell j (hj.trans hk) m
  have hs : k-j ≤ δ := by
    rcases hδ with hδ|hδ
    · exact (shift_le ht hc hc₀ hcost).trans hδ
    · have hd : q.depth i ≤ q.depth i₀ :=
        Nat.sub_le_sub_left (Nat.mul_le_mul_left q.x hi₀) q.capD
      have hw : q.room i ≤ q.room i₀ :=
        Nat.sub_le_sub_left (Nat.mul_le_mul_left q.y hi₀) q.capW
      have hx : limit q i ≤ limit q i₀ := min_le_min hd (Nat.div_le_div_right hw)
      omega
  obtain ⟨hA,hD,hE⟩ := sizes_le hl hu ha ha' hb hi₀ hj₀ hk hs
  refine ⟨hA,?_⟩
  obtain ⟨u',s',hu',hl',ha'',hc',hpay⟩ :=
    a.voucher.apply (Nat.succ_le_succ (Nat.add_le_add_left hm₀ cut)) hD hE hm hr
  refine ⟨u',s',hu',hl',ha'',hc',hpay.trans ?_⟩
  have h₁ := Nat.cast_le (α:=ℚ) |>.mpr hv
  have h₂ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg p))
    (by norm_num : (0:ℚ) ≤ 1024^2)
  by_cases hh : m < R₀
  · simpa [hh,quoteUnits] using h₂
  simpa [hh] using h₂

end Iris71.Geo.Radial.Quintic
end
end

section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical
variable {q : Tray} {i j p I₀ R₀ τ t c cut : ℕ}

def boxSix (q : Tray) (i j : ℕ) :=
  jets6 (q.capD+1-q.x*i-j) (q.capW+1-q.y*i-2*j)*(q.A-q.a*i)*(q.B-q.b*i)
def driftSix (q : Tray) (I₀ : ℕ) := ∑ i ∈ range I₀, boxSix q (i+1) 0
def tailSix (q : Tray) := ∑ j ∈ range (limit q 0), boxSix q 0 (j+1)
def sumUnits (q : Tray) (I₀ R₀ : ℕ) (b : ℕ → ℕ → ℕ → ℕ) :=
  ∑ i ∈ range I₀, ∑ j ∈ range (limit q i+1), ∑ m ∈ range R₀, b i j m
def spending (q : Tray) (τ t c cut p I₀ R₀ : ℕ) (b : ℕ → ℕ → ℕ → ℕ) :=
  1024^2*(t*driftSix q I₀+τ*cut*boxSix q 0 0+c*tailSix q)+6*τ*p*sumUnits q I₀ R₀ b

lemma box_eq (q : Tray) (i j : ℕ) : (boxSix q i j:ℚ) = 6*rankBox q i j := by
  unfold boxSix rankBox
  rw [← bin_six]; push_cast; rfl

lemma charge_eq (b : ℕ → ℕ → ℕ → ℕ) (q : Tray) (I₀ R₀ p : ℕ) :
    (p:ℚ)*sumUnits q I₀ R₀ b =
      1024^2 * ∑ i ∈ range I₀, volume q i R₀ (fun j m => quoteUnits p (b i j m)) := by
  unfold sumUnits volume quoteUnits
  push_cast
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun m _ => ?_
  ring

lemma spending_eq (b : ℕ → ℕ → ℕ → ℕ) (q : Tray) (τ t c cut p I₀ R₀ : ℕ) :
    (spending q τ t c cut p I₀ R₀ b:ℚ) =
    6*1024^2 * bill q τ t c cut I₀ R₀ (fun i j m => quoteUnits p (b i j m)) := by
  have h₁ : (driftSix q I₀:ℚ) = 6*∑ i ∈ range I₀, rankBox q (i+1) 0 := by
    unfold driftSix
    simp only [Nat.cast_sum,box_eq,mul_sum]
  have h₂ : (tailSix q:ℚ) = 6*∑ j ∈ range (limit q 0), rankBox q 0 (j+1) := by
    unfold tailSix
    simp only [Nat.cast_sum,box_eq,mul_sum]
  unfold spending bill
  push_cast
  rw [h₁,h₂,box_eq]
  linear_combination 6*(τ:ℚ) * charge_eq b q I₀ R₀ p

lemma surplus {R : ℤ} {b : ℕ → ℕ → ℕ → ℕ}
    (h : 36 * (spending q τ t c cut p I₀ R₀ b:ℤ) < 6*1024^2*R) :
    36 * bill q τ t c cut I₀ R₀ (fun i j m => quoteUnits p (b i j m)) < (R:ℚ) := by
  have hh : 36 * (spending q τ t c cut p I₀ R₀ b:ℚ) < 6*1024^2*(R:ℚ) := by exact_mod_cast h
  rw [spending_eq] at hh
  linarith only [hh]
end Iris71.Geo.Radial.Quintic
end
end

section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable {P : Ideal R} {F : R} {H : Raw} {g : Decoders} {s : K} {Γ : Finset K}
variable {d A B τ h c d₀ w₀ cut R₀ I₀ M S J : ℕ} {μ : ℚ}
variable {r : I → K} {B₀ V : Polynomial K} {f : Decoders} {a : ℕ}

variable {τ₀ c₀ lo hi top fee : ℕ}
structure Receipt (q : Tray) (τ t c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee : ℕ)
    (b : ℕ → ℕ → ℕ → ℕ) : Prop where
  tag : 0 < q.A
  span : 0 < q.B
  char : q.capW < p7000
  budget : q.A+q.a*(q.capW+q.capW/2) ≤ p7000
  low : lo ≤ q.b
  high : q.b ≤ hi
  active : ∀ i < I₀, q.b*i < q.B
  endBox : q.capD < 5*I₀ ∨ q.capW < I₀ ∨ q.A ≤ q.a*I₀ ∨ q.B ≤ q.b*I₀
  steps : 0 < c₀
  motion : 0 < c
  ceiling : τ*c₀ ≤ τ₀*c
  cost : p7000*M + 2900*p7000*q.b ≤ fee*100000000000000
  cover : ∀ i < I₀, ∀ j ≤ limit q i, ∀ m, Covers q lo hi τ₀ c₀ cut p7000 M top i j m
    (if m < R₀ then b i j m else 0)
  surplus : 36 * (spending q τ t c cut p7000 I₀ R₀ b:ℤ) <
    6*1024^2 * income S q.capD q.capW J (q.A-1) (q.B-1) h

/-- Natural-number witnesses for the quintic bound. A receipt can use
different corner parameters for the finite grid and for its infinite tail. -/
theorem count_of_receipt (l : PlaneLaw P F d) (graph : InGraph P F H) (light : TwoLight P)
    (hx : planeX F = 5) (hy : planeY F = 1) (ha : 0 < planeA F)
    (ha' : planeA F ≤ 11000) (hb : 0 < planeB F) (on₀ : On g s P Γ)
    (hprice : PointPrice (pair g s) Γ μ) (hμ : 0 ≤ μ) (hr : μ*35 ≤ 1/100)
    (ch : Chord r g Γ B₀ V f a s) (agree : ∀ z ∈ Γ, 178315 ≤ (marks r (g z)).card)
    (he : a+h = B₀.natDegree) (hlift : HasMixedLift g s Γ h τ c)
    (fit : Mixed.Fits S d₀ w₀ J h) (ht : 2*h ≤ c)
    (b : ℕ → ℕ → ℕ → ℕ) (hprice' : μ ≤ rate p7000 top)
    (rc : Receipt (tray F A B d₀ w₀) τ (2*h) c S J h cut I₀ R₀ M τ₀ c₀ lo hi top fee b) :
    Γ.card < fee*100000000000000 := by
  have hc := rc.motion
  have hτ := hc.trans_le hlift.2.1
  refine lt_of_lt_of_le ?_ rc.cost
  refine count l graph light hx hy ha ha' hb on₀ hprice hμ hr ch agree he hlift fit ht
    rc.tag rc.span rc.endBox (fun i j m => quoteUnits p7000 (b i j m)) ?_ (surplus rc.surplus)
  intro i hi'
  exact (of_cells rc.low rc.high rc.tag rc.budget (rc.active i hi') rc.steps rc.motion rc.ceiling
    hμ hprice' (b i) (rc.cover i hi')).pricing hc hτ rc.char (2*h)
end Iris71.Geo.Radial.Quintic
end
end

section
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
namespace Iris71.Geo.Radial.Quintic
open Finset
structure Page where
  D : ℕ
  W : ℕ
  B : ℕ
  lo : ℕ
  hi : ℕ
  M : ℕ
  top : ℕ
  τ : ℕ
  c : ℕ
  cut : ℕ
  step : ℕ
  di : ℕ
  dj : ℕ
  stop : ℕ

namespace Page
def reject : ℕ := 1000000000000000000000000000000000000000000
def divUp (x y : ℕ) := (x+y-1)/y
def stampTest (a : Page) (D T m l : ℕ) : Bool :=
  let q := divUp ((9894+a.top)*1000*D*(1024^2-l^2)*10000) (129*2130706433*m*1024^2)
  let y := 10000-q
  let K := max 8900 (divUp (10000*(4000*10000+4001*y)) (y^2))
  let target := a.M*m*m*1000*1024^2
  let cross := D*T*(1024-l)
  let edge := (T+1)*m*1000*1024^2
  decide (D < 2130706433) && decide (l ≤ 1024) && decide (q < 10000) &&
    ((decide (cross*(K*1024+2000*l)+edge < target) ||
      decide (cross*(K*1024+1127*l)+3*edge < target)) ||
     decide (q ≤ 680 ∧ 0 < l ∧ cross*(8900*1024^4+4300*l^3*1024)+3*edge*1024^3 <
       target*1024^3+cross*(5200*l*1024^3+2100*l^2*1024^2+1200*l^4)))

def slot (a : Page) (i j m δ l : ℕ) : ℕ :=
  let x := a.D-5*i-j
  let y := a.W-i-2*j
  let g := min (y+(δ-j)) (x+2*δ)
  let D := x+4*g
  let T := a.B+a.hi*(g-i)-a.lo*(i-g)
  if stampTest a D T (a.cut+m+1) l then
    if l = 0 then 0 else D*T*l*l+(T+1)*1024^2
  else reject

/-- The next 11-bit angle is explicit or predicted from the previous two.
Correctness uses the checked angle at each slot independently. -/
def advance (z prior : ℕ) : ℕ :=
  let w := z/2048
  if w = 1 then 1 else
    let u := w%8
    if u = 7 then w/8 else
      (w/8)*2048 + (if u = 6 then 0 else 2*(z%2048)+1-prior-u)

def scan (a : Page) (i j : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,_ => reject
  | n+1,m,z,prior =>
    let cap := min (a.D-5*i) ((a.W-i)/2)-j
    if z = 1 then slot a i j m cap 0
    else
      let δ := min cap ((a.τ*(m+a.step)-1)/a.c)
      a.step*slot a i j m δ (z%2048) + scan a i j n (m+a.step) (advance z prior) (z%2048)

def row (a : Page) (i : ℕ) : ℕ → List ℕ → ℕ
  | j,[] => if min (a.D-5*i) ((a.W-i)/2) < j then 0 else reject
  | j,z::zs =>
    let nx := min a.di (a.stop-i)
    let ny := min a.dj (min (a.D-5*i) ((a.W-i)/2)+1-j)
    a.scan i j 144 0 z 0*nx*ny+a.row i (j+a.dj) zs
def rows (a : Page) : ℕ → List (List ℕ) → ℕ
  | _,[] => 0
  | i,z::zs => a.row i 0 z + a.rows (i+a.di) zs
end Page
end Iris71.Geo.Radial.Quintic
end

section
set_option maxHeartbeats 1650000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Page
open Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry ProximityPrize.Benchmark
open scoped Classical
variable {a : Page} {q : Tray} {D T m l i j i₀ j₀ n δ : ℕ}

theorem divUp_mul (x y : ℕ) (hy : 0 < y) : x ≤ divUp x y * y := by
  unfold divUp
  have h := (Nat.div_lt_iff_lt_mul hy).mp (Nat.lt_succ_self ((x+y-1)/y))
  rw [Nat.succ_mul] at h
  omega

theorem stamp_ok (hm : 0 < m) (ht : a.stampTest D T m l = true) :
    ∃ q K : ℕ, Stamp D T m a.M p7000 a.top l q K := by
  let q := divUp ((9894+a.top)*1000*D*(1024^2-l^2)*10000) (129*2130706433*m*1024^2)
  let y := 10000-q
  let K := max 8900 (divUp (10000*(4000*10000+4001*y)) (y^2))
  simp only [stampTest,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨hd,hl⟩,hq⟩,ht⟩ := ht
  refine ⟨q,K,hm,hd,hl,hq,le_max_left _ _,?_,?_,?_⟩
  · have hy : 0 < y := Nat.sub_pos_of_lt hq
    exact le_trans (divUp_mul _ (y^2) (by positivity)) (Nat.mul_le_mul_right _ (le_max_right _ _))
  · have hx := divUp_mul ((9894+a.top)*1000*D*(1024^2-l^2)*10000)
      (129*2130706433*m*1024^2) (by positivity)
    change _ ≤ q*129*2130706433*m*1024^2
    simpa only [q,mul_assoc] using hx
  · rcases ht with (h|h)|h
    · exact Or.inl (Or.inl h)
    · left
      right
      change D*T*(1024-l)*(K*1024+1127*l)+3*((T+1)*m*1000*1024^2) < a.M*m*m*1000*1024^2 at h
      linarith only [h]
    · exact Or.inr h

structure Matches (a : Page) (q : Tray) : Prop where
  five : q.x = 5
  linear : q.y = 1
  total : q.capD = a.D
  room : q.capW = a.W
  tags : q.B = a.B

def cap (a : Page) (i : ℕ) := min (a.D-5*i) ((a.W-i)/2)
theorem Matches.max (h : a.Matches q) (i : ℕ) : limit q i = a.cap i := by
  simp only [limit,cap,Tray.depth,Tray.room,h.five,h.linear,h.total,h.room,one_mul]

def paysAt (a : Page) (q : Tray) (i j n v : ℕ) :=
  Covers q a.lo a.hi a.τ a.c a.cut p7000 a.M a.top i j n v

theorem slot_ok (h : a.Matches q) (hi : i₀ ≤ i) (hj : j₀ ≤ j) (hm : m ≤ n)
    (hd : δ ≤ a.cap i₀-j₀) (hd' : shift a.τ a.c n ≤ δ ∨ a.cap i₀-j₀ ≤ δ)
    (ht : a.slot i₀ j₀ m δ l < reject) :
    a.paysAt q i j n (a.slot i₀ j₀ m δ l) := by
  let x := a.D-5*i₀-j₀
  let y := a.W-i₀-2*j₀
  let g := min (y+(δ-j₀)) (x+2*δ)
  let D := x+4*g
  let T := a.B+a.hi*(g-i₀)-a.lo*(i₀-g)
  have hx : reach q i₀ j₀ δ = g := by
    simp only [reach,h.max,min_eq_right hd,width,Tray.room,Tray.depth,h.total,h.room,h.five,h.linear,one_mul]
    rfl
  have hy : jetCap q i₀ j₀ δ = D := by rw [jetCap,hx,Tray.depth,h.total,h.five]
  have hz : tagCap q.B a.lo a.hi i₀ (reach q i₀ j₀ δ) = T := by rw [hx,h.tags];rfl
  have ht' : a.stampTest D T (a.cut+m+1) l = true := by
    change (if a.stampTest D T (a.cut+m+1) l then units D T l else reject) < reject at ht
    split at ht
    · assumption
    exact False.elim ((lt_irrefl reject) ht)
  obtain ⟨u,K,hs⟩ := stamp_ok (Nat.succ_pos _) ht'
  refine ⟨i₀,j₀,m,δ,l,u,K,hi,hj,hm,by rw [h.max];exact hd',?_⟩
  dsimp only
  rw [hy,hz]
  refine ⟨hs,?_⟩
  change units D T l ≤ if a.stampTest D T (a.cut+m+1) l then units D T l else reject
  rw [ite_eq_left ht']

end Iris71.Geo.Radial.Quintic.Page
end
end

section
set_option maxHeartbeats 1650000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Page
open Finset
open scoped Classical
variable {a : Page} {q : Tray} {i j i₀ j₀ m n u v : ℕ}
def length (a : Page) := 144*a.step
def Paid (a : Page) (q : Tray) (i j m v : ℕ) : Prop :=
  ∃ b : ℕ → ℕ, (∑ k ∈ range a.length, b k) ≤ v ∧
    ∀ k, m ≤ k → a.paysAt q i j k (if k < a.length then b k else 0)

theorem paysAt.mono (h : a.paysAt q i j n u) (hu : u ≤ v) : a.paysAt q i j n v := by
  obtain ⟨x,y,r,δ,l,z,K,hx,hy,hr,hδ,hz,hv⟩ := h
  exact ⟨x,y,r,δ,l,z,K,hx,hy,hr,hδ,hz,hv.trans hu⟩

theorem Paid.extend (h : a.Paid q i j (m+a.step) v) (hm : m+a.step ≤ a.length)
    (hs : ∀ k, m ≤ k → k < m+a.step → a.paysAt q i j k u) :
    a.Paid q i j m (a.step*u+v) := by
  obtain ⟨b,hb,hd⟩ := h
  let r := fun k => if k ∈ Ico m (m+a.step) then u else 0
  refine ⟨fun k => r k+b k,?_,?_⟩
  · rw [sum_add_distrib]
    refine Nat.add_le_add ?_ hb
    unfold r
    rw [← sum_filter]
    have hx : (range a.length).filter (fun k => k ∈ Ico m (m+a.step)) = Ico m (m+a.step) := by
      ext k
      simp only [mem_filter,mem_range,mem_Ico]
      omega
    rw [hx,sum_const,Nat.card_Ico,smul_eq_mul,Nat.add_sub_cancel_left]
  intro k hk
  by_cases h : k < m+a.step
  · rw [ite_eq_left (h.trans_le hm)]
    apply (hs k hk h).mono
    dsimp only [r]
    rw [ite_eq_left (mem_Ico.mpr ⟨hk,h⟩)]
    omega
  refine (hd k (by omega)).mono ?_
  split
  · exact Nat.le_add_left _ _
  · exact le_rfl

theorem scan_ok (h : a.Matches q) (hi : i₀ ≤ i) (hj : j₀ ≤ j) (ha : 0 < a.step)
    (f m z prior : ℕ) (hm : m+f*a.step ≤ a.length)
    (ht : a.scan i₀ j₀ f m z prior < reject) :
    a.Paid q i j m (a.scan i₀ j₀ f m z prior) := by
  induction f generalizing m z prior with
  | zero => rw [scan] at ht;exact False.elim ((lt_irrefl _) ht)
  | succ f ih =>
    let t := a.cap i₀-j₀
    let δ := min t ((a.τ*(m+a.step)-1)/a.c)
    rw [scan] at ht ⊢
    by_cases hz : z = 1
    · simp only [hz,ite_true] at ht ⊢
      refine ⟨fun _ => 0,by simp,?_⟩
      intro k hk
      simp only [ite_self]
      have hy := slot_ok h hi hj hk (le_rfl : t ≤ a.cap i₀-j₀) (Or.inr le_rfl) ht
      have he : a.slot i₀ j₀ m t 0 = 0 := by
        change a.slot i₀ j₀ m t 0 < reject at ht
        simp only [slot,ite_true] at ht ⊢
        split at ht
        next hx => simp only [hx,ite_true]
        exact False.elim ((lt_irrefl _) ht)
      rwa [he] at hy
    · simp only [hz,ite_false] at ht ⊢
      rw [Nat.succ_mul] at hm
      have hs : a.slot i₀ j₀ m δ (z%2048) < reject :=
        lt_of_le_of_lt (Nat.le_mul_of_pos_left _ ha) ((Nat.le_add_right _ _).trans_lt ht)
      refine Paid.extend (ih (m+a.step) (advance z prior) (z%2048) (by omega) ((Nat.le_add_left _ _).trans_lt ht))
        (by omega) ?_
      intro k hk hk'
      refine slot_ok h hi hj hk (min_le_left _ _) ?_ hs
      have hh : shift a.τ a.c k ≤ (a.τ*(m+a.step)-1)/a.c :=
        Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.mul_le_mul_left a.τ hk') _)
      unfold cap
      omega
end Iris71.Geo.Radial.Quintic.Page
end
end

section
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Page
open Finset
open scoped Classical
variable {a : Page} {q : Tray} {i j x m v : ℕ}

def least (a : Page) (q : Tray) (i j : ℕ) :=
  sInf {v | a.Paid q i j 0 v ∨ reject ≤ v}

theorem least_paid (h : a.least q i j < reject) : a.Paid q i j 0 (a.least q i j) := by
  have hne : {v | a.Paid q i j 0 v ∨ reject ≤ v}.Nonempty := ⟨reject,Or.inr le_rfl⟩
  exact (show a.Paid q i j 0 (a.least q i j) ∨ reject ≤ a.least q i j from
    Nat.sInf_mem hne).resolve_right h.not_ge

theorem least_le (h : a.Matches q) (ha : 0 < a.step) (hi : i ≤ x) {y : ℕ} (hj : j ≤ y) (z : ℕ) :
    a.least q x y ≤ a.scan i j 144 0 z 0 := by
  apply Nat.sInf_le
  by_cases hn : a.scan i j 144 0 z 0 < reject
  · exact Or.inl (scan_ok h hi hj ha 144 0 z 0 (by unfold length;omega) hn)
  exact Or.inr (le_of_not_gt hn)

theorem take_part {n j r w u : ℕ} (f : ℕ → ℕ) (hn : n ≤ u)
    (h : ∀ y, j ≤ y → f y ≤ w) :
    ∑ y ∈ Ico j n, f y ≤ w * min r (u-j) + ∑ y ∈ Ico (j+r) n, f y := by
  by_cases hj : j ≤ n
  · let b := min (j+r) n
    have hb : j ≤ b := le_min (Nat.le_add_right _ _) hj
    have hc : b ≤ n := min_le_right _ _
    rw [← sum_Ico_consecutive _ hb hc]
    apply Nat.add_le_add
    · calc
        _ ≤ ∑ _ ∈ Ico j b, w := sum_le_sum fun _ hy => h _ (mem_Ico.mp hy).1
        _ = w*(b-j) := by rw [sum_const,Nat.card_Ico,smul_eq_mul,mul_comm]
        _ ≤ _ := Nat.mul_le_mul_left w (by unfold b; omega)
    · by_cases ht : j+r ≤ n
      · simp [b,min_eq_left ht]
      simp [b,min_eq_right (le_of_not_ge ht)]
  · rw [Ico_eq_empty_of_le (by omega : n ≤ j),sum_empty]
    exact Nat.zero_le _

theorem cap_le (a : Page) (hi : i ≤ x) : a.cap x ≤ a.cap i := by
  unfold cap;omega

theorem row_ok (h : a.Matches q) (ha : 0 < a.step) (hi : i ≤ x) (w : List ℕ) (j : ℕ)
    (hr : a.row i j w < reject) :
    (∑ y ∈ Ico j (a.cap x+1), a.least q x y) * min a.di (a.stop-i) ≤ a.row i j w := by
  induction w generalizing j with
  | nil =>
    rw [row] at hr ⊢
    split at hr
    next hh =>
      have hx : a.cap i < j := hh
      rw [Ico_eq_empty_of_le (Nat.succ_le_of_lt ((cap_le a hi).trans_lt hx)),sum_empty,zero_mul]
      exact Nat.zero_le _
    exact False.elim ((lt_irrefl _) hr)
  | cons z zs ih =>
    rw [row] at hr ⊢
    have hh := take_part (r:=a.dj) (a.least q x) (Nat.succ_le_succ (cap_le a hi))
      (fun y hy => least_le h ha hi (j:=j) hy z)
    refine le_trans (Nat.mul_le_mul_right _ hh) ?_
    rw [Nat.add_mul]
    exact Nat.add_le_add (by unfold cap;apply le_of_eq;ring)
      (ih _ ((Nat.le_add_left _ _).trans_lt hr))

end Iris71.Geo.Radial.Quintic.Page
end
end

section
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Page
open Finset
open scoped Classical
variable {a : Page} {q : Tray} {i j k u v : ℕ}
def line (a : Page) (q : Tray) (i : ℕ) := ∑ y ∈ range (a.cap i+1), a.least q i y

theorem line_ok (h : a.Matches q) (ha : 0 < a.step) (w : List ℕ) (i : ℕ)
    (hr : a.row i 0 w < reject) :
    ∑ x ∈ Ico i (min a.stop (i+a.di)), a.line q x ≤ a.row i 0 w := by
  let n := min a.di (a.stop-i)
  have hn : #(Ico i (min a.stop (i+a.di))) = n := by rw [Nat.card_Ico];unfold n;omega
  by_cases h₀ : n = 0
  · rw [card_eq_zero.mp (hn.trans h₀),sum_empty];exact Nat.zero_le _
  apply le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero h₀)
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ _ ∈ Ico i (min a.stop (i+a.di)), a.row i 0 w := by
      apply sum_le_sum
      intro x hx
      have hh := row_ok h ha (mem_Ico.mp hx).1 w 0 hr
      have he : Ico 0 (a.cap x+1) = range (a.cap x+1) := by ext;simp
      rw [he] at hh
      exact hh
    _ = _ := by rw [sum_const,hn,smul_eq_mul,mul_comm]

theorem rows_ok (h : a.Matches q) (ha : 0 < a.step) (w : List (List ℕ)) (i : ℕ)
    (hr : a.rows i w < reject) :
    ∑ x ∈ Ico i (min a.stop (i+a.di*w.length)), a.line q x ≤ a.rows i w := by
  induction w generalizing i with
  | nil =>
    rw [List.length_nil,mul_zero,add_zero,Ico_eq_empty_of_le (min_le_right _ _),sum_empty]
    exact Nat.zero_le _
  | cons w ws ih =>
    rw [rows] at hr ⊢
    have h₁ := line_ok h ha w i ((Nat.le_add_right _ _).trans_lt hr)
    have h₂ := ih (i+a.di) ((Nat.le_add_left _ _).trans_lt hr)
    rw [List.length_cons,Nat.mul_succ,show i+(a.di*ws.length+a.di)=i+a.di+a.di*ws.length by omega]
    by_cases ht : i+a.di ≤ a.stop
    · rw [min_eq_right ht] at h₁
      rw [← sum_Ico_consecutive _ (Nat.le_add_right i a.di) (le_min ht (Nat.le_add_right _ _))]
      exact Nat.add_le_add h₁ h₂
    · rw [min_eq_left (by omega : a.stop ≤ i+a.di+a.di*ws.length)]
      rw [min_eq_left (by omega : a.stop ≤ i+a.di)] at h₁
      exact h₁.trans (Nat.le_add_right _ _)

def Audit (a : Page) (i j v : ℕ) : Prop :=
  i ≤ j ∧ ∀ q, a.Matches q → ∑ x ∈ Ico i j, a.line q x ≤ v

theorem gather (w : List (List ℕ))
    (ht : a.rows i w ≤ v ∧ v < reject ∧ 0 < a.step ∧ i ≤ j ∧ j ≤ a.stop ∧ j ≤ i+a.di*w.length) :
    a.Audit i j v := by
  obtain ⟨h,hv,ha,hij,hj,hk⟩ := ht
  refine ⟨hij,fun q hq => le_trans ?_ ((rows_ok hq ha w i (h.trans_lt hv)).trans h)⟩
  apply sum_le_sum_of_subset
  intro x hx
  simp only [mem_Ico,lt_min_iff] at hx ⊢
  omega

theorem Audit.append (h : a.Audit i j u) (h' : a.Audit j k v) : a.Audit i k (u+v) := by
  refine ⟨h.1.trans h'.1,fun q hq => ?_⟩
  rw [← sum_Ico_consecutive _ h.1 h'.1]
  exact Nat.add_le_add (h.2 q hq) (h'.2 q hq)

end Iris71.Geo.Radial.Quintic.Page
end
end

section
set_option maxHeartbeats 1550000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Page
open Finset
open scoped Classical
variable {a : Page} {q : Tray} {i j k u v I₀ : ℕ}

theorem Audit.afford (h : a.Audit 0 a.stop v) (hv : v < reject)
    (hq : a.Matches q) (hi : I₀ ≤ a.stop) :
    ∃ b : ℕ → ℕ → ℕ → ℕ, sumUnits q I₀ a.length b ≤ v ∧
      ∀ i < I₀, ∀ j ≤ limit q i, ∀ m, a.paysAt q i j m (if m < a.length then b i j m else 0) := by
  have hh : ∑ x ∈ range I₀, a.line q x ≤ v := by
    refine le_trans ?_ (h.2 q hq)
    apply sum_le_sum_of_subset
    intro x hx
    exact mem_Ico.mpr ⟨Nat.zero_le _,(mem_range.mp hx).trans_le hi⟩
  have paid (i : ℕ) (hi : i < I₀) (j : ℕ) (hj : j ≤ limit q i) :
      a.Paid q i j 0 (a.least q i j) := by
    rw [hq.max] at hj
    have hx : a.line q i ≤ ∑ x ∈ range I₀, a.line q x :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
    have hy : a.least q i j ≤ a.line q i :=
      single_le_sum (f:=a.least q i) (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hj))
    exact least_paid (hy.trans_lt (hx.trans_lt (hh.trans_lt hv)))
  unfold Paid at paid
  choose! b hb hc using paid
  refine ⟨b,?_,fun i hi j hj m => hc i hi j hj m (Nat.zero_le _)⟩
  apply le_trans _ hh
  apply sum_le_sum
  intro i hi
  unfold line
  rw [← hq.max]
  exact sum_le_sum fun j hj => hb i (mem_range.mp hi) j (Nat.le_of_lt_succ (mem_range.mp hj))

open Atlas71.Physical.Mixed Atlas71.Physical ProximityPrize.Benchmark
variable {h J S τ c fee : ℕ}
structure Within (a : Page) (q : Tray) (τ c I₀ fee : ℕ) : Prop where
  matchesTray : a.Matches q
  positive : 0 < q.A
  span : 0 < q.B
  char : q.capW < p7000
  budget : q.A+q.a*(q.capW+q.capW/2) ≤ p7000
  low : a.lo ≤ q.b
  high : q.b ≤ a.hi
  bound : I₀ ≤ a.stop
  active : ∀ i < I₀, q.b*i < q.B
  endBox : q.capD < 5*I₀ ∨ q.capW < I₀ ∨ q.A ≤ q.a*I₀ ∨ q.B ≤ q.b*I₀
  steps : 0 < a.c
  motion : 0 < c
  ceiling : τ*a.c ≤ a.τ*c
  cost : p7000*a.M + 2900*p7000*q.b ≤ fee*100000000000000

def totalSix (a : Page) (q : Tray) (τ t c I₀ v : ℕ) :=
  1024^2*(t*driftSix q I₀+τ*a.cut*boxSix q 0 0+c*tailSix q)+6*τ*p7000*v

theorem Audit.receipt (ok : a.Audit 0 a.stop v) (hv : v < reject) (fit : a.Within q τ c I₀ fee)
    (hs : 36*(a.totalSix q τ (2*h) c I₀ v:ℤ) <
      6*1024^2*Atlas71.Physical.Mixed.income S q.capD q.capW J (q.A-1) (q.B-1) h) :
    ∃ b, Receipt q τ (2*h) c S J h a.cut I₀ a.length a.M a.τ a.c a.lo a.hi a.top fee b := by
  obtain ⟨b,hb,hc⟩ := ok.afford hv fit.matchesTray fit.bound
  refine ⟨b,fit.positive,fit.span,fit.char,fit.budget,fit.low,fit.high,fit.active,fit.endBox,
    fit.steps,fit.motion,fit.ceiling,fit.cost,hc,?_⟩
  have hh : spending q τ (2*h) c a.cut p7000 I₀ a.length b ≤ a.totalSix q τ (2*h) c I₀ v :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hh) (by decide)) hs
end Iris71.Geo.Radial.Quintic.Page
end
end

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Page
open Finset
open scoped Classical
variable {a : Page} {q : Tray} {i j k u v : ℕ}
private def letN (n : ℕ) (k : ℕ → ℕ) : ℕ :=
  match n with | 0 => k 0 | m + 1 => k (Nat.add m 1)
private def minN (x y : ℕ) : ℕ :=
  match Nat.ble x y with | true => x | false => y

private theorem letN_eq (n : ℕ) (k : ℕ → ℕ) : letN n k = k n := by
  cases n <;> rfl

private theorem minN_eq (x y : ℕ) : minN x y = min x y := by
  unfold minN
  cases h : Nat.ble x y
  · have hnot : ¬ x ≤ y := fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h
    exact (Nat.min_eq_right (Nat.le_of_not_ge hnot)).symm
  · exact (Nat.min_eq_left (Nat.ble_eq.mp h)).symm

private theorem qg_div (x y : ℕ) : Nat.div x y = x / y := rfl
private theorem qg_mod (x y : ℕ) : Nat.mod x y = x % y := rfl
private theorem cond_eq_ite (b : Bool) (x y : ℕ) :
    cond b x y = if b = true then x else y := by
  cases b <;> rfl
private theorem cond_or_eq (b1 b2 : Bool) (x y : ℕ) :
    cond b1 x (cond b2 x y) = if (b1 || b2) = true then x else y := by
  cases b1 <;> cases b2 <;> rfl
private theorem ite_then_eq {b : Bool} {x y z : ℕ} (h : x = y) :
    (if b = true then x else z) = (if b = true then y else z) := by
  rw [h]

private theorem divUp_le_iff {x y k : ℕ} (hy : 0 < y) : divUp x y ≤ k ↔ x ≤ k * y := by
  unfold divUp
  constructor
  · intro h
    have h1 : x + y - 1 < k * y + y := by
      have := (Nat.div_lt_iff_lt_mul hy).mp (Nat.lt_succ_of_le h)
      rwa [Nat.succ_mul] at this
    have hpos : 1 ≤ x + y := Nat.le_trans hy (Nat.le_add_left y x)
    have h2 : x + y ≤ k * y + y :=
      Nat.le_of_lt_succ (by rw [← Nat.sub_add_cancel hpos]; exact Nat.succ_lt_succ h1)
    exact Nat.le_of_add_le_add_right h2
  · intro h
    have hle : x + y ≤ k * y + y := Nat.add_le_add_right h y
    have hpos : 0 < x + y := Nat.lt_of_lt_of_le hy (Nat.le_add_left y x)
    have h1 : x + y - 1 < (k + 1) * y := by
      rw [Nat.succ_mul]
      exact Nat.lt_of_lt_of_le (Nat.sub_lt hpos (Nat.zero_lt_one)) hle
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hy).mpr h1)

private theorem q_le_680_iff (top D l m : ℕ) (hm : 0 < m) :
    divUp ((9894 + top) * 1000 * D * (1024 ^ 2 - l ^ 2) * 10000) (129 * 2130706433 * m * 1024 ^ 2) ≤ 680 ↔
      (9894 + top) * 78125 * D * (1048576 - l * l) ≤ 1531130415536209920 * m := by
  have hd : 0 < 129 * 2130706433 * m * 1024 ^ 2 :=
    Nat.mul_pos (Nat.mul_pos (Nat.blt_eq.mp rfl) hm) (Nat.blt_eq.mp rfl)
  rw [divUp_le_iff hd]
  have hsq : 1024 ^ 2 - l ^ 2 = 1048576 - l * l := by
    rw [show (1024 : ℕ) ^ 2 = 1048576 from rfl, Nat.pow_two]
  have hlhs : (9894 + top) * 1000 * D * (1024 ^ 2 - l ^ 2) * 10000 =
      ((9894 + top) * 78125 * D * (1048576 - l * l)) * 128 := by
    rw [hsq]
    calc (9894 + top) * 1000 * D * (1048576 - l * l) * 10000
        = (9894 + top) * D * (1048576 - l * l) * (1000 * 10000) := by ac_rfl
      _ = (9894 + top) * D * (1048576 - l * l) * (78125 * 128) := by rw [show (1000 : ℕ) * 10000 = 78125 * 128 from rfl]
      _ = ((9894 + top) * 78125 * D * (1048576 - l * l)) * 128 := by ac_rfl
  have hrhs : 680 * (129 * 2130706433 * m * 1024 ^ 2) =
      (1531130415536209920 * m) * 128 := by
    calc 680 * (129 * 2130706433 * m * 1024 ^ 2)
        = (680 * (129 * 2130706433 * 1024 ^ 2)) * m := by ac_rfl
      _ = (1531130415536209920 * 128) * m := by rw [show (680 : ℕ) * (129 * 2130706433 * 1024 ^ 2) = 1531130415536209920 * 128 from rfl]
      _ = (1531130415536209920 * m) * 128 := by ac_rfl
  rw [hlhs, hrhs]
  exact ⟨fun h => Nat.le_of_mul_le_mul_right h (Nat.blt_eq.mp rfl), fun h => Nat.mul_le_mul_right 128 h⟩

private theorem K_eq_8900_of_q_le_681 {q : ℕ} (hq : q ≤ 681) :
    max 8900 (divUp (10000 * (4000 * 10000 + 4001 * (10000 - q))) ((10000 - q) ^ 2)) = 8900 := by
  apply Nat.max_eq_left
  have hy : 9319 ≤ 10000 - q := by omega
  have hypos : 0 < 10000 - q := Nat.lt_of_lt_of_le (Nat.blt_eq.mp rfl) hy
  have hy2 : 0 < (10000 - q) ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_pos hypos hypos
  rw [divUp_le_iff hy2, Nat.pow_two]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hy
  rw [hk]
  have h1 : 10000 * (4000 * 10000 + 4001 * (9319 + k)) = 772853190000 + 40010000 * k := by
    rw [Nat.mul_add 4001, Nat.mul_add 10000, Nat.mul_add 10000, ← Nat.mul_assoc 10000 4001 k]
    have c1 : 10000 * (4000 * 10000) + 10000 * (4001 * 9319) = 772853190000 := rfl
    have c2 : 10000 * 4001 = 40010000 := rfl
    rw [← Nat.add_assoc, c1, c2]
  have h2 : 8900 * ((9319 + k) * (9319 + k)) =
      772909472900 + 165878200 * k + 8900 * (k * k) := by
    have hs : (9319 + k) * (9319 + k) = 86843761 + 18638 * k + k * k := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have c1 : 9319 * 9319 = 86843761 := rfl
      have c2 : 9319 * k + k * 9319 = 18638 * k := by
        rw [Nat.mul_comm k 9319, ← Nat.add_mul]
      rw [c1, Nat.add_assoc, ← Nat.add_assoc (9319 * k), c2, ← Nat.add_assoc]
    rw [hs, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc 8900 18638 k]
  rw [h1, h2]
  have hk_le : 40010000 * k ≤ 165878200 * k := Nat.mul_le_mul_right k (Nat.ble_eq.mp rfl)
  have hbase : 772853190000 ≤ 772909472900 := Nat.ble_eq.mp rfl
  exact Nat.le_trans (Nat.add_le_add hbase hk_le) (Nat.le_add_right _ _)

private theorem decide_lt_eq_blt (x y : ℕ) : decide (x < y) = Nat.blt x y := by
  cases hb : Nat.blt x y
  · rw [decide_eq_false_iff_not]; intro hlt; have := Nat.blt_eq.mpr hlt; rw [hb] at this; cases this
  · rw [decide_eq_true_eq]; exact Nat.blt_eq.mp hb

private theorem decAnd116 (P Q : Prop) [Decidable P] [Decidable Q] :
    decide (P ∧ Q) = (decide P && decide Q) := by
  by_cases p : P <;> simp [p]

private def short113 (cM DT T1 m l ll : ℕ) : Bool :=
  let cross := Nat.mul DT (Nat.sub 1024 l)
  let edge := Nat.mul T1 m
  let target := Nat.mul (Nat.mul cM m) m
  (Nat.blt 0 l && Nat.blt
    (Nat.add (Nat.mul cross (Nat.add 9785653487206400 (Nat.mul 4403200 (Nat.mul ll l)))) (Nat.mul 3221225472 edge))
    (Nat.add (Nat.mul 1073741824 target) (Nat.mul cross
      (Nat.add (Nat.add (Nat.mul 5583457484800 l) (Nat.mul 2202009600 ll)) (Nat.mul 1200 (Nat.mul ll ll)))))) ||
  (Nat.blt (Nat.add (Nat.mul cross (Nat.add 9113600 (Nat.mul 2000 l))) edge) target ||
    Nat.blt (Nat.add (Nat.mul cross (Nat.add 9113600 (Nat.mul 1127 l))) (Nat.mul 3 edge)) target)

private theorem short113_eq (a : Page) {D T m l : ℕ} (hm : 0 < m)
    (hD : D < 2130706433) (hl : l ≤ 1024)
    (hq : (9894 + a.top) * 78125 * D * (1048576 - l * l) ≤ 1531130415536209920 * m) :
    short113 (a.M*1048576000) (D*T) ((T+1)*1048576000) m l (l*l) = a.stampTest D T m l := by
  have hq' := (q_le_680_iff a.top D l m hm).mpr hq
  have hK := K_eq_8900_of_q_le_681 (hq'.trans (by decide))
  have hqlt : divUp ((9894 + a.top) * 1000 * D * (1024 ^ 2 - l ^ 2) * 10000) (129 * 2130706433 * m * 1024 ^ 2) < 10000 :=
    Nat.lt_of_le_of_lt hq' (by decide)
  unfold stampTest short113
  dsimp only
  rw [hK, decide_eq_true hD, decide_eq_true hl, decide_eq_true hqlt]
  have he : (T+1)*m*1000*1024^2 = (T+1)*1048576000*m := by
    rw [show (1024 : ℕ)^2 = 1048576 from rfl,show (1048576000 : ℕ) = 1000*1048576 from rfl]
    ac_rfl
  have ht : a.M*m*m*1000*1024^2 = a.M*1048576000*m*m := by
    rw [show (1024 : ℕ)^2 = 1048576 from rfl,show (1048576000 : ℕ) = 1000*1048576 from rfl]
    ac_rfl
  have he3 (x : ℕ) : 3*x*1024^3 = 3221225472*x := by ring
  have ht3 (x : ℕ) : x*1024^3 = 1073741824*x := by ring
  have hl3 : 4300*l^3*1024 = 4403200*(l*l*l) := by ring
  have hl4 : 5200*l*1024^3+2100*l^2*1024^2+1200*l^4 =
      5583457484800*l+2202009600*(l*l)+1200*(l*l*(l*l)) := by ring
  rw [he,ht,he3,ht3 (a.M*1048576000*m*m),hl3,hl4]
  simp only [Bool.true_and,Nat.add_eq,Nat.mul_eq,Nat.sub_eq,hq',true_and,
    decAnd116,decide_lt_eq_blt,show (8900:ℕ)*1024 = 9113600 from rfl,
    show (8900:ℕ)*1024^4 = 9785653487206400 from rfl]
  rw [Bool.or_comm]

private def slotConstDT (a : Page) (cM D T cTopD DT T1_1048 T1_sq m l : ℕ) : ℕ :=
  letN (Nat.mul l l) fun ll =>
    cond (cond (Nat.ble l 1024 && Nat.ble (Nat.mul cTopD (Nat.sub 1048576 ll)) (Nat.mul 1531130415536209920 m))
      (short113 cM DT T1_1048 m l ll) (a.stampTest D T m l))
      (cond (Nat.beq l 0) 0 (Nat.add (Nat.mul DT ll) T1_sq))
      reject

private theorem slotConstDT_eq (a : Page) {D T m l : ℕ} (hm : 0 < m) (hD : D < 2130706433) :
    slotConstDT a (a.M * 1048576000) D T ((9894 + a.top) * 78125 * D) (D * T)
      ((T + 1) * 1048576000) ((T + 1) * 1048576) m l =
      if a.stampTest D T m l then (if l = 0 then 0 else D * T * l * l + (T + 1) * 1024 ^ 2) else reject := by
  unfold slotConstDT
  rw [letN_eq]
  simp only [Nat.add_eq,Nat.mul_eq,Nat.sub_eq]
  have hs (x y t : ℕ) (i : ℕ) : cond (Nat.beq i 0) 0 (x*(i*i)+y*t) =
        (if i=0 then 0 else x*i*i+y*t) := by
    rw [Nat.mul_assoc x]
    cases i with
    | zero => rfl
    | succ k => rw [if_neg (Nat.succ_ne_zero _)];rfl
  have hl (x y a b : Bool) (h : x = true → y = true → a = b) :
      cond (x && y) a b = b := by
    cases x <;> cases y <;> first | rfl | exact h rfl rfl
  rw [show (1024:ℕ)^2=1048576 from rfl,hs]
  have ha := hl (Nat.ble l 1024)
      (Nat.ble ((9894+a.top)*78125*D*(1048576-l*l)) (1531130415536209920*m))
      _ _ (fun u v => short113_eq a (T:=T) hm hD (Nat.ble_eq.mp u) (Nat.ble_eq.mp v))
  rw [ha]
  exact cond_eq_ite _ _ _

private def slotFast (a : Page) (cTop cM B lo hi i j x y0 m δ l : ℕ) : ℕ :=
  letN (minN (Nat.add y0 (Nat.sub δ j)) (Nat.add x (Nat.mul 2 δ))) fun g =>
  letN (Nat.add x (Nat.mul 4 g)) fun D =>
  match Nat.blt D 2130706433 with
  | false => reject
  | true =>
    letN (Nat.sub (Nat.add B (Nat.mul hi (Nat.sub g i))) (Nat.mul lo (Nat.sub i g))) fun T =>
    letN (Nat.mul cTop D) fun cTopD =>
    letN (Nat.mul D T) fun DT =>
    letN (Nat.mul 1048576000 (Nat.add T 1)) fun T1_1048 =>
    letN (Nat.mul 1048576 (Nat.add T 1)) fun T1_sq =>
    slotConstDT a cM D T cTopD DT T1_1048 T1_sq m l

private theorem slotFast_eq (a : Page) (i j m δ l : ℕ) :
    slotFast a ((9894 + a.top) * 78125) (a.M * 1048576000) a.B a.lo a.hi i j
      (a.D - 5 * i - j) (a.W - i - 2 * j) (a.cut + m + 1) δ l = a.slot i j m δ l := by
  unfold slotFast slot
  dsimp only
  rw [letN_eq, letN_eq, minN_eq]
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
  let g := min (a.W - i - 2 * j + (δ - j)) (a.D - 5 * i - j + 2 * δ)
  let D := a.D - 5 * i - j + 4 * g
  cases hD : Nat.blt D 2130706433
  · have hnot : ¬ D < 2130706433 := fun h => by rw [Nat.blt_eq.mpr h] at hD; cases hD
    have hst : a.stampTest D (a.B + a.hi * (g - i) - a.lo * (i - g)) (a.cut + m + 1) l = false := by
      unfold stampTest; dsimp only; rw [decide_eq_false hnot]; simp only [Bool.false_and]
    rw [hst]; rfl
  · have hD' : D < 2130706433 := Nat.blt_eq.mp hD
    rw [letN_eq, letN_eq, letN_eq, letN_eq, letN_eq]
    simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, Nat.mul_comm 1048576000, Nat.mul_comm 1048576]
    exact slotConstDT_eq a (Nat.succ_pos _) hD'

private def stepNext (l rest prior : ℕ) : ℕ × ℕ :=
  match Nat.beq rest 1 with
  | true => (1, 0)
  | false =>
    let u := Nat.mod rest 8
    let rest' := Nat.div rest 8
    match Nat.beq u 7 with
    | true => (Nat.mod rest' 2048, Nat.div rest' 2048)
    | false =>
      let nl := match Nat.beq u 6 with
        | true => 0
        | false => Nat.sub (Nat.sub (Nat.add (Nat.mul 2 l) 1) prior) u
      match Nat.blt nl 2048 with
      | true => (nl, rest')
      | false => (Nat.mod nl 2048, Nat.add rest' (Nat.div nl 2048))

private theorem stepNext_eq {l rest prior : ℕ} (hl : l < 2048) :
    let p := stepNext l rest prior
    p.1 < 2048 ∧ p.2 * 2048 + p.1 = advance (rest * 2048 + l) prior := by
  have hzdiv : (rest * 2048 + l) / 2048 = rest := by omega
  have hzmod : (rest * 2048 + l) % 2048 = l := by omega
  unfold stepNext advance
  dsimp only
  rw [hzdiv, hzmod]
  cases hr1 : Nat.beq rest 1
  · have hne1 : rest ≠ 1 := fun h => by rw [h] at hr1; cases hr1
    rw [if_neg hne1]
    simp only [qg_mod, qg_div]
    cases hu7 : Nat.beq (rest % 8) 7
    · have hne7 : rest % 8 ≠ 7 := fun h => by rw [h] at hu7; cases hu7
      rw [if_neg hne7]
      dsimp only
      cases hu6 : Nat.beq (rest % 8) 6
      · have hne6 : rest % 8 ≠ 6 := fun h => by rw [h] at hu6; cases hu6
        rw [if_neg hne6]
        dsimp only
        simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
        let nl := 2 * l + 1 - prior - rest % 8
        cases hlt : Nat.blt nl 2048
        · dsimp only
          refine ⟨Nat.mod_lt _ (by decide), ?_⟩
          rw [Nat.add_mul, Nat.add_assoc, Nat.mul_comm (nl / 2048) 2048, Nat.div_add_mod]
        · have hlt' : nl < 2048 := Nat.blt_eq.mp hlt
          dsimp only; exact ⟨hlt', rfl⟩
      · have heq6 : rest % 8 = 6 := Nat.beq_eq.mp hu6
        rw [if_pos heq6]
        dsimp only
        rw [show Nat.blt 0 2048 = true from rfl]
        dsimp only
        exact ⟨by decide, by rw [Nat.add_zero]⟩
    · have heq7 : rest % 8 = 7 := Nat.beq_eq.mp hu7
      rw [if_pos heq7]
      dsimp only
      refine ⟨Nat.mod_lt _ (by decide), ?_⟩
      rw [Nat.mul_comm ((rest / 8) / 2048) 2048, Nat.div_add_mod]
  · have heq1 : rest = 1 := Nat.beq_eq.mp hr1
    rw [if_pos heq1]
    dsimp only
    exact ⟨by decide, rfl⟩

private def scanConst (a : Page) (cM step D T cTopD DT T1_1048 T1_sq : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _, acc => Nat.add (Nat.mul step acc) reject
  | n + 1, m1, l, rest, prior, acc =>
    match rest with
    | 0 =>
      match Nat.beq l 1 with
      | true =>
        letN (slotConstDT a cM D T cTopD DT T1_1048 T1_sq m1 0) fun s =>
        Nat.add (Nat.mul step acc) s
      | false =>
        letN (slotConstDT a cM D T cTopD DT T1_1048 T1_sq m1 l) fun s =>
        let nl := Nat.sub (Nat.add (Nat.mul 2 l) 1) prior
        match Nat.blt nl 2048 with
        | true => scanConst a cM step D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) nl 0 l (Nat.add acc s)
        | false => scanConst a cM step D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) (Nat.mod nl 2048) (Nat.div nl 2048) l (Nat.add acc s)
    | r' + 1 =>
      let rest := r' + 1
      letN (slotConstDT a cM D T cTopD DT T1_1048 T1_sq m1 l) fun s =>
      match Nat.beq rest 1 with
      | true =>
        scanConst a cM step D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) 1 0 l (Nat.add acc s)
      | false =>
        letN (Nat.mod rest 8) fun u =>
        letN (Nat.div rest 8) fun rest' =>
        match Nat.beq u 7 with
        | true =>
          letN (Nat.mod rest' 2048) fun nl =>
          letN (Nat.div rest' 2048) fun nr =>
          scanConst a cM step D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) nl nr l (Nat.add acc s)
        | false =>
          let nl := match Nat.beq u 6 with | true => 0 | false => Nat.sub (Nat.sub (Nat.add (Nat.mul 2 l) 1) prior) u
          match Nat.blt nl 2048 with
          | true => scanConst a cM step D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) nl rest' l (Nat.add acc s)
          | false => scanConst a cM step D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) (Nat.mod nl 2048) (Nat.add rest' (Nat.div nl 2048)) l (Nat.add acc s)

def scanD850 (a : Page) (i j rad : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,_ => reject
  | n+1,m,z,prior =>
    if z = 1 then slot a i j m rad 0
    else
      let δ := min rad ((a.τ*(m+a.step)-1)/a.c)
      a.step*slot a i j m δ (z%2048) + scanD850 a i j rad n (m+a.step) (advance z prior) (z%2048)

theorem scanD850_basic (a : Page) (i j n m z l : ℕ) :
    a.scanD850 i j (min (a.D-5*i) ((a.W-i)/2)-j) n m z l = a.scan i j n m z l := by
  induction n generalizing m z l with
  | zero => rfl
  | succ n ih =>
    rw [scanD850,scan]
    dsimp only
    rw [ih]

private theorem scanConst_eq (a : Page) (hc : 0 < a.c) (rad : ℕ) (i j : ℕ)
    (n m l rest prior acc : ℕ) (hl : l < 2048)
    (hcap : (rad) * a.c < a.τ * (m + a.step))
    (hD : let cap := rad
          let x := a.D - 5 * i - j
          let y0 := a.W - i - 2 * j
          let g := min (y0 + (cap - j)) (x + 2 * cap)
          x + 4 * g < 2130706433) :
    let cap := rad
    let x := a.D - 5 * i - j
    let y0 := a.W - i - 2 * j
    let g := min (y0 + (cap - j)) (x + 2 * cap)
    let D := x + 4 * g
    let T := a.B + a.hi * (g - i) - a.lo * (i - g)
    scanConst a (a.M * 1048576000) a.step D T ((9894 + a.top) * 78125 * D) (D * T)
      ((T + 1) * 1048576000) ((T + 1) * 1048576) n (a.cut + m + 1) l rest prior acc =
      a.step * acc + a.scanD850 i j rad n m (rest * 2048 + l) prior := by
  induction n generalizing m l rest prior acc with
  | zero =>
    dsimp only [scanConst, scanD850]
    simp only [Nat.add_eq, Nat.mul_eq]
  | succ n ih =>
    dsimp only
    let cap := rad
    let x := a.D - 5 * i - j
    let y0 := a.W - i - 2 * j
    let g := min (y0 + (cap - j)) (x + 2 * cap)
    let D := x + 4 * g
    let T := a.B + a.hi * (g - i) - a.lo * (i - g)
    have hδ : min cap ((a.τ * (m + a.step) - 1) / a.c) = cap := by
      apply Nat.min_eq_left
      exact (Nat.le_div_iff_mul_le hc).mpr (Nat.le_sub_one_of_lt hcap)
    have hcap_next : cap * a.c < a.τ * (m + a.step + a.step) :=
      Nat.lt_of_lt_of_le hcap (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
    have hm_next : Nat.add (a.cut + m + 1) a.step = a.cut + (m + a.step) + 1 := by
      simp only [Nat.add_eq]; omega
    have hslot (ll : ℕ) :
        slotConstDT a (a.M * 1048576000) D T ((9894 + a.top) * 78125 * D) (D * T)
          ((T + 1) * 1048576000) ((T + 1) * 1048576) (a.cut + m + 1) ll =
        a.slot i j m cap ll := by
      rw [slotConstDT_eq a (Nat.succ_pos _) hD]; rfl
    cases rest with
    | zero =>
      rw [scanConst, scanD850]
      dsimp only
      cases hl1 : Nat.beq l 1
      · have hne1 : l ≠ 1 := fun h => by rw [h] at hl1; cases hl1
        have hz1 : 0 * 2048 + l ≠ 1 := by omega
        have hzmod : (0 * 2048 + l) % 2048 = l := by omega
        rw [if_neg hz1, hδ, hzmod]
        dsimp only
        rw [letN_eq, hslot, hm_next]
        have hadv : advance (0 * 2048 + l) prior =
            (match Nat.blt (2 * l + 1 - prior) 2048 with
             | true => 0 * 2048 + (2 * l + 1 - prior)
             | false => ((2 * l + 1 - prior) / 2048) * 2048 + (2 * l + 1 - prior) % 2048) := by
          unfold advance
          have h0 : (0 * 2048 + l) / 2048 = 0 := by omega
          rw [h0, hzmod]
          dsimp only
          simp only [show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) % 8 ≠ 7 by decide,
            show (0 : ℕ) % 8 ≠ 6 by decide, if_false, Nat.zero_div, Nat.zero_mod,
            Nat.zero_mul, Nat.zero_add, Nat.sub_zero]
          cases Nat.blt (2 * l + 1 - prior) 2048
          · dsimp only; rw [Nat.mul_comm _ 2048, Nat.div_add_mod]
          · rfl
        simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, qg_mod, qg_div]
        cases hlt : Nat.blt (2 * l + 1 - prior) 2048
        · dsimp only
          rw [ih (m + a.step) _ _ l _ (Nat.mod_lt _ (by decide)) hcap_next]
          rw [hadv, hlt]; dsimp only; rw [Nat.mul_add, Nat.add_assoc]
        · dsimp only
          rw [ih (m + a.step) _ _ l _ (Nat.blt_eq.mp hlt) hcap_next]
          rw [hadv, hlt]; dsimp only; rw [Nat.mul_add, Nat.add_assoc]
      · have heq1 : l = 1 := Nat.beq_eq.mp hl1
        have hz1 : 0 * 2048 + l = 1 := by omega
        rw [if_pos hz1]
        dsimp only
        rw [letN_eq, hslot]
        simp only [Nat.add_eq, Nat.mul_eq]
        rfl
    | succ r' =>
      have hz1 : (r' + 1) * 2048 + l ≠ 1 := by omega
      have hzmod : ((r' + 1) * 2048 + l) % 2048 = l := by omega
      rw [scanConst, scanD850]
      dsimp only
      rw [if_neg hz1, hδ, hzmod, letN_eq, hslot, hm_next]
      have hst := stepNext_eq (l := l) (rest := r' + 1) (prior := prior) hl
      unfold stepNext at hst
      dsimp only at hst
      cases hr1 : Nat.beq (r' + 1) 1
      · rw [hr1] at hst; dsimp only at hst
        dsimp only; rw [letN_eq, letN_eq]
        cases hu7 : Nat.beq (Nat.mod (r' + 1) 8) 7
        · rw [hu7] at hst; dsimp only at hst
          dsimp only
          cases hu6 : Nat.beq (Nat.mod (r' + 1) 8) 6
          · rw [hu6] at hst; dsimp only at hst
            dsimp only
            cases hlt : Nat.blt (Nat.sub (Nat.sub (Nat.add (Nat.mul 2 l) 1) prior) (Nat.mod (r' + 1) 8)) 2048
            · rw [hlt] at hst; dsimp only at hst
              dsimp only; rw [ih (m + a.step) _ _ l _ hst.1 hcap_next, hst.2]; simp only [Nat.add_eq]; rw [Nat.mul_add, Nat.add_assoc]
            · rw [hlt] at hst; dsimp only at hst
              dsimp only; rw [ih (m + a.step) _ _ l _ hst.1 hcap_next, hst.2]; simp only [Nat.add_eq]; rw [Nat.mul_add, Nat.add_assoc]
          · rw [hu6] at hst; dsimp only at hst
            dsimp only
            rw [show Nat.blt 0 2048 = true from rfl] at hst ⊢; dsimp only at hst ⊢
            rw [ih (m + a.step) _ _ l _ hst.1 hcap_next, hst.2]; simp only [Nat.add_eq]; rw [Nat.mul_add, Nat.add_assoc]
        · rw [hu7] at hst; dsimp only at hst
          dsimp only; rw [letN_eq, letN_eq]
          rw [ih (m + a.step) _ _ l _ hst.1 hcap_next, hst.2]; simp only [Nat.add_eq]; rw [Nat.mul_add, Nat.add_assoc]
      · rw [hr1] at hst; dsimp only at hst
        dsimp only
        rw [ih (m + a.step) _ _ l _ hst.1 hcap_next, hst.2]; simp only [Nat.add_eq]; rw [Nat.mul_add, Nat.add_assoc]

private def scanLoop (a : Page) (cTop cM B lo hi c step i j x y0 cap capC tStep : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _, _, acc => Nat.add (Nat.mul step acc) reject
  | n + 1, m1, tm, l, rest, prior, acc =>
    match Nat.blt capC tm with
    | true =>
      letN (minN (Nat.add y0 (Nat.sub cap j)) (Nat.add x (Nat.mul 2 cap))) fun g =>
      letN (Nat.add x (Nat.mul 4 g)) fun D =>
      match Nat.blt D 2130706433 with
      | true =>
        letN (Nat.sub (Nat.add B (Nat.mul hi (Nat.sub g i))) (Nat.mul lo (Nat.sub i g))) fun T =>
        letN (Nat.mul cTop D) fun cTopD =>
        letN (Nat.mul D T) fun DT =>
        letN (Nat.mul 1048576000 (Nat.add T 1)) fun T1_1048 =>
        letN (Nat.mul 1048576 (Nat.add T 1)) fun T1_sq =>
        scanConst a cM step D T cTopD DT T1_1048 T1_sq (Nat.add n 1) m1 l rest prior acc
      | false =>
        Nat.add (Nat.mul step acc) (a.scanD850 i j cap (Nat.add n 1) (Nat.sub (Nat.sub m1 a.cut) 1) (Nat.add (Nat.mul 2048 rest) l) prior)
    | false =>
      match rest with
      | 0 =>
        match Nat.beq l 1 with
        | true =>
          letN (slotFast a cTop cM B lo hi i j x y0 m1 cap 0) fun s =>
          Nat.add (Nat.mul step acc) s
        | false =>
          letN (Nat.div (Nat.sub tm 1) c) fun δ =>
          letN (slotFast a cTop cM B lo hi i j x y0 m1 δ l) fun s =>
          let nl := Nat.sub (Nat.add (Nat.mul 2 l) 1) prior
          match Nat.blt nl 2048 with
          | true => scanLoop a cTop cM B lo hi c step i j x y0 cap capC tStep n (Nat.add m1 step) (Nat.add tm tStep) nl 0 l (Nat.add acc s)
          | false => scanLoop a cTop cM B lo hi c step i j x y0 cap capC tStep n (Nat.add m1 step) (Nat.add tm tStep) (Nat.mod nl 2048) (Nat.div nl 2048) l (Nat.add acc s)
      | r' + 1 =>
        let rest := r' + 1
        letN (Nat.div (Nat.sub tm 1) c) fun δ =>
        letN (slotFast a cTop cM B lo hi i j x y0 m1 δ l) fun s =>
        match Nat.beq rest 1 with
        | true =>
          scanLoop a cTop cM B lo hi c step i j x y0 cap capC tStep n (Nat.add m1 step) (Nat.add tm tStep) 1 0 l (Nat.add acc s)
        | false =>
          letN (Nat.mod rest 8) fun u =>
          letN (Nat.div rest 8) fun rest' =>
          match Nat.beq u 7 with
          | true =>
            letN (Nat.mod rest' 2048) fun nl =>
            letN (Nat.div rest' 2048) fun nr =>
            scanLoop a cTop cM B lo hi c step i j x y0 cap capC tStep n (Nat.add m1 step) (Nat.add tm tStep) nl nr l (Nat.add acc s)
          | false =>
            let nl := match Nat.beq u 6 with | true => 0 | false => Nat.sub (Nat.sub (Nat.add (Nat.mul 2 l) 1) prior) u
            match Nat.blt nl 2048 with
            | true => scanLoop a cTop cM B lo hi c step i j x y0 cap capC tStep n (Nat.add m1 step) (Nat.add tm tStep) nl rest' l (Nat.add acc s)
            | false => scanLoop a cTop cM B lo hi c step i j x y0 cap capC tStep n (Nat.add m1 step) (Nat.add tm tStep) (Nat.mod nl 2048) (Nat.add rest' (Nat.div nl 2048)) l (Nat.add acc s)

private theorem scanLoop_eq (a : Page) (hc : 0 < a.c) (rad : ℕ) (i j : ℕ)
    (n m l rest prior acc : ℕ) (hl : l < 2048) :
    let cap := rad
    scanLoop a ((9894 + a.top) * 78125) (a.M * 1048576000) a.B a.lo a.hi a.c a.step
      i j (a.D - 5 * i - j) (a.W - i - 2 * j) cap (cap * a.c) (a.τ * a.step)
      n (a.cut + m + 1) (a.τ * (m + a.step)) l rest prior acc =
      a.step * acc + a.scanD850 i j rad n m (rest * 2048 + l) prior := by
  induction n generalizing m l rest prior acc with
  | zero =>
    dsimp only [scanLoop, scanD850]
    simp only [Nat.add_eq, Nat.mul_eq]
  | succ n ih =>
    dsimp only
    let cap := rad
    rw [scanLoop.eq_def]
    dsimp only
    cases hblt : Nat.blt (cap * a.c) (a.τ * (m + a.step))
    · have hle : a.τ * (m + a.step) ≤ cap * a.c :=
        Nat.le_of_not_lt fun h => by rw [Nat.blt_eq.mpr h] at hblt; cases hblt
      have hδ : min cap ((a.τ * (m + a.step) - 1) / a.c) = (a.τ * (m + a.step) - 1) / a.c := by
        apply Nat.min_eq_right
        exact Nat.div_le_of_le_mul (Nat.le_trans (Nat.sub_le _ _) (Nat.mul_comm cap a.c ▸ hle))
      have hm_next : Nat.add (a.cut + m + 1) a.step = a.cut + (m + a.step) + 1 := by
        simp only [Nat.add_eq]; omega
      have htm_next : Nat.add (a.τ * (m + a.step)) (a.τ * a.step) = a.τ * (m + a.step + a.step) := by
        simp only [Nat.add_eq, Nat.mul_add]
      dsimp only
      cases rest with
      | zero =>
        rw [scanD850]
        dsimp only
        cases hl1 : Nat.beq l 1
        · dsimp only
          have hne1 : l ≠ 1 := fun h => by rw [h] at hl1; cases hl1
          have hz1 : 0 * 2048 + l ≠ 1 := by omega
          have hzmod : (0 * 2048 + l) % 2048 = l := by omega
          rw [if_neg hz1, hδ, hzmod, letN_eq, letN_eq, slotFast_eq, hm_next, htm_next]
          have hadv : advance (0 * 2048 + l) prior =
              (match Nat.blt (2 * l + 1 - prior) 2048 with
               | true => 0 * 2048 + (2 * l + 1 - prior)
               | false => ((2 * l + 1 - prior) / 2048) * 2048 + (2 * l + 1 - prior) % 2048) := by
            unfold advance
            have h0 : (0 * 2048 + l) / 2048 = 0 := by omega
            rw [h0, hzmod]; dsimp only
            simp only [show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) % 8 ≠ 7 by decide,
              show (0 : ℕ) % 8 ≠ 6 by decide, if_false, Nat.zero_div, Nat.zero_mod,
              Nat.zero_mul, Nat.zero_add, Nat.sub_zero]
            cases Nat.blt (2 * l + 1 - prior) 2048
            · dsimp only; rw [Nat.mul_comm _ 2048, Nat.div_add_mod]
            · rfl
          simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, qg_mod, qg_div]
          cases hlt : Nat.blt (2 * l + 1 - prior) 2048
          · dsimp only; rw [ih (m + a.step) _ _ l _ (Nat.mod_lt _ (by decide)), hadv, hlt]; dsimp only; rw [Nat.mul_add, Nat.add_assoc]
          · dsimp only; rw [ih (m + a.step) _ _ l _ (Nat.blt_eq.mp hlt), hadv, hlt]; dsimp only; rw [Nat.mul_add, Nat.add_assoc]
        · dsimp only
          have heq1 : l = 1 := Nat.beq_eq.mp hl1
          have hz1 : 0 * 2048 + l = 1 := by omega
          rw [if_pos hz1, letN_eq, slotFast_eq]
          simp only [Nat.add_eq, Nat.mul_eq]
      | succ r' =>
        have hz1 : (r' + 1) * 2048 + l ≠ 1 := by omega
        have hzmod : ((r' + 1) * 2048 + l) % 2048 = l := by omega
        rw [scanD850]
        dsimp only
        rw [if_neg hz1, hδ, hzmod, letN_eq, letN_eq, slotFast_eq, hm_next, htm_next]
        have hst := stepNext_eq (l := l) (rest := r' + 1) (prior := prior) hl
        unfold stepNext at hst
        dsimp only at hst
        cases hr1 : Nat.beq (r' + 1) 1
        · rw [hr1] at hst; dsimp only at hst
          dsimp only; rw [letN_eq, letN_eq]
          cases hu7 : Nat.beq (Nat.mod (r' + 1) 8) 7
          · rw [hu7] at hst; dsimp only at hst
            dsimp only
            cases hu6 : Nat.beq (Nat.mod (r' + 1) 8) 6
            · rw [hu6] at hst; dsimp only at hst
              dsimp only
              cases hlt : Nat.blt (Nat.sub (Nat.sub (Nat.add (Nat.mul 2 l) 1) prior) (Nat.mod (r' + 1) 8)) 2048
              · rw [hlt] at hst; dsimp only at hst
                dsimp only; rw [ih (m + a.step) _ _ l _ hst.1, hst.2]; simp only [Nat.add_eq, Nat.sub_eq, qg_div]; rw [Nat.mul_add, Nat.add_assoc]
              · rw [hlt] at hst; dsimp only at hst
                dsimp only; rw [ih (m + a.step) _ _ l _ hst.1, hst.2]; simp only [Nat.add_eq, Nat.sub_eq, qg_div]; rw [Nat.mul_add, Nat.add_assoc]
            · rw [hu6] at hst; dsimp only at hst
              dsimp only
              rw [show Nat.blt 0 2048 = true from rfl] at hst ⊢; dsimp only at hst ⊢
              rw [ih (m + a.step) _ _ l _ hst.1, hst.2]; simp only [Nat.add_eq, Nat.sub_eq, qg_div]; rw [Nat.mul_add, Nat.add_assoc]
          · rw [hu7] at hst; dsimp only at hst
            dsimp only; rw [letN_eq, letN_eq]
            rw [ih (m + a.step) _ _ l _ hst.1, hst.2]; simp only [Nat.add_eq, Nat.sub_eq, qg_div]; rw [Nat.mul_add, Nat.add_assoc]
        · rw [hr1] at hst; dsimp only at hst
          dsimp only
          rw [ih (m + a.step) _ _ l _ hst.1, hst.2]; simp only [Nat.add_eq, Nat.sub_eq, qg_div]; rw [Nat.mul_add, Nat.add_assoc]
    · have hcap' : cap * a.c < a.τ * (m + a.step) := Nat.blt_eq.mp hblt
      dsimp only
      rw [letN_eq, letN_eq, minN_eq]
      simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
      cases hD : Nat.blt (a.D - 5 * i - j + 4 * min (a.W - i - 2 * j + (cap - j)) (a.D - 5 * i - j + 2 * cap)) 2130706433
      · dsimp only
        have hm0 : a.cut + m + 1 - a.cut - 1 = m := by omega
        rw [hm0, Nat.mul_comm 2048 rest]
      · have hD' := Nat.blt_eq.mp hD
        dsimp only
        rw [letN_eq, letN_eq, letN_eq, letN_eq, letN_eq]
        simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, Nat.mul_comm 1048576000, Nat.mul_comm 1048576]
        exact scanConst_eq a hc rad i j (n + 1) m l rest prior acc hl hcap' hD'

private def scanFlat20 (a : Page) (last : ℕ → ℕ) (cM step D T cTopD DT T1_1048 T1_sq : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _, acc => Nat.add (Nat.mul step acc) reject
  | n + 1, m1, l, rest, prior, acc =>
    match rest with
    | 0 =>
      match Nat.beq l 1 with
      | true =>
        letN (last m1) fun s =>
        Nat.add (Nat.mul step acc) s
      | false =>
        letN (slotConstDT a cM D T cTopD DT T1_1048 T1_sq m1 l) fun s =>
        let nl := Nat.sub (Nat.add (Nat.mul 2 l) 1) prior
        match Nat.blt nl 2048 with
        | true => scanFlat20 a last cM step D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) nl 0 l (Nat.add acc s)
        | false => scanFlat20 a last cM step D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) (Nat.mod nl 2048) (Nat.div nl 2048) l (Nat.add acc s)
    | r' + 1 =>
      let rest := r' + 1
      letN (slotConstDT a cM D T cTopD DT T1_1048 T1_sq m1 l) fun s =>
      match Nat.beq rest 1 with
      | true =>
        scanFlat20 a last cM step D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) 1 0 l (Nat.add acc s)
      | false =>
        letN (Nat.mod rest 8) fun u =>
        letN (Nat.div rest 8) fun rest' =>
        match Nat.beq u 7 with
        | true =>
          letN (Nat.mod rest' 2048) fun nl =>
          letN (Nat.div rest' 2048) fun nr =>
          scanFlat20 a last cM step D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) nl nr l (Nat.add acc s)
        | false =>
          let nl := match Nat.beq u 6 with | true => 0 | false => Nat.sub (Nat.sub (Nat.add (Nat.mul 2 l) 1) prior) u
          match Nat.blt nl 2048 with
          | true => scanFlat20 a last cM step D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) nl rest' l (Nat.add acc s)
          | false => scanFlat20 a last cM step D T cTopD DT T1_1048 T1_sq n (Nat.add m1 step) (Nat.mod nl 2048) (Nat.add rest' (Nat.div nl 2048)) l (Nat.add acc s)

private theorem scanFlat20_eq (a : Page) (hc : 0 < a.c) (rad : ℕ) (i j : ℕ)
    (n m l rest prior acc : ℕ) (hl : l < 2048)
    (hx : a.W-i-2*j ≤ a.D-5*i-j)
    (good : rad ≤ j ∨ a.τ*(144*a.step) ≤ (j+1)*a.c)
    (hd : a.D-5*i-j + 4*(a.W-i-2*j) < 2130706433)
    (hcap : m+n*a.step ≤ 144*a.step) :
    let cap := rad
    let x := a.D - 5 * i - j
    let y0 := a.W - i - 2 * j
    let g := y0
    let D := x + 4 * g
    let T := a.B + a.hi * (g - i) - a.lo * (i - g)
    scanFlat20 a (fun mm => slotFast a ((9894+a.top)*78125) (a.M*1048576000) a.B a.lo a.hi i j x y0 mm cap 0) (a.M * 1048576000) a.step D T ((9894 + a.top) * 78125 * D) (D * T)
      ((T + 1) * 1048576000) ((T + 1) * 1048576) n (a.cut + m + 1) l rest prior acc =
      a.step * acc + a.scanD850 i j rad n m (rest * 2048 + l) prior := by
  induction n generalizing m l rest prior acc with
  | zero =>
    dsimp only [scanFlat20, scanD850]
    simp only [Nat.add_eq, Nat.mul_eq]
  | succ n ih =>
    dsimp only
    let cap := rad
    let x := a.D - 5 * i - j
    let y0 := a.W - i - 2 * j
    let g := y0
    let D := x + 4 * g
    let T := a.B + a.hi * (g - i) - a.lo * (i - g)
    rw [Nat.succ_mul] at hcap
    have hcap_next : m + a.step + n*a.step ≤ 144*a.step := by omega
    have hδ : min cap ((a.τ*(m+a.step)-1)/a.c) ≤ j := by
      rcases good with hc'|hh
      · exact (min_le_left ..).trans hc'
      apply (min_le_right ..).trans
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul hc).mpr
      have h1 := (Nat.mul_le_mul_left a.τ (show m+a.step ≤ 144*a.step by omega)).trans hh
      change a.τ*(m+a.step)-1 < (j+1)*a.c
      have h2 : 0 < (j+1)*a.c := Nat.mul_pos (Nat.succ_pos j) hc
      omega
    have hm_next : Nat.add (a.cut + m + 1) a.step = a.cut + (m + a.step) + 1 := by
      simp only [Nat.add_eq]; omega
    have hslot (ll : ℕ) :
        slotConstDT a (a.M * 1048576000) D T ((9894 + a.top) * 78125 * D) (D * T)
          ((T + 1) * 1048576000) ((T + 1) * 1048576) (a.cut + m + 1) ll =
        a.slot i j m (min cap ((a.τ*(m+a.step)-1)/a.c)) ll := by
      rw [slotConstDT_eq a (Nat.succ_pos _) hd]
      have hfix : min (y0+(min cap ((a.τ*(m+a.step)-1)/a.c)-j))
          (x+2*min cap ((a.τ*(m+a.step)-1)/a.c)) = y0 := by
        have : y0 ≤ x := hx
        omega
      unfold slot
      dsimp only
      rw [hfix]
    cases rest with
    | zero =>
      rw [scanFlat20, scanD850]
      dsimp only
      cases hl1 : Nat.beq l 1
      · have hne1 : l ≠ 1 := fun h => by rw [h] at hl1; cases hl1
        have hz1 : 0 * 2048 + l ≠ 1 := by omega
        have hzmod : (0 * 2048 + l) % 2048 = l := by omega
        rw [if_neg hz1, hzmod]
        dsimp only
        rw [letN_eq, hslot, hm_next]
        have hadv : advance (0 * 2048 + l) prior =
            (match Nat.blt (2 * l + 1 - prior) 2048 with
             | true => 0 * 2048 + (2 * l + 1 - prior)
             | false => ((2 * l + 1 - prior) / 2048) * 2048 + (2 * l + 1 - prior) % 2048) := by
          unfold advance
          have h0 : (0 * 2048 + l) / 2048 = 0 := by omega
          rw [h0, hzmod]
          dsimp only
          simp only [show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) % 8 ≠ 7 by decide,
            show (0 : ℕ) % 8 ≠ 6 by decide, if_false, Nat.zero_div, Nat.zero_mod,
            Nat.zero_mul, Nat.zero_add, Nat.sub_zero]
          cases Nat.blt (2 * l + 1 - prior) 2048
          · dsimp only; rw [Nat.mul_comm _ 2048, Nat.div_add_mod]
          · rfl
        simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq, qg_mod, qg_div]
        cases hlt : Nat.blt (2 * l + 1 - prior) 2048
        · dsimp only
          rw [ih (m + a.step) _ _ l _ (Nat.mod_lt _ (by decide)) hcap_next]
          rw [hadv, hlt]; dsimp only; rw [Nat.mul_add, Nat.add_assoc]
        · dsimp only
          rw [ih (m + a.step) _ _ l _ (Nat.blt_eq.mp hlt) hcap_next]
          rw [hadv, hlt]; dsimp only; rw [Nat.mul_add, Nat.add_assoc]
      · have heq1 : l = 1 := Nat.beq_eq.mp hl1
        have hz1 : 0 * 2048 + l = 1 := by omega
        rw [if_pos hz1]
        dsimp only
        rw [letN_eq, slotFast_eq]
        simp only [Nat.add_eq, Nat.mul_eq]
    | succ r' =>
      have hz1 : (r' + 1) * 2048 + l ≠ 1 := by omega
      have hzmod : ((r' + 1) * 2048 + l) % 2048 = l := by omega
      rw [scanFlat20, scanD850]
      dsimp only
      rw [if_neg hz1, hzmod, letN_eq, hslot, hm_next]
      have hst := stepNext_eq (l := l) (rest := r' + 1) (prior := prior) hl
      unfold stepNext at hst
      dsimp only at hst
      cases hr1 : Nat.beq (r' + 1) 1
      · rw [hr1] at hst; dsimp only at hst
        dsimp only; rw [letN_eq, letN_eq]
        cases hu7 : Nat.beq (Nat.mod (r' + 1) 8) 7
        · rw [hu7] at hst; dsimp only at hst
          dsimp only
          cases hu6 : Nat.beq (Nat.mod (r' + 1) 8) 6
          · rw [hu6] at hst; dsimp only at hst
            dsimp only
            cases hlt : Nat.blt (Nat.sub (Nat.sub (Nat.add (Nat.mul 2 l) 1) prior) (Nat.mod (r' + 1) 8)) 2048
            · rw [hlt] at hst; dsimp only at hst
              dsimp only; rw [ih (m + a.step) _ _ l _ hst.1 hcap_next, hst.2]; simp only [Nat.add_eq]; rw [Nat.mul_add, Nat.add_assoc]
            · rw [hlt] at hst; dsimp only at hst
              dsimp only; rw [ih (m + a.step) _ _ l _ hst.1 hcap_next, hst.2]; simp only [Nat.add_eq]; rw [Nat.mul_add, Nat.add_assoc]
          · rw [hu6] at hst; dsimp only at hst
            dsimp only
            rw [show Nat.blt 0 2048 = true from rfl] at hst ⊢; dsimp only at hst ⊢
            rw [ih (m + a.step) _ _ l _ hst.1 hcap_next, hst.2]; simp only [Nat.add_eq]; rw [Nat.mul_add, Nat.add_assoc]
        · rw [hu7] at hst; dsimp only at hst
          dsimp only; rw [letN_eq, letN_eq]
          rw [ih (m + a.step) _ _ l _ hst.1 hcap_next, hst.2]; simp only [Nat.add_eq]; rw [Nat.mul_add, Nat.add_assoc]
      · rw [hr1] at hst; dsimp only at hst
        dsimp only
        rw [ih (m + a.step) _ _ l _ hst.1 hcap_next, hst.2]; simp only [Nat.add_eq]; rw [Nat.mul_add, Nat.add_assoc]

private def scanStart20 (a : Page) (cTop cM tStep i j x y cap capC l r : ℕ) : ℕ :=
  let old := fun _ : Unit => scanLoop a cTop cM a.B a.lo a.hi a.c a.step i j x y cap capC tStep 144 (Nat.add a.cut 1) tStep l r 0 0
  match Nat.ble y x &&
      (Nat.ble cap j || Nat.ble (Nat.mul 144 tStep) (Nat.mul (Nat.add j 1) a.c)) &&
      Nat.blt (Nat.add x (Nat.mul 4 y)) 2130706433 with
  | false => old ()
  | true =>
    letN (Nat.add x (Nat.mul 4 y)) fun D =>
    letN (Nat.sub (Nat.add a.B (Nat.mul a.hi (Nat.sub y i))) (Nat.mul a.lo (Nat.sub i y))) fun T =>
    letN (Nat.mul cTop D) fun cTopD =>
    letN (Nat.mul D T) fun DT =>
    letN (Nat.mul 1048576000 (Nat.add T 1)) fun T1_1048 =>
    letN (Nat.mul 1048576 (Nat.add T 1)) fun T1_sq =>
    scanFlat20 a (fun mm => slotFast a cTop cM a.B a.lo a.hi i j x y mm cap 0)
      cM a.step D T cTopD DT T1_1048 T1_sq 144 (Nat.add a.cut 1) l r 0 0

private theorem scanStart20_eq (a : Page) (hc : 0 < a.c) (rad : ℕ) (i j l r : ℕ) (hl : l < 2048) :
    let cap := rad
    scanStart20 a ((9894+a.top)*78125) (a.M * 1048576000) (a.τ*a.step) i j
      (a.D - 5*i - j) (a.W - i - 2*j) cap (cap*a.c) l r = a.scanD850 i j rad 144 0 (r*2048+l) 0 := by
  dsimp only
  unfold scanStart20
  dsimp only
  split
  · have h := scanLoop_eq a hc rad i j 144 0 l r 0 0 hl
    dsimp only at h
    rw [Nat.zero_add,Nat.mul_zero,Nat.zero_add,show a.cut+0+1=a.cut+1 by omega] at h
    exact h
  · rename_i hy
    simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.blt_eq,Nat.ble_eq,
      Nat.add_eq,Nat.mul_eq,Nat.sub_eq] at hy
    have ok := hy.1.2
    rw [←Nat.mul_assoc,Nat.mul_comm 144 a.τ,Nat.mul_assoc] at ok
    have h := scanFlat20_eq a hc rad i j 144 0 l r 0 0 hl hy.1.1 ok hy.2 (by omega)
    dsimp only at h
    rw [Nat.mul_zero,Nat.zero_add,show a.cut+0+1=a.cut+1 by omega] at h
    rw [letN_eq,letN_eq,letN_eq,letN_eq,letN_eq,letN_eq]
    simp only [Nat.add_eq,Nat.sub_eq,Nat.mul_eq,Nat.mul_comm 1048576000,Nat.mul_comm 1048576]
    exact h

def evalD850 (a : Page) (i j rad z : ℕ) : ℕ :=
  scanStart20 a ((9894 + a.top) * 78125) (a.M * 1048576000) (a.τ * a.step)
    i j (a.D - 5*i - j) (a.W - i - 2*j) rad (rad*a.c) (z%2048) (z/2048)

theorem evalD850_eq (a : Page) (hc : 0 < a.c) (i j rad z : ℕ) :
    a.evalD850 i j rad z = a.scanD850 i j rad 144 0 z 0 := by
  have h := scanStart20_eq a hc rad i j (z%2048) (z/2048) (Nat.mod_lt z (by decide))
  dsimp only at h
  rw [show z / 2048 * 2048 + z % 2048 = z by omega] at h
  exact h
#print axioms evalD850_eq

end Iris71.Geo.Radial.Quintic.Page
end

noncomputable section
namespace Iris71.Geo.Radial.Quintic.Page
open Finset
open scoped Classical
variable {a : Page} {q : Tray} {i j m n z r δ s u v l : ℕ}

/-- The three stamp inequalities and the price are monotone in both sizes. -/
theorem shrink850 {d e D E m M p h l Q K : ℕ}
    (h₁ : d ≤ D) (h₂ : e ≤ E) (ht : Stamp D E m M p h l Q K) :
    Stamp d e m M p h l Q K ∧ units d e l ≤ units D E l := by
  have prod := Nat.mul_le_mul h₁ h₂
  have plus := Nat.add_le_add_right h₂ 1
  have cross := Nat.mul_le_mul_right (1024-l) prod
  have edge := Nat.mul_le_mul_right m plus
  constructor
  · refine ⟨ht.positive,h₁.trans_lt ht.power,ht.angle,ht.distance,ht.floor,ht.ceil,?_,?_⟩
    · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₁))).trans ht.small
    · rcases ht.test with (h|h)|⟨hq,hl,h⟩
      · exact Or.inl (Or.inl (lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right _ cross)
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ edge))) h))
      · exact Or.inl (Or.inr (lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right _ cross)
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ edge))) h))
      · refine Or.inr ⟨hq,hl,?_⟩
        have hcoef : 5200*l*1024^3+2100*l^2*1024^2+1200*l^4 ≤
            8900*1024^4+4300*l^3*1024 := by
          apply le_trans _ (Nat.le_add_right (8900*1024^4) _)
          apply le_trans (b := 5200*1024*1024^3+2100*1024^2*1024^2+1200*1024^4)
          · have := ht.angle
            gcongr
          · decide
        have bound := Nat.mul_le_mul_left (D*E*(1024-l)-d*e*(1024-l)) hcoef
        rw [Nat.sub_mul, Nat.sub_mul] at bound
        have ha := Nat.mul_le_mul_right (8900*1024^4+4300*l^3*1024) cross
        have hb := Nat.mul_le_mul_right (5200*l*1024^3+2100*l^2*1024^2+1200*l^4) cross
        have hc := Nat.mul_le_mul_right (1024^3) (Nat.mul_le_mul_left 3
          (Nat.mul_le_mul_right (1024^2) (Nat.mul_le_mul_right 1000 edge)))
        omega
  · unfold units
    split
    · exact le_rfl
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ prod)) (Nat.mul_le_mul_right _ plus)

/-- s bounds the sum i+j from below. v and u separately bound i and j.
The bounds can apply to different corners of a diagonal strip. -/
def surface850 (a : Page) (s v u : ℕ) : Page :=
  {a with D := a.D-s-4*v+5*v+u, W := a.W+v-2*s+v+2*u}

def radius850 (a : Page) (s v u : ℕ) : ℕ :=
  min (a.D-s-4*v) ((a.W-s-u)/2)

theorem cap_diag850 (hs : s ≤ i+j) (hi : v ≤ i) (hj : u ≤ j) :
    a.cap i-j ≤ a.radius850 s v u := by
  unfold cap radius850
  omega

theorem diag_geom850 (h : a.Matches q) (hj0 : 5*i+j ≤ a.D ∧ i+2*j ≤ a.W) (hs : s ≤ i+j)
    (hi : v ≤ i) (hj : u ≤ j) (δ : ℕ) :
    let x := a.D-s-4*v
    let y := a.W+v-2*s
    let g := min (y+(δ-u)) (x+2*δ)
    jetCap q i j δ ≤ x+4*g ∧ tagCap q.B a.lo a.hi i (reach q i j δ) ≤
      a.B+a.hi*(g-v)-a.lo*(v-g) := by
  let x := a.D-s-4*v
  let y := a.W+v-2*s
  let g := min (y+(δ-u)) (x+2*δ)
  have hh : reach q i j δ + v ≤ g+i := by
    unfold reach width
    rw [h.max]
    simp only [Tray.room,Tray.depth,h.five,h.linear,h.total,h.room,one_mul]
    unfold g x y
    omega
  constructor
  · unfold jetCap
    simp only [Tray.depth,h.five,h.total]
    change a.D-5*i-j + 4*reach q i j δ ≤ x+4*g
    unfold x
    omega
  · rw [tagCap,h.tags]
    change _ ≤ a.B+a.hi*(g-v)-a.lo*(v-g)
    have h₁ := Nat.mul_le_mul_left a.hi (show reach q i j δ-i ≤ g-v by omega)
    have h₂ := Nat.mul_le_mul_left a.lo (show v-g ≤ i-reach q i j δ by omega)
    omega

theorem diag_slot850 (h : a.Matches q) (hj0 : 5*i+j ≤ a.D ∧ i+2*j ≤ a.W) (hs : s ≤ i+j)
    (hi : v ≤ i) (hj : u ≤ j) (hm : m ≤ n)
    (hd : δ ≤ a.radius850 s v u)
    (hd' : shift a.τ a.c n ≤ δ ∨ a.radius850 s v u ≤ δ)
    (ht : (a.surface850 s v u).slot v u m δ l < reject) :
    a.paysAt q i j n ((a.surface850 s v u).slot v u m δ l) := by
  let b := a.surface850 s v u
  let x := a.D-s-4*v
  let y := a.W+v-2*s
  let g := min (y+(δ-u)) (x+2*δ)
  let D := x+4*g
  let E := a.B+a.hi*(g-v)-a.lo*(v-g)
  have heq : (a.surface850 s v u).slot v u m δ l =
      if b.stampTest D E (a.cut+m+1) l then units D E l else reject := by
    have hx : b.D-5*v-u=x := by unfold b surface850 x;dsimp only;omega
    have hy : b.W-v-2*u=y := by unfold b surface850 y;dsimp only;omega
    change b.slot v u m δ l = _
    rw [slot,hx,hy]
    rfl
  rw [heq] at ht ⊢
  have good : b.stampTest D E (a.cut+m+1) l = true := by
    split at ht
    · assumption
    exact False.elim ((lt_irrefl reject) ht)
  rw [ite_eq_left good]
  obtain ⟨Q,K,cert⟩ := stamp_ok (Nat.succ_pos _) good
  refine ⟨i,j,m,δ,l,Q,K,le_rfl,le_rfl,hm,?_,?_⟩
  · rw [h.max]
    exact hd'.imp_right (fun hh => (cap_diag850 hs hi hj).trans hh)
  obtain ⟨hd,he⟩ := diag_geom850 h hj0 hs hi hj δ
  exact shrink850 hd he cert

theorem scanD850_paid (h : a.Matches q) (hj0 : 5*i+j ≤ a.D ∧ i+2*j ≤ a.W) (hs : s ≤ i+j)
    (hi : v ≤ i) (hj : u ≤ j) (ha : 0 < a.step)
    (f m z prior : ℕ) (hm : m+f*a.step ≤ a.length)
    (ht : (a.surface850 s v u).scanD850 v u (a.radius850 s v u) f m z prior < reject) :
    a.Paid q i j m ((a.surface850 s v u).scanD850 v u (a.radius850 s v u) f m z prior) := by
  induction f generalizing m z prior with
  | zero => rw [scanD850] at ht;exact False.elim ((lt_irrefl _) ht)
  | succ f ih =>
    let b := a.surface850 s v u
    let t := a.radius850 s v u
    let δ := min t ((a.τ*(m+a.step)-1)/a.c)
    rw [scanD850] at ht ⊢
    by_cases hz : z = 1
    · simp only [hz,ite_true] at ht ⊢
      refine ⟨fun _ => 0,by simp,?_⟩
      intro k hk
      simp only [ite_self]
      have hy := diag_slot850 h hj0 hs hi hj hk (le_rfl : t ≤ a.radius850 s v u) (Or.inr le_rfl) ht
      have he : b.slot v u m t 0 = 0 := by
        change b.slot v u m t 0 < reject at ht
        simp only [slot,ite_true] at ht ⊢
        split at ht
        next hx => simp only [hx,ite_true]
        exact False.elim ((lt_irrefl _) ht)
      change a.paysAt q i j k (b.slot v u m t 0) at hy
      rwa [he] at hy
    · simp only [hz,ite_false] at ht ⊢
      rw [Nat.succ_mul] at hm
      change a.step*b.slot v u m δ (z%2048) +
        b.scanD850 v u t f (m+a.step) (advance z prior) (z%2048) < reject at ht
      have ht₀ : b.slot v u m δ (z%2048) < reject :=
        lt_of_le_of_lt (Nat.le_mul_of_pos_left _ ha) ((Nat.le_add_right _ _).trans_lt ht)
      refine Paid.extend (ih (m+a.step) (advance z prior) (z%2048) (by omega) ((Nat.le_add_left _ _).trans_lt ht))
        (by omega) ?_
      intro k hk hk'
      refine diag_slot850 h hj0 hs hi hj hk (min_le_left _ _) ?_ ht₀
      have hh : shift a.τ a.c k ≤ (a.τ*(m+a.step)-1)/a.c :=
        Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.mul_le_mul_left a.τ hk') _)
      change shift a.τ a.c k ≤ δ ∨ t ≤ δ
      omega

def pointD850 (a : Page) (s v u z : ℕ) : ℕ :=
  (a.surface850 s v u).evalD850 v u (a.radius850 s v u) z

theorem leastD850 (h : a.Matches q) (hj0 : 5*i+j ≤ a.D ∧ i+2*j ≤ a.W) (hs : s ≤ i+j)
    (hi : v ≤ i) (hj : u ≤ j) (ha : 0 < a.step) (hc : 0 < a.c) (z : ℕ) :
    a.least q i j ≤ a.pointD850 s v u z := by
  rw [pointD850, evalD850_eq (a.surface850 s v u) hc]
  apply Nat.sInf_le
  by_cases hn : (a.surface850 s v u).scanD850 v u (a.radius850 s v u) 144 0 z 0 < reject
  · exact Or.inl (scanD850_paid h hj0 hs hi hj ha 144 0 z 0 (by unfold length;omega) hn)
  exact Or.inr (le_of_not_gt hn)

#print axioms leastD850
end Iris71.Geo.Radial.Quintic.Page
end

noncomputable section
namespace Iris71.Geo.Radial.Quintic.Page
open Finset
open scoped Classical
variable {a : Page} {q : Tray} {s e x h l i j k u v : ℕ}

def low850 (a : Page) (s : ℕ) : ℕ := max (s+1-a.stop) ((5*s+3-a.D)/4)
def high850 (a : Page) (s e : ℕ) : ℕ := min e (a.W+1-s)
def maxD850 (a : Page) := (a.D+4*a.W)/9+1
def lineD850 (a : Page) (q : Tray) (s : ℕ) :=
  ∑ j ∈ Ico (a.low850 s) (a.high850 s (s+1)), a.least q (s-j) j

theorem reindex850 (a : Page) (q : Tray)
    (ht : a.stop ≤ min (a.D/5) a.W + 1) :
    ∑ i ∈ Ico 0 a.stop, a.line q i = ∑ s ∈ Ico 0 a.maxD850, a.lineD850 q s := by
  unfold line lineD850
  rw [Finset.sum_sigma' (σ := fun _ : ℕ => ℕ),Finset.sum_sigma' (σ := fun _ : ℕ => ℕ)]
  refine Finset.sum_bij' (fun p _ => ⟨p.1+p.2,p.2⟩) (fun p _ => ⟨p.1-p.2,p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ hp
    simp only [mem_sigma,mem_Ico,mem_range,low850,high850,cap,maxD850] at hp ⊢
    omega
  · rintro ⟨s,j⟩ hp
    simp only [mem_sigma,mem_Ico,mem_range,low850,high850,cap,maxD850] at hp ⊢
    omega
  · rintro ⟨i,j⟩ hp
    simp only [Nat.add_sub_cancel]
  · rintro ⟨s,j⟩ hp
    simp only [mem_sigma,mem_Ico,high850] at hp
    simp only [Nat.sub_add_cancel (show j ≤ s by omega)]
  · rintro ⟨i,j⟩ hp
    simp only [Nat.add_sub_cancel]

/-- A strip covers s ≤ i+j < e. Its columns have flexible exclusive endpoints.
Every column is charged its full rectangular area including the boundary slack. -/
def rowD850 (a : Page) (s h : ℕ) : ℕ → List (ℕ × ℕ) → ℕ
  | l,[] => if h ≤ l then 0 else reject
  | l,(b,z)::xs =>
    if l ≤ b then (b-l)*a.pointD850 s (s+1-b) l z + rowD850 a s h b xs else reject

theorem rowD850_ok (hm : a.Matches q) (ha : 0 < a.step) (hc : 0 < a.c)
    (hs : s ≤ x) (hh : a.high850 x (x+1) ≤ h) (w : List (ℕ × ℕ))
    (hr : a.rowD850 s h l w < reject) :
    ∑ j ∈ Ico (max l (a.low850 x)) (a.high850 x (x+1)), a.least q (x-j) j ≤
      a.rowD850 s h l w := by
  induction w generalizing l with
  | nil =>
    rw [rowD850] at hr
    split at hr
    · rw [Ico_eq_empty_of_le (by omega),sum_empty]
      exact Nat.zero_le _
    exact False.elim ((lt_irrefl _) hr)
  | cons w ws ih =>
    rcases w with ⟨b,z⟩
    rw [rowD850] at hr ⊢
    have hb : l ≤ b := by
      by_contra hb
      rw [if_neg hb] at hr
      exact (lt_irrefl _) hr
    rw [if_pos hb] at hr ⊢
    have htail := ih ((Nat.le_add_left _ _).trans_lt hr)
    let lns := max l (a.low850 x)
    let hnx := a.high850 x (x+1)
    let yn := max b (a.low850 x)
    change ∑ j ∈ Ico lns hnx, a.least q (x-j) j ≤ _
    by_cases hL : hnx ≤ lns
    · rw [Ico_eq_empty_of_le hL,sum_empty]
      exact Nat.zero_le _
    have hLY : lns ≤ yn := max_le_max_right _ hb
    rw [← sum_Ico_consecutive _ (show lns ≤ min yn hnx by omega) (min_le_right _ _)]
    apply Nat.add_le_add
    · calc
        _ ≤ ∑ _ ∈ Ico lns (min yn hnx), a.pointD850 s (s+1-b) l z := by
          apply sum_le_sum
          intro j hj
          simp only [mem_Ico,lns,yn,hnx,low850,high850] at hj
          exact leastD850 hm (by omega) (by omega) (by omega) (by omega) ha hc z
        _ ≤ _ := by
          rw [sum_const,Nat.card_Ico,smul_eq_mul]
          exact Nat.mul_le_mul_right _ (by unfold lns yn;omega)
    · by_cases hy : yn ≤ hnx
      · rw [min_eq_left hy]
        exact htail
      rw [min_eq_right (le_of_not_ge hy),Ico_self,sum_empty]
      exact Nat.zero_le _

def DiagAudit (a : Page) (i j v : ℕ) : Prop :=
  i ≤ j ∧ ∀ q, a.Matches q → ∑ x ∈ Ico i j, a.lineD850 q x ≤ v

theorem gatherD850 (w : List (ℕ × ℕ))
    (cert : 0 < a.step ∧ 0 < a.c ∧ s < e ∧ v < reject ∧
      (e-s)*a.rowD850 s (a.high850 s e) (a.low850 s) w ≤ v) : a.DiagAudit s e v := by
  obtain ⟨ha,hc,hs,hv,hw⟩ := cert
  have hr := (Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt hs)).trans_lt (hw.trans_lt hv)
  refine ⟨hs.le,fun q hm => ?_⟩
  calc
    _ ≤ ∑ _ ∈ Ico s e, a.rowD850 s (a.high850 s e) (a.low850 s) w := by
      apply sum_le_sum
      intro x hx
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp hx
      have he : a.low850 s ≤ a.low850 x := by unfold low850;omega
      have h₃ : a.high850 x (x+1) ≤ a.high850 s e := by unfold high850;omega
      have hrow := rowD850_ok hm ha hc h₁ h₃ w hr
      rw [max_eq_right he] at hrow
      exact hrow
    _ ≤ v := by rw [sum_const,Nat.card_Ico,smul_eq_mul];exact hw

theorem DiagAudit.append (h : a.DiagAudit i j u) (h' : a.DiagAudit j k v) :
    a.DiagAudit i k (u+v) := by
  refine ⟨h.1.trans h'.1,fun q hq => ?_⟩
  rw [← sum_Ico_consecutive _ h.1 h'.1]
  exact Nat.add_le_add (h.2 q hq) (h'.2 q hq)

theorem DiagAudit.done (h : a.DiagAudit 0 j u)
    (ok : a.stop ≤ min (a.D/5) a.W + 1 ∧ j = a.maxD850 ∧ u ≤ v) :
    a.Audit 0 a.stop v := by
  refine ⟨Nat.zero_le _,fun q hm => ?_⟩
  rw [reindex850 a q ok.1,← ok.2.1]
  exact (h.2 q hm).trans ok.2.2

#print axioms gatherD850
#print axioms DiagAudit.done
end Iris71.Geo.Radial.Quintic.Page
end

noncomputable section
namespace Iris71.Geo.Radial.Quintic.Page
open Finset
open scoped Classical
variable {a : Page} {s e v : ℕ}

def packD850 (a : Page) (e ds : ℕ) : ℕ → List (List (ℕ × ℕ)) → ℕ
  | s,[] => if e ≤ s then 0 else reject
  | s,w::ws =>
    let t := min (s+ds) e
    (t-s)*a.rowD850 s (a.high850 s t) (a.low850 s) w + packD850 a e ds t ws

theorem packD850_ok (ds : ℕ) (xs : List (List (ℕ × ℕ)))
    (cert : 0 < a.step ∧ 0 < a.c ∧ s ≤ e ∧ 0 < ds ∧ v < reject ∧
      a.packD850 e ds s xs ≤ v) : a.DiagAudit s e v := by
  induction xs generalizing s v with
  | nil =>
    obtain ⟨_,_,hs,_,hv,hw⟩ := cert
    rw [packD850] at hw
    split at hw
    · exact ⟨hs,fun _ _ => by rw [Ico_eq_empty_of_le (by omega),sum_empty];exact Nat.zero_le _⟩
    exact False.elim ((not_lt_of_ge hw) hv)
  | cons w ws ih =>
    obtain ⟨ha,hc,hs,hd,hv,hw⟩ := cert
    by_cases he : e ≤ s
    · exact ⟨hs,fun _ _ => by rw [Ico_eq_empty_of_le he,sum_empty];exact Nat.zero_le _⟩
    rw [packD850] at hw
    let t := min (s+ds) e
    let b := (t-s)*a.rowD850 s (a.high850 s t) (a.low850 s) w
    let u := a.packD850 e ds t ws
    change b+u ≤ v at hw
    have hb : a.DiagAudit s t b :=
      gatherD850 w ⟨ha,hc,by unfold t;omega,by omega,le_rfl⟩
    have hu : a.DiagAudit t e u :=
      ih ⟨ha,hc,min_le_right _ _,hd,by omega,le_rfl⟩
    exact ⟨hs,fun q hq => ((hb.append hu).2 q hq).trans hw⟩

#print axioms packD850_ok
end Iris71.Geo.Radial.Quintic.Page
end

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Page
open Finset
open scoped Classical
variable {a : Page} {q : Tray} {s e x h l b i j k v : ℕ}

def tri101 (n : ℕ) : ℕ := n*(n-1)/2

theorem triStep101 (n : ℕ) : tri101 (n+1) = tri101 n + n := by
  have hn : n ≤ n*n := by
    by_cases hz : n = 0
    · simp [hz]
    exact Nat.le_mul_of_pos_right n (by omega)
  unfold tri101
  rw [Nat.succ_sub_one, Nat.succ_mul, Nat.mul_sub, Nat.mul_one]
  omega

def clip101 (s e k : ℕ) : ℕ := tri101 (k-s) - tri101 (k-e)

theorem sumClip101 (k : ℕ) (h : s ≤ e) :
    clip101 s e k = ∑ x ∈ Ico s e, (k-(x+1)) := by
  have ht : tri101 (k-s) = (∑ x ∈ Ico s e, (k-(x+1))) + tri101 (k-e) := by
    induction e, h using Nat.le_induction with
    | base => simp
    | succ e he ih =>
      rw [sum_Ico_succ_top he]
      by_cases hk : e < k
      · rw [show k-e = k-(e+1)+1 by omega, triStep101] at ih
        omega
      rw [show k-e = 0 by omega] at ih
      rw [show k-(e+1) = 0 by omega]
      omega
  unfold clip101
  omega

def weight101 (s e l b : ℕ) : ℕ :=
  (e-s)*(b-l)+clip101 s e l-clip101 s e b

theorem weight_eq101 (h : s ≤ e) (hl : l ≤ b) :
    weight101 s e l b = ∑ x ∈ Ico s e, (min b (x+1)-l) := by
  have ht : (e-s)*(b-l)+clip101 s e l =
      (∑ x ∈ Ico s e, (min b (x+1)-l)) + clip101 s e b := by
    rw [sumClip101 l h, sumClip101 b h, ← sum_add_distrib,
      show (e-s)*(b-l) = ∑ _x ∈ Ico s e, (b-l) by rw [sum_const,Nat.card_Ico,smul_eq_mul],
      ← sum_add_distrib]
    exact sum_congr rfl (fun x _ => by omega)
  unfold weight101
  omega

def rowT101 (a : Page) (s e h : ℕ) : ℕ → List (ℕ × ℕ) → ℕ
  | l,[] => if h ≤ l then 0 else reject
  | l,(b,z)::xs =>
    if l ≤ b then weight101 s e l b * a.pointD850 s (s+1-b) l z + rowT101 a s e h b xs else reject

theorem rowT101_ok (hm : a.Matches q) (ha : 0 < a.step) (hc : 0 < a.c)
    (hs : s ≤ e) (w : List (ℕ × ℕ))
    (hr : a.rowT101 s e (a.high850 s e) l w < reject) :
    ∑ x ∈ Ico s e, ∑ j ∈ Ico (max l (a.low850 x)) (a.high850 x (x+1)), a.least q (x-j) j ≤
      a.rowT101 s e (a.high850 s e) l w := by
  induction w generalizing l with
  | nil =>
    rw [rowT101] at hr
    split at hr
    · have he : ∀ x ∈ Ico s e, a.high850 x (x+1) ≤ max l (a.low850 x) := by
        intro x hx
        rw [mem_Ico] at hx
        unfold high850 at *
        omega
      rw [sum_eq_zero (fun x hx => by rw [Ico_eq_empty_of_le (he x hx),sum_empty])]
      exact Nat.zero_le _
    exact False.elim ((lt_irrefl _) hr)
  | cons w ws ih =>
    rcases w with ⟨b,z⟩
    rw [rowT101] at hr ⊢
    have hb : l ≤ b := by
      by_contra hb
      rw [if_neg hb] at hr
      exact (lt_irrefl _) hr
    rw [if_pos hb] at hr ⊢
    have htail := ih ((Nat.le_add_left _ _).trans_lt hr)
    refine le_trans ?_ (Nat.add_le_add le_rfl htail)
    rw [weight_eq101 hs hb, sum_mul, ← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    rw [mem_Ico] at hx
    let lns := max l (a.low850 x)
    let hnx := a.high850 x (x+1)
    let yn := max b (a.low850 x)
    change ∑ j ∈ Ico lns hnx, a.least q (x-j) j ≤ _
    by_cases hL : hnx ≤ lns
    · rw [Ico_eq_empty_of_le hL,sum_empty]
      exact Nat.zero_le _
    have hLY : lns ≤ yn := max_le_max_right _ hb
    rw [← sum_Ico_consecutive _ (show lns ≤ min yn hnx by omega) (min_le_right _ _)]
    apply Nat.add_le_add
    · calc
        _ ≤ ∑ _ ∈ Ico lns (min yn hnx), a.pointD850 s (s+1-b) l z := by
          apply sum_le_sum
          intro j hj
          simp only [mem_Ico,lns,yn,hnx,low850,high850] at hj
          exact leastD850 hm (by omega) (by omega) (by omega) (by omega) ha hc z
        _ ≤ _ := by
          rw [sum_const,Nat.card_Ico,smul_eq_mul]
          exact Nat.mul_le_mul_right _ (by unfold lns yn hnx high850;omega)
    · by_cases hy : yn ≤ hnx
      · rw [min_eq_left hy]
      rw [min_eq_right (le_of_not_ge hy),Ico_self,sum_empty]
      exact Nat.zero_le _

theorem gatherT101 (w : List (ℕ × ℕ))
    (cert : 0 < a.step ∧ 0 < a.c ∧ s < e ∧ v < reject ∧
      a.rowT101 s e (a.high850 s e) (a.low850 s) w ≤ v) : a.DiagAudit s e v := by
  obtain ⟨ha,hc,hs,hv,hw⟩ := cert
  refine ⟨hs.le,fun q hm => le_trans ?_ hw⟩
  refine le_trans ?_ (rowT101_ok hm ha hc hs.le w (hw.trans_lt hv))
  apply sum_le_sum
  intro x hx
  rw [mem_Ico] at hx
  have he : a.low850 s ≤ a.low850 x := by unfold low850;omega
  rw [max_eq_right he]
  exact le_rfl

def packT101 (a : Page) (e ds : ℕ) : ℕ → List (List (ℕ × ℕ)) → ℕ
  | s,[] => if e ≤ s then 0 else reject
  | s,w::ws =>
    let t := min (s+ds) e
    a.rowT101 s t (a.high850 s t) (a.low850 s) w + packT101 a e ds t ws

theorem packT101_ok (ds : ℕ) (xs : List (List (ℕ × ℕ)))
    (cert : 0 < a.step ∧ 0 < a.c ∧ s ≤ e ∧ 0 < ds ∧ v < reject ∧
      a.packT101 e ds s xs ≤ v) : a.DiagAudit s e v := by
  induction xs generalizing s v with
  | nil =>
    obtain ⟨_,_,hs,_,hv,hw⟩ := cert
    rw [packT101] at hw
    split at hw
    · exact ⟨hs,fun _ _ => by rw [Ico_eq_empty_of_le (by omega),sum_empty];exact Nat.zero_le _⟩
    exact False.elim ((not_lt_of_ge hw) hv)
  | cons w ws ih =>
    obtain ⟨ha,hc,hs,hd,hv,hw⟩ := cert
    by_cases he : e ≤ s
    · exact ⟨hs,fun _ _ => by rw [Ico_eq_empty_of_le he,sum_empty];exact Nat.zero_le _⟩
    rw [packT101] at hw
    let t := min (s+ds) e
    let b := a.rowT101 s t (a.high850 s t) (a.low850 s) w
    let u := a.packT101 e ds t ws
    change b+u ≤ v at hw
    have hb : a.DiagAudit s t b :=
      gatherT101 w ⟨ha,hc,by unfold t;omega,by omega,le_rfl⟩
    have hu : a.DiagAudit t e u :=
      ih ⟨ha,hc,min_le_right _ _,hd,by omega,le_rfl⟩
    exact ⟨hs,fun q hq => ((hb.append hu).2 q hq).trans hw⟩

#print axioms weight_eq101
#print axioms gatherT101
#print axioms packT101_ok
end Iris71.Geo.Radial.Quintic.Page
end
