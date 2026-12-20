import ProximityPrize.SubmissionLower.Twist7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

namespace Koala7034

noncomputable section
open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000 jetPoint)
open K1 (K I)
open K1_14 (L liftPoly)
open scoped Classical BigOperators

open Koala7000.FloorBeforeFrob (hasseZ4 coeff_hasseZ4 hasseZ4_zero σB σB_jetPoint_fixed)
open Koala7000.Cascade26A (prime_not_dvd_hasse pow_dvd_of_forall_hasseZ4_dvd exactClass4)
open Koala7000.StaticDiff (pderivX support_pderivX_subset dX dX_eval dX_C dX_algebraMap dX_pow dX_zero)
open scoped Pointwise

open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues residueAt
  otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X hasse2_add
  hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2 physical2
  evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2 seedCoeff_coeff_eq forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triLayerCount triCount
  triDegreeSum triIndexSum triDegSqSum triRank LocalJet)
open Koala7000.Plucker (jetMon3 triSupportFinset mem_triSupportFinset card_triSupportFinset
  sum_deg_triSupportFinset sum_idx_triSupportFinset sum_degSq_triSupportFinset sourceCoeff2
  forward2Gen sourceHasse2Gen coeff_sourceHasse2Gen SingleSeedSlice SimplePoleKer
  singleLift TriWeightedAmbient triWeightedEligible)
open Koala7000.Anchor25Q (localVal t_pow_dvd_forward2Gen_iff IsPrimitiveX IsOnePole toPoly4 ofPoly4
  isOnePole_ofPoly4 toPoly4_ofPoly4 ofPoly4_toPoly4 gauss_lemma_onePole)
open scoped Polynomial

open Koala7000.Anchor25Q (toPoly5 coeff_toPoly5 coeff_toPoly4 toPoly5_ne_zero)

open Koala7000.Plucker (triWeightedAmbient_le_rect triWeightedAmbient_finite_and_finrank)

def spatial (x : Box) := triSupportFinset x.d x.r x.r 0

lemma spatial_iff {x : Box} {e : Idx3} :
    e ∈ spatial x ↔ e 2 = 0 ∧ e 0 + e 1 ≤ x.d ∧ e 1 ≤ x.r := by
  rw [spatial,mem_triSupportFinset,TriSupport]
  omega

def liftMon (x : Box) (l b : PA) (e : Idx3) : Source2 :=
  MvPolynomial.C l ^ (x.d + x.r - (e 0 + 2*e 1)) * first b ^ e 0 * second l b ^ e 1

def encode (x : Box) (l b : PA) : Source2 →ₗ[L] Source2 where
  toFun P := ∑ e ∈ spatial x, MvPolynomial.C (P.coeff e) * liftMon x l b e
  map_add' P Q := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' c P := by
    simp only [RingHom.id_apply,Finset.smul_sum,MvPolynomial.coeff_smul]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [← smul_mul_assoc]
    congr 1
    rw [Algebra.smul_def,Algebra.smul_def,map_mul]
    rfl

lemma encode_apply (x : Box) (l b : PA) (P : Source2) :
    encode x l b P = ∑ e ∈ spatial x, MvPolynomial.C (P.coeff e) * liftMon x l b e := rfl

lemma clear_fee {d r i j : ℕ} (h1 : i+j ≤ d) (h2 : j ≤ r) (a n : ℕ) :
    a + ((d+r-(i+2*j))*n + i*n + j*(2*n)) ≤ a + (d+r)*n := by
  have hx : d+r-(i+2*j)+i+j*2 = d+r := by omega
  rw [← mul_assoc,← add_mul,← add_mul,hx]

lemma encode_mem {x : Box} {w : Idx2} {l b : PA}
    (hl : SeedBound w l) (hb : SeedBound w b) {P : Source2} (hp : P ∈ Rect x) :
    encode x l b P ∈ Rect (widen x w) := by
  rw [encode_apply]
  refine Submodule.sum_mem _ fun e he => ?_
  obtain ⟨h0,h1,h2⟩ := spatial_iff.mp he
  have hc := rect_mul (coeff_rect hp e)
    (rect_mul (rect_mul (rect_pow hl.mem (x.d+x.r-(e 0+2*e 1)))
      (rect_pow (first_cap hb) (e 0))) (rect_pow (second_cap hl hb) (e 1)))
  apply rect_mono hc
  simp only [Box.le_iff,widen,sw,axis,Box.add_eq,Box.smul_eq,mul_zero,mul_one,zero_add,add_zero]
  exact ⟨h1,h2,clear_fee h1 h2 _ _,clear_fee h1 h2 _ _⟩

lemma rebuild (x : Box) {P : Source2} (hp : P ∈ Rect x) :
    P = ∑ e ∈ spatial x, MvPolynomial.C (P.coeff e) * yr ^ e 0 * zr ^ e 1 := by
  have hsub : P.support ⊆ spatial x := fun e he => spatial_iff.mpr (supp_rect hp he)
  have hsum : P = ∑ e ∈ spatial x, monomial e (P.coeff e) := by
    conv_lhs => rw [P.as_sum]
    exact Finset.sum_subset hsub (fun e _ hn => by rw [notMem_support_iff.mp hn,map_zero])
  conv_lhs => rw [hsum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by intro i;simp),Fin.prod_univ_three,
    (spatial_iff.mp he).1,pow_zero,mul_one,← mul_assoc]

lemma cancel_liftMon {x : Box} (l b : PA) {e : Idx3} (he : e ∈ spatial x) :
    tw l b (liftMon x l b e) = MvPolynomial.C l ^ (x.d+x.r) * yr ^ e 0 * zr ^ e 1 := by
  obtain ⟨_,h1,h2⟩ := spatial_iff.mp he
  simp only [liftMon,map_mul,map_pow,tw_C,tw_first,tw_second,mul_pow,← pow_mul]
  have hr : MvPolynomial.C l ^ (x.d+x.r) =
      (MvPolynomial.C l : Source2) ^ (x.d+x.r-(e 0+2*e 1)) * MvPolynomial.C l ^ e 0 *
        MvPolynomial.C l ^ (2*e 1) := by
    rw [← pow_add,← pow_add]
    congr 1
    omega
  rw [hr];ring

theorem tw_encode {x : Box} (l b : PA) {P : Source2} (hp : P ∈ Rect x) :
    tw l b (encode x l b P) = MvPolynomial.C l ^ (x.d+x.r) * P := by
  rw [encode_apply,map_sum]
  conv_rhs => rw [rebuild x hp,Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [map_mul,tw_C,cancel_liftMon l b he]
  ring

end
end Koala7034
