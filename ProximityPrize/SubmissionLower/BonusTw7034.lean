import ProximityPrize.SubmissionLower.BonusDer7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 440000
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

open Koala6979.Solve09.Order2Peel (seedSlice2 jetCoeff_seedSlice2)
open Koala7000.TriNodeRank (LocalTri localTrunc coeff_localTrunc localCenter localShear localOrdContact
  triOrdContact_finrank_eq)
open Koala7000.Anchor25Q (localJetToSource localCenter_comp localCenter_zero localCenter_preserves_triSupport
  fwdLocal fwdToShear shearToFwd shearToFwd_fwdToShear fwdToShear_comp_fwdLocal localTrunc_eq_zero_iff
  fwdLocal_range_finrank_eq)

open Koala7000.Anchor25Q (finite_localTri)

open Koala7000.Plucker (evalAt2_natDegree_lt_of_triWeighted)

open Koala7000.Anchor25Q (sourceHasse2_zero_one_eq_pderiv)


lemma dy_free {Q : Source2} (hq : dz Q = 0) (l b : PA) :
    dy (tw l b Q) = MvPolynomial.C l * tw l b (dy Q) := by
  rw [dy_tw,hq,map_zero,mul_zero,add_zero]

lemma dy_dz (Q : Source2) : dz (dy Q) = dy (dz Q) := pderiv_comm _ _ _

lemma dy_free_dvd {α : L} {e n : ℕ} {Q : Source2} (hq : dz Q = 0)
    (h : rt α^n ∣ shear α e Q) : rt α^(n-e) ∣ shear α e (dy Q) := by
  have hh := dy_dvd h
  rw [shear,dy_free hq,map_pow] at hh
  exact peel_rt hh

lemma third_dvd {α : L} {e n : ℕ} {Q : Source2} (hq : dz (dz Q) = 0)
    (h : rt α^n ∣ shear α e Q) : rt α^(n-3*e) ∣ shear α e (third Q) := by
  rw [show n-3*e = n-e-e-e from by omega]
  exact dy_free_dvd (Q := dy (dz Q)) (by rw [dy_dz,hq,map_zero]) (dy_free_dvd hq (dz_shear h))

lemma third_tw {Q : Source2} (hq : dz (dz Q) = 0) (l b : PA) :
    third (tw l b Q) = MvPolynomial.C l ^ 3 * tw l b (third Q) := by
  have hh : dz (dy (dz Q)) = 0 := by rw [dy_dz,hq,map_zero]
  rw [third,dz_tw]
  simp only [dy, pderiv_mul,pderiv_C,zero_mul,zero_add]
  rw [dy_free hq]
  simp only [dy,pderiv_mul,pderiv_C,zero_mul,zero_add]
  rw [dy_free hh]
  unfold third;ring

lemma dz_const (l : PA) (n : ℕ) (P : Source2) :
    dz (MvPolynomial.C l ^ n * P) = MvPolynomial.C l ^ n * dz P := by
  rw [←map_pow];simp [dz,pderiv_mul]

lemma third_const (l : PA) (n : ℕ) (P : Source2) :
    third (MvPolynomial.C l ^ n * P) = MvPolynomial.C l ^ n * third P := by
  rw [←map_pow];simp [third,dz,dy,pderiv_mul]

lemma AtNode.dz_at {α : L} {e n : ℕ} {l b : PA} {z : K} {S : Polynomial K}
    (h : AtNode α e l b z S) {P : Source2} {x : Box} (hp : P ∈ Rect x)
    (hv : rt α^n ∣ shear α e (dz (encode x l b P))) :
    line α ^ n ∣ evalAt2 (dz P) z S := by
  apply cancel_power h.unit (x.d+x.r)
  rw [←dz_const,←tw_encode l b hp,dz_tw,Koala6971.Order2.evalAt2_mul]
  exact dvd_mul_of_dvd_right (shear_dvd h.hit hv) _

lemma AtNode.third_at {α : L} {e n : ℕ} {l b : PA} {z : K} {S : Polynomial K}
    (h : AtNode α e l b z S) {P : Source2} {x : Box} (hp : P ∈ Rect x)
    (hq : dz (dz (encode x l b P)) = 0)
    (hv : rt α^n ∣ shear α e (third (encode x l b P))) :
    line α ^ n ∣ evalAt2 (third P) z S := by
  apply cancel_power h.unit (x.d+x.r)
  rw [←third_const,←tw_encode l b hp,third_tw hq,Koala6971.Order2.evalAt2_mul]
  exact dvd_mul_of_dvd_right (shear_dvd h.hit hv) _


end
end Koala7034
