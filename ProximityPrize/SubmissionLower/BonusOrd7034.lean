import ProximityPrize.SubmissionLower.BonusTw7034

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


lemma char_unit (n : ℕ) (hn : 0 < n) (hu : n < K1.p) : IsUnit (n : Source2) := by
  haveI : CharP L K1.p := charP_of_injective_ringHom (algebraMap K L).injective K1.p
  have hz : (n : L) ≠ 0 := fun h => (Nat.not_dvd_of_pos_of_lt hn hu)
    ((CharP.cast_eq_zero_iff L K1.p n).mp h)
  simpa using (isUnit_iff_ne_zero.mpr hz).map (algebraMap L Source2)

lemma deriv_cancel {α : L} {P Q : Source2} (j : ℕ) (n : ℕ)
    (hn : 0 < n) (hu : n < K1.p)
    (hd : rt α^(j+1) ∣ rt α^(j+1)*P + rt α^j * ((n : Source2)*Q)) : rt α ∣ Q := by
  have hd' : rt α^(j+1) ∣ rt α^j * ((n : Source2)*Q) :=
    (dvd_add_right (α := Source2) (dvd_mul_right _ _)).mp hd
  have h := peel_rt hd'
  rw [Nat.add_sub_cancel_left,pow_one] at h
  exact ((rt_prime α).dvd_or_dvd h).resolve_left
    (fun hc => (rt_prime α).not_isUnit (isUnit_of_dvd_unit hc (char_unit n hn hu)))

lemma shear_dy1 (α : L) (P : Source2) :
    dy (shear α 1 P) = rt α * shear α 1 (dy P) + shear α 1 (dz P) := by
  rw [shear,dy_tw,pow_one,show (lin α).derivative = 1 from by simp [lin],map_one,one_mul];rfl

lemma shear_dy2 (α : L) {P : Source2} (hp : dz (dz P) = 0) :
    dy (dy (shear α 1 P)) = rt α^2 * shear α 1 (dy (dy P)) +
      rt α * (2 * shear α 1 (dy (dz P))) := by
  have h0 : dy (rt α) = 0 := MvPolynomial.pderiv_C
  rw [shear_dy1,map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h0,shear_dy1,shear_dy1,
    hp,dy_dz,map_zero]
  ring

lemma shear_dy3 (α : L) {P : Source2} (hp : dz (dz P) = 0) :
    dy (dy (dy (shear α 1 P))) = rt α^3 * shear α 1 (dy (dy (dy P))) +
      rt α^2 * (3 * shear α 1 (third P)) := by
  have h0 : dy (rt α) = 0 := MvPolynomial.pderiv_C
  have h1 : dy (rt α^2) = 0 := by rw [pow_two,Derivation.leibniz,h0];simp
  have h2 : dy 2 = 0 := by rw [show (2 : Source2) = 1+1 by ring,map_add];simp
  rw [shear_dy2 α hp,map_add]
  simp only [Derivation.leibniz,smul_eq_mul,h0,h1,h2,shear_dy1,dy_dz,hp,map_zero,third]
  ring

lemma high_first {α : L} {P : Source2} (hd : rt α ^ 3 ∣ shear α 1 P) :
    rt α ∣ shear α 1 (dz P) := by
  have h := dy_dvd hd
  rw [shear_dy1] at h
  exact (dvd_add_right (α := Source2) (dvd_mul_right _ _)).mp ((dvd_pow_self (rt α) (by decide : 3 ≠ 0)).trans h)

lemma high_second {α : L} {P : Source2} (hp : dz (dz P) = 0)
    (hd : rt α ^ 3 ∣ shear α 1 P) : rt α ∣ shear α 1 (dy (dz P)) := by
  have h := dy_dvd (dy_dvd hd)
  rw [shear_dy2 α hp] at h
  apply deriv_cancel (P := shear α 1 (dy (dy P))) 1 2 (by decide) (by decide)
  simp only [Nat.cast_ofNat,pow_one]
  exact (pow_dvd_pow _ (by decide : 1+1 ≤ 3)).trans h

lemma high_third {α : L} {P : Source2} (hp : dz (dz P) = 0)
    (hd : rt α ^ 3 ∣ shear α 1 P) : rt α ∣ shear α 1 (third P) := by
  have h := dy_dvd (dy_dvd (dy_dvd hd))
  rw [shear_dy3 α hp] at h
  apply deriv_cancel (P := shear α 1 (dy (dy (dy P)))) 2 3 (by decide) (by decide)
  simpa using h


end
end Koala7034
