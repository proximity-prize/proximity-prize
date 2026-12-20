import ProximityPrize.SubmissionLower.SeedDer7034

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


lemma dy_tw (l b : PA) (P : Source2) :
    dy (tw l b P) = MvPolynomial.C l * tw l b (dy P) +
      MvPolynomial.C l.derivative * tw l b (dz P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [dy,dz]
  | add P Q hp hq =>
    simp only [map_add,hp,hq];ring
  | mul_X P i hp =>
    simp only [map_mul,Derivation.leibniz,smul_eq_mul,map_add,hp]
    fin_cases i <;> simp [dy,dz,tw,yr,zr,pderiv_mul,pderiv_X] <;> ring

lemma dz_tw (l b : PA) (P : Source2) :
    dz (tw l b P) = MvPolynomial.C l * tw l b (dz P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [dz]
  | add P Q hp hq =>
    simp only [map_add,hp,hq];ring
  | mul_X P i hp =>
    simp only [map_mul,Derivation.leibniz,smul_eq_mul,map_add,hp]
    fin_cases i <;> simp [dz,tw,yr,zr,pderiv_mul,pderiv_X] <;> ring

lemma pd_dvd (i : Fin 3) {α : L} {n : ℕ} {P : Source2} (hd : rt α^n ∣ P) :
    rt α^n ∣ MvPolynomial.pderiv i P := by
  obtain ⟨Q,rfl⟩ := hd
  rw [pderiv_mul,rt,←map_pow,pderiv_C,zero_mul,zero_add]
  exact dvd_mul_right _ _

lemma dy_dvd {α : L} {n : ℕ} {P : Source2} (hd : rt α^n ∣ P) : rt α^n ∣ dy P := pd_dvd _ hd
lemma dz_dvd {α : L} {n : ℕ} {P : Source2} (hd : rt α^n ∣ P) : rt α^n ∣ dz P := pd_dvd _ hd

lemma peel_rt {α : L} {n e : ℕ} {Q : Source2} (hd : rt α^n ∣ rt α^e * Q) :
    rt α^(n-e) ∣ Q := by
  by_cases he : e ≤ n
  · apply (mul_dvd_mul_iff_left (pow_ne_zero e (rt_prime α).ne_zero)).mp
    rw [←pow_add,Nat.add_sub_of_le he]
    exact hd
  rw [Nat.sub_eq_zero_of_le (by omega),pow_zero]
  exact one_dvd _

lemma dz_shear {α : L} {n e : ℕ} {Q : Source2} (hd : rt α^n ∣ shear α e Q) :
    rt α^(n-e) ∣ shear α e (dz Q) := by
  have h := dz_dvd hd
  rw [shear,dz_tw,map_pow] at h
  exact peel_rt (α := α) (n := n) (e := e) h

lemma rt_deriv (α : L) (e : ℕ) :
    rt α * MvPolynomial.C (lin α ^ e).derivative = (e : Source2) * rt α ^ e := by
  rw [Polynomial.derivative_pow]
  have he : (lin α).derivative = 1 := by simp [lin]
  rw [he,mul_one]
  cases e with
  | zero => simp
  | succ e =>
    simp only [rt,map_mul,map_natCast,map_pow,Nat.succ_sub_one,pow_succ]
    ring

lemma dy_shear {α : L} {n e : ℕ} {Q : Source2} (hd : rt α^n ∣ shear α e Q) :
    rt α^(n-(e+1)) ∣ shear α e (dy Q) := by
  have h1 := dy_dvd hd
  have h2 := dz_dvd hd
  rw [shear,dy_tw,map_pow] at h1
  rw [shear,dz_tw,map_pow] at h2
  have h : rt α^n ∣ rt α * (rt α^e * shear α e (dy Q) +
      MvPolynomial.C (lin α^e).derivative * shear α e (dz Q)) -
      (e : Source2) * (rt α^e * shear α e (dz Q)) :=
    @dvd_sub Source2 _ _ _ _ (dvd_mul_of_dvd_right h1 (rt α)) (dvd_mul_of_dvd_right h2 (e : Source2))
  rw [mul_add,←mul_assoc,←mul_assoc,rt_deriv,←pow_succ',mul_assoc (e : Source2)] at h
  erw [add_sub_cancel_right] at h
  exact peel_rt h


end
end Koala7034
