import ProximityPrize.SubmissionLower.Gain7034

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


abbrev ds := sourceHasse2 0 1
abbrev dy := MvPolynomial.pderiv (R := PA) (0 : Fin 3)
abbrev dz := MvPolynomial.pderiv (R := PA) (1 : Fin 3)

lemma ds_coeff (P : Source2) (m : Idx3) (a : ℕ) :
    ((ds P).coeff m).coeff a = MvPolynomial.pderiv 0 ((P.coeff m).coeff a) :=
  sourceHasse2_zero_one_eq_pderiv P m a

lemma ds_mul (P Q : Source2) : ds (P*Q) = ds P * Q + P * ds Q := by
  apply MvPolynomial.ext;intro m;apply Polynomial.ext;intro a
  rw [ds_coeff,MvPolynomial.coeff_add,MvPolynomial.coeff_mul,MvPolynomial.coeff_mul,MvPolynomial.coeff_mul,
    Polynomial.coeff_add,Polynomial.finsetSum_coeff,Polynomial.finsetSum_coeff,
    Polynomial.finsetSum_coeff,map_sum,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_mul,Polynomial.coeff_mul,Polynomial.coeff_mul,map_sum,←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [ds_coeff,ds_coeff,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  ring

@[simp] lemma ds_X (i : Fin 3) : ds (MvPolynomial.X i) = 0 := by
  apply MvPolynomial.ext;intro m;apply Polynomial.ext;intro a
  rw [ds_coeff,MvPolynomial.coeff_X]
  split
  · rw [Polynomial.coeff_one];split <;> simp
  · simp

lemma ds_C (f : PA) : ds (MvPolynomial.C f) = MvPolynomial.C ((ds (MvPolynomial.C f)).coeff 0) := by
  apply MvPolynomial.ext;intro m
  by_cases hm : m = 0
  · simp [hm]
  rw [MvPolynomial.coeff_C,ite_eq_right (Ne.symm hm)]
  apply Polynomial.ext;intro a
  rw [ds_coeff,MvPolynomial.coeff_C,ite_eq_right (Ne.symm hm)]
  simp

lemma ds_fixed {w : Idx2} {l : PA} (hl : SeedBound w l) (hw : w 0 = 0) :
    ds (MvPolynomial.C l) = 0 := by
  apply MvPolynomial.ext;intro m;apply Polynomial.ext;intro a;apply MvPolynomial.ext;intro s
  change coeffAt2 (sourceHasse2 0 1 (MvPolynomial.C l)) _ _ _ = _
  rw [coeffAt2_sourceHasse2,seedCoeff_coeff_eq,MvPolynomial.coeff_C]
  have hz : (l.coeff a).coeff (s + Finsupp.single 0 1) = 0 := by
    by_contra h
    have hc := hl _ _ h 0
    simp [hw] at hc
  split <;> simp [hz]

lemma ds_ht {P : Source2} (hp : Flat P) (k : ℕ) : ht k (ds P) ≤ ht k P := by
  refine ht_le fun m i hi => ?_
  rw [ds,pre_hasse P hp,Polynomial.coeff_C_mul] at hi
  have hc := wt_bound k (right_ne_zero_of_mul hi)
  simpa using hc

lemma ds_chain (l b : PA) (P : Source2) :
    ds (tw l b P) = tw l b (ds P) +
      ds (tw l b yr) * tw l b (dy P) + ds (tw l b zr) * tw l b (dz P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [tw_C,ds_C,tw_C]
    simp [dy,dz]
  | add P Q hP hQ =>
    simp only [map_add,hP,hQ]
    ring
  | mul_X P i h =>
    simp only [map_mul,ds_mul,h,ds_X,map_zero,mul_zero,add_zero,
      Derivation.leibniz,smul_eq_mul,map_add]
    fin_cases i
    · simp only [Fin.zero_eta,Fin.reduceFinMk,dy,dz,pderiv_X]
      simp [yr,zr] <;> ring
    · simp [yr,zr,dy,dz,pderiv_X] <;> ring
    · have he : tw l b (MvPolynomial.X 2) = 0 := by simp [tw]
      simp [he,dy,dz,pderiv_X]

lemma ds_clear {w : Idx2} {l b : PA} (hl : SeedBound w l) (hb : SeedBound w b) (hw : w 0 = 0)
    (P : Source2) : ds (tw l b P) = tw l b (ds P) := by
  rw [ds_chain]
  simp only [tw_y,tw_z,map_add,ds_mul,yr,zr,ds_X,ds_fixed hl hw,ds_fixed hb hw,
    ds_fixed hl.deriv hw,ds_fixed hb.deriv hw,zero_mul,mul_zero,add_zero]

lemma lin_bound (α : L) (e : ℕ) : SeedBound 0 (lin α ^ e) := by
  simpa [baseP,line,lin] using baseP_bound 0 (line α ^ e)

lemma seed_zero (w : Idx2) : SeedBound w 0 := by simpa [baseP] using baseP_bound w 0

lemma ds_shear (α : L) (e : ℕ) (P : Source2) :
    ds (shear α e P) = shear α e (ds P) :=
  ds_clear (lin_bound α e) (seed_zero _) rfl P

lemma ds_dvd {α : L} {n : ℕ} {P : Source2} (hd : rt α^n ∣ P) : rt α^n ∣ ds P := by
  obtain ⟨P,rfl⟩ := hd
  rw [ds_mul,rt,←map_pow,ds_fixed (lin_bound α n) rfl,zero_mul,zero_add]
  exact dvd_mul_right _ _


end
end Koala7034
