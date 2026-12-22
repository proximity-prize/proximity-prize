import ProximityPrize.SubmissionLower.BonusOrd7034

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


lemma shift_undo {x : Box} {P : Source2} (hp : P ∈ Rect x) (b : PA) :
    tw 1 (-b) (tw 1 b P) = P := by
  rw [rebuild x hp,map_sum,map_sum]
  refine sum_congr rfl fun m _ => ?_
  have hy : tw 1 (-b) (tw 1 b yr) = yr := by simp
  have hz : tw 1 (-b) (tw 1 b zr) = zr := by simp
  simp only [map_mul,map_pow,tw_C,hy,hz]

lemma small_coeff (n : ℕ) (hn : n ≤ 2) : (↑n + 1 : PA) ≠ 0 := by
  have hu := char_unit (n+1) (by omega) (by exact lt_of_le_of_lt (show n+1 ≤ 3 by omega) (by decide : 3 < K1.p))
  intro hz
  have h0 := congrArg (MvPolynomial.C (σ := Fin 3)) hz
  simp only [map_add,map_natCast,map_one,map_zero] at h0
  apply hu.ne_zero
  rw [Nat.cast_add,Nat.cast_one];exact h0

lemma affine_cap {x : Box} (hd : x.d ≤ 3) (hr : x.r = 0) {P : Source2}
    (hp : P ∈ Rect x) (hf : dy (dy P) = 0) {m : Idx3} (hm : m ∈ P.support) : m 0 ≤ 1 := by
  obtain ⟨_,h1,h2⟩ := supp_rect hp hm
  by_contra! h
  let i : Idx3 := Finsupp.single 0 1
  let n := m-i-i
  have hi : i ≤ m := Finsupp.single_le_iff.mpr (by omega)
  have hi' : i ≤ m-i := Finsupp.single_le_iff.mpr (by simp [i];omega)
  have hn : n 0 + 2 = m 0 := by simp [n,i];omega
  have hc := congrArg (fun Q : Source2 => Q.coeff n) hf
  change (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 P)).coeff n = 0 at hc
  rw [coeff_pderiv,coeff_pderiv,
    show n + Finsupp.single 0 1 = m-i from tsub_add_cancel_of_le hi',tsub_add_cancel_of_le hi] at hc
  exact mul_ne_zero (mul_ne_zero (mem_support_iff.mp hm)
    (small_coeff _ (by simp [i];omega))) (small_coeff _ (by omega)) hc

lemma affine_lift {x : Box} (hd : x.d ≤ 3) (hr : x.r = 0) {P : Source2}
    (hp : P ∈ Rect x) (hf : dy (dy P) = 0) (α : L) :
    P = shear α 1 P + (yr-rt α*yr)*shear α 1 (dy P) := by
  rw [P.as_sum,map_sum,map_sum,map_sum,Finset.mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun m hm => ?_
  have he := affine_cap hd hr hp hf hm
  obtain ⟨he2,_,he1⟩ := supp_rect hp hm
  have hz : m 1 = 0 := by omega
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by intro i;simp),Fin.prod_univ_three,he2,hz,
    pow_zero,pow_zero,mul_one,mul_one]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with h | h
  · simp [h,dy,shear]
  · simp [h,dy,shear,yr,pderiv_mul,tw,rt]
    ring

lemma high_unmatched {x : Box} (hx : x.d ≤ 4) (hr : x.r = 1) {P : Source2} (hp : P ∈ Rect x)
    (hf : third P = 0) {α w : L} (hv : rt α ^ 3 ∣ shear α 1 (encode x 1 (shift w) P))
    (z : K) (S : Polynomial K) :
    line α ∣ evalAt2 (dz P) z S := by
  let Q := encode x 1 (shift w) P
  have hm : Q ∈ Rect x := by
    simpa only [widen_zero] using encode_mem one_bound (shift_bound w) hp
  have hz := no_zz hm hr
  have he : tw 1 (shift w) Q = P := by simp [Q,tw_encode _ _ hp]
  have he' : Q = tw 1 (-shift w) P := by rw [←he];exact (shift_undo hm _).symm
  have hc : third Q = 0 := by rw [he',third_tw (no_zz hp hr),hf,map_zero,mul_zero]
  have hq : rt α ∣ dz Q := by
    rw [affine_lift (x := lower x 1) (by simp [lower]; omega) (by simp [lower,hr])
      (pd_mem (i := 1) (by decide) hm) hc α]
    exact dvd_add (high_first hv) (dvd_mul_of_dvd_right (high_second hz hv) _)
  have hd := _root_.map_dvd (tw 1 (shift w)) hq
  rw [rt,tw_C] at hd
  rw [←he,dz_tw,map_one,one_mul]
  change line α ∣ value z (liftPoly S) (hasse2 (liftPoly S)) _
  have hu := _root_.map_dvd (value z (liftPoly S) (hasse2 (liftPoly S))) hd
  rwa [value_C,lin_map] at hu


end
end Koala7034
