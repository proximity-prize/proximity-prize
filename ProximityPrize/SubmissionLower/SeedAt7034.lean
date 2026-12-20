import ProximityPrize.SubmissionLower.SpatialDer7034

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


lemma cancel_power {z : K} {S : Polynomial K} {α : L} {l : PA} {n : ℕ}
    (hu : ¬ line α ∣ l.map (evalSeedAt z)) (d : ℕ) {Q : Source2}
    (hd : line α ^ n ∣ evalAt2 (MvPolynomial.C l ^ d * Q) z S) :
    line α ^ n ∣ evalAt2 Q z S := by
  rw [Koala6971.Order2.evalAt2_mul,← map_pow,Koala6971.Order2.evalAt2_C,
    Polynomial.map_pow] at hd
  exact (line_prime α).pow_dvd_of_dvd_mul_left _ (fun h => hu ((line_prime α).dvd_of_dvd_pow h)) hd

lemma AtNode.ds_at {α : L} {e n : ℕ} {l b : PA} {z : K} {S : Polynomial K}
    (h : AtNode α e l b z S) {P : Source2} {x : Box} (hp : P ∈ Rect x) (hz : evalAt2 P z S = 0)
    (hd : line α ^ n ∣ evalAt2 (ds (tw l b (encode x l b P))) z S) :
    line α ^ n ∣ evalAt2 (ds P) z S := by
  rw [tw_encode _ _ hp,ds_mul,Koala6971.Order2.evalAt2_add,Koala6971.Order2.evalAt2_mul,
    hz,mul_zero,zero_add] at hd
  exact cancel_power h.unit _ hd

lemma AtNode.ds_clean {α : L} {e n : ℕ} {l b : PA} {z : K} {S : Polynomial K}
    (h : AtNode α e l b z S) {w : Idx2} (hl : SeedBound w l) (hb : SeedBound w b)
    (hw : w 0 = 0) {P : Source2} {x : Box} (hp : P ∈ Rect x) (hz : evalAt2 P z S = 0)
    (hv : rt α^n ∣ shear α e (encode x l b P)) :
    line α ^ n ∣ evalAt2 (ds P) z S := by
  apply h.ds_at hp hz
  rw [ds_clear hl hb hw]
  apply shear_dvd h.hit
  rw [←ds_shear]
  exact ds_dvd hv

lemma AtNode.ds_pole {α : L} {e n : ℕ} {l b : PA} {z : K} {S : Polynomial K}
    (h : AtNode α e l b z S) {P : Source2} {x : Box} (hp : P ∈ Rect x) (hz : evalAt2 P z S = 0)
    (hv : rt α^n ∣ shear α e (encode x l b P)) :
    line α ^ (n-(e+1)) ∣ evalAt2 (ds P) z S := by
  apply h.ds_at hp hz
  rw [ds_chain,Koala6971.Order2.evalAt2_add,Koala6971.Order2.evalAt2_add,
      Koala6971.Order2.evalAt2_mul,Koala6971.Order2.evalAt2_mul]
  have h1 := ds_dvd hv
  rw [ds_shear] at h1
  exact dvd_add (dvd_add ((pow_dvd_pow _ (Nat.sub_le _ _)).trans (shear_dvd h.hit h1))
      (dvd_mul_of_dvd_right (shear_dvd h.hit (dy_shear hv)) _))
    (dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega)).trans (shear_dvd h.hit (dz_shear hv))) _)

def saved {h : ℕ} (D : PoleData h) (ν : Hole → ℕ) (u : Hole) :=
  ν u - if u.1 = 0 then mult D u + 1 else 0
def saves {h : ℕ} (D : PoleData h) (ν : Hole → ℕ) := ∑ u ∈ holes D, saved D ν u
def lam {h : ℕ} (x : Box) (P : Source2) (D : PoleData h) :=
  ht (131071+h) P - saves D (valP x P D)

structure Good {h : ℕ} (P : Source2) (D : PoleData h) (w : I → L)
    (z : K) (S : Polynomial K) (A : Finset I) : Prop extends Mark D w z S A where
  zero : evalAt2 P z S = 0
  regular : evalAt2 (ds P) z S ≠ 0

lemma order_on_good {h : ℕ} {D : PoleData h} (hd : separated D)
    {x : Box} {P : Source2} (hp : P ∈ Rect x) {z : K} {S : Polynomial K} {w : I → L} {A : Finset I}
    (hm : Good P D w z S A) :
    (∑ j ∈ A, valO x P w j) + saves D (valP x P D) ≤ ht (131071+h) P := by
  apply le_trans _ ((eval_bound (by omega) (flat_hasse (rect_iff.mp hp).1 0 1)
    z S hm.degree).trans (ds_ht (rect_iff.mp hp).1 _))
  apply total_order hd hm.regular A (r := saved D (valP x P D))
  · intro j hj
    have ha := shift_node (z := z) (hm.hit j hj)
    exact ha.ds_clean one_bound (shift_bound _) rfl hp hm.zero (order_dvd x _ 1 _)
  · intro u hu
    have ha := hole_node hu hm.residues
    have hv : rt u.2 ^ valP x P D u ∣ shear u.2 (mult D u) (encode x (den D u.1) (off D u.1) P) :=
      order_dvd _ _ _ _
    rw [saved]
    split
    · exact ha.ds_pole hp hm.zero hv
    · next hn =>
        rw [Nat.sub_zero]
        exact ha.ds_clean (den_bound D _) (off_bound D _) (by simp [seedI,hn,Ne.symm hn]) hp hm.zero hv


end
end Koala7034
