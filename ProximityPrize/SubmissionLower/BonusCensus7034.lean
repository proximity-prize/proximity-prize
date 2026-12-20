import ProximityPrize.SubmissionLower.Affine7034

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


def high (v : ℕ) : ℕ := if 3 ≤ v then 1 else 0
def points (A : Finset I) (v : I → ℕ) (j : I) : ℕ := if j ∈ A then v j - 1 else high (v j)

def HighPaid (v : I → ℕ) (h l : ℕ) : Prop :=
  ∃ A : Finset I, 178963 ≤ A.card ∧ (∑ j ∈ A, high (v j)) + 393213 ≤ l+2*h+1

def LowPaid (v : I → ℕ) (l : ℕ) : Prop :=
  ∃ A : Finset I, 178963 ≤ A.card ∧ (∑ j, points A v j) + 131071 ≤ l+1

def allowance {h : ℕ} (D : PoleData h) (u : Hole) := if u.1 = 0 then 0 else mult D u

lemma allowance_sum {h : ℕ} (D : PoleData h) : ∑ u ∈ holes D, allowance D u = h := by
  rw [holes,sum_sigma,Fin.sum_univ_two];simp [allowance,mult_sum]

lemma savings_low {h : ℕ} (D : PoleData h) (ν : Hole → ℕ) :
    saves D ν ≤ (∑ u ∈ holes D, (ν u - mult D u)) + h := by
  calc
    _ ≤ ∑ u ∈ holes D, (ν u - mult D u + allowance D u) := by
      refine sum_le_sum fun u hu => ?_
      unfold allowance saved;split <;> omega
    _ = _ := by rw [sum_add_distrib,allowance_sum]

lemma savings_high {h : ℕ} (D : PoleData h) (ν : Hole → ℕ) :
    saves D ν ≤ (∑ u ∈ holes D, (ν u - 3*mult D u)) + 5*h := by
  have hv := savings_low D ν
  have hg : (∑ u ∈ holes D, (ν u - mult D u)) ≤
      (∑ u ∈ holes D, (ν u - 3*mult D u)) + 4*h := by
    calc
      _ ≤ ∑ u ∈ holes D, (ν u - 3*mult D u + 2*mult D u) := sum_le_sum fun _ _ => by omega
      _ = _ := by rw [sum_add_distrib,←mul_sum,mult_total];ring
  omega

lemma ord_zz {x : Box} (hr : x.r = 1) {P : Source2} (hp : P ∈ Rect x) (w : L) :
    dz (dz (encode x 1 (shift w) P)) = 0 :=
  no_zz (encode_mem one_bound (shift_bound w) hp) (by simpa only [widen_r] using hr)

lemma high_counted {h : ℕ} {D : PoleData h} (hd : separated D) {x : Box}
    {P : Source2} (hp : P ∈ Rect x) (hr : x.r = 1) {z : K} {S : Polynomial K} {w : I → L}
    {A : Finset I} (hm : Good P D w z S A) (hne : evalAt2 (third P) z S ≠ 0) :
    HighPaid (valO x P w) h (lam x P D) := by
  refine ⟨A,hm.size,?_⟩
  have h0 : third P ≠ 0 := fun hz => hne (by rw [hz];exact map_zero (value z _ _))
  have hu := eval_bound (by omega) (rect_iff.mp (third_mem hp)).1 z S hm.degree
  have hc := third_ht hp h0 (131071+h)
  have ht := total_order hd hne A (v := fun j => high (valO x P w j))
    (r := fun u => valP x P D u - 3*mult D u)
  have ho : ∀ j ∈ A, line (nodeL j) ^ high (valO x P w j) ∣ evalAt2 (third P) z S := by
    intro j hj
    unfold high
    split
    · next hv =>
        have ha := shift_node (z := z) (hm.hit j hj)
        apply ha.third_at hp (ord_zz hr hp _)
        rw [pow_one]
        exact high_third (ord_zz hr hp _) ((pow_dvd_pow _ hv).trans (order_dvd _ _ _ _))
    · rw [pow_zero];exact one_dvd _
  have hpole : ∀ u ∈ holes D, line u.2 ^ (valP x P D u - 3*mult D u) ∣ evalAt2 (third P) z S := by
    intro u hu
    have hz := no_zz (encode_mem (den_bound D u.1) (off_bound D u.1) hp) (by rw [widen_r,hr])
    exact (hole_node hu hm.residues).third_at hp hz (third_dvd hz (order_dvd _ _ _ _))
  have hh := ht ho hpole
  have hs := savings_high D (valP x P D)
  have he := (good_bounds hd hp hm).2
  omega

lemma low_counted {h : ℕ} {D : PoleData h} (hd : separated D) {x : Box}
    {P : Source2} (hp : P ∈ Rect x) (hx : x.d = 4) (hr : x.r = 1)
    {z : K} {S : Polynomial K} {w : I → L}
    {A : Finset I} (hm : Good P D w z S A) (hf : third P = 0)
    (hne : evalAt2 (dz P) z S ≠ 0) : LowPaid (valO x P w) (lam x P D) := by
  refine ⟨A,hm.size,?_⟩
  have h0 : dz P ≠ 0 := fun hz => hne (by rw [hz];exact map_zero (value z _ _))
  have hu := eval_bound (by omega) (rect_iff.mp (pd_mem (i := 1) (by decide) hp)).1 z S hm.degree
  have hc := pd_ht (131071+h) (i := 1) (by decide) hp h0
  simp only [debit,ite_true] at hc
  have ht := total_order hd hne univ (v := points A (valO x P w))
    (r := fun u => valP x P D u - mult D u)
  have ho : ∀ j ∈ (univ : Finset I), line (nodeL j) ^ points A (valO x P w) j ∣ evalAt2 (dz P) z S := by
    intro j _
    rw [points]
    split
    · next hj =>
        exact (shift_node (z := z) (hm.hit j hj)).dz_at hp (dz_shear (order_dvd x _ _ _))
    · unfold high
      split
      · next hv =>
          rw [pow_one]
          exact high_unmatched hx hr hp hf ((pow_dvd_pow _ hv).trans (order_dvd x _ 1 _)) z S
      · rw [pow_zero];exact one_dvd _
  have hpole : ∀ u ∈ holes D, line u.2 ^ (valP x P D u - mult D u) ∣ evalAt2 (dz P) z S :=
    fun u hu => (hole_node hu hm.residues).dz_at hp (dz_shear (order_dvd _ _ _ _))
  have hh := ht ho hpole
  have hs := savings_low D (valP x P D)
  have he := (good_bounds hd hp hm).2
  unfold dz at *
  omega


end
end Koala7034
