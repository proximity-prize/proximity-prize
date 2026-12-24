import ProximityPrize.SubmissionLower.SeedAt7034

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


def cushion {h : ℕ} (D : PoleData h) (u : Hole) := if u.1 = 0 then 2*mult D u else 0

lemma cushion_total {h : ℕ} (D : PoleData h) : ∑ u ∈ holes D, cushion D u = 2*h := by
  rw [holes,sum_sigma,Fin.sum_univ_two]
  simp [cushion,←Finset.mul_sum,mult_sum]

lemma pay_saves {h : ℕ} (D : PoleData h) (ν : Hole → ℕ) :
    ∑ u ∈ holes D, ν u ≤ saves D ν + 2*h := by
  have he : saves D ν + 2*h = ∑ u ∈ holes D, (saved D ν u + cushion D u) := by
    rw [sum_add_distrib,cushion_total,saves]
  rw [he]
  apply sum_le_sum
  intro u hu
  have hm := mult_pos hu
  simp only [saved,cushion]
  split <;> omega

lemma savings_bound {h : ℕ} (D : PoleData h) (P : Source2) {x : Box} (hx : 1 ≤ x.r) (hd : x.r ≤ x.d) :
    saves D (valP x P D)+2*h ≤ 2*h*dep x := by
  calc
    _ = ∑ u ∈ holes D, (saved D (valP x P D) u + cushion D u) := by
      rw [sum_add_distrib,cushion_total,saves]
    _ ≤ ∑ u ∈ holes D, mult D u*dep x := by
      refine sum_le_sum fun u hu => ?_
      have hm := mult_pos hu
      have hs := Nat.le_mul_of_pos_left x.r hm
      have hv := valP_le x P D u
      have hd' := Nat.mul_le_mul_left (mult D u) (show 1 ≤ x.d by omega)
      have hr := Nat.mul_le_mul_left (mult D u-1) hx
      simp only [Nat.sub_mul,one_mul,mul_one] at hr
      rw [Nat.mul_one] at hd'
      simp only [saved,cushion,dep,mul_add]
      split <;> omega
    _ = _ := by rw [←sum_mul,mult_total]

def startAt (x : Box) := 126479*x.d+9184-9185*x.r

lemma lam_lower {h : ℕ} (D : PoleData h) {P : Source2} {x : Box} (hp : Prim P)
    (hx : box (toBase P) = x) (hr : 1 ≤ x.r) (hd : x.r ≤ x.d) (hh : h ≤ 4592) :
    startAt x ≤ lam x P D := by
  have h1 := ht_lower (k := 131071+h) (by omega) hp.1 (prim_ne hp)
  rw [hx] at h1
  have h2 := savings_bound D P hr hd
  have h3 := Nat.mul_le_mul_right (x.d+2*(x.r-1)) hh
  rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_sub_left_distrib,
    Nat.mul_sub_left_distrib,mul_one,mul_one] at h3
  have h4 := Nat.mul_le_mul_left (2*h) hr
  rw [Nat.mul_one] at h4
  simp only [dep,Nat.mul_add,mul_assoc,mul_left_comm h 2] at h1 h2 h3 h4
  rw [Nat.mul_comm x.d h,Nat.mul_comm x.d 131071] at h1
  unfold startAt lam
  omega

lemma lam_upper {h : ℕ} (D : PoleData h) (x : Box) (P : Source2) :
    lam x P D ≤ ht (131071+h) P := Nat.sub_le _ _

lemma good_bounds {h : ℕ} {D : PoleData h} (hd : separated D)
    {x : Box} {P : Source2} (hp : P ∈ Rect x) {z : K} {S : Polynomial K} {w : I → L} {A : Finset I}
    (hm : Good P D w z S A) :
    (∑ j ∈ A, valO x P w j) ≤ lam x P D ∧
    lam x P D + saves D (valP x P D) = ht (131071+h) P := by
  have hh := order_on_good hd hp hm
  unfold lam
  omega

def Active {h : ℕ} (P : Source2) (D : PoleData h) (w : I → L) : Prop :=
  ∃ z S A, Good P D w z S A

lemma partner_active {h s c g : ℕ} {D : PoleData h} (hd : separated D)
    {x y : Box} {P : Source2} (hp : Prim P) (hx : box (toBase P) = x) {w : I → L}
    (ha : Active P D w) (hu : Usable x y s c g h (lam x P D) (valO x P w)) :
    ∃ Q ∈ Rect y, ¬ toBase P ∣ toBase Q ∧ ∀ z S A, Good P D w z S A → evalAt2 Q z S = 0 := by
  obtain ⟨z₀,S₀,A₀,hm₀⟩ := ha
  have hpx : P ∈ Rect x := rect_iff.mpr ⟨hp.1,hx.le⟩
  have he := (good_bounds hd hpx hm₀).2
  have hsum := pay_saves D (valP x P D)
  obtain ⟨Q,hq,hn,hh⟩ := contact_partner hd hp hx w hu (by omega)
  exact ⟨Q,hq,hn,fun z S A hm => hh z S A hm.toMark hm.zero (good_bounds hd hpx hm).1⟩


end
end Koala7034
