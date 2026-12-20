import ProximityPrize.SubmissionLower.Rows7034
import ProximityPrize.SubmissionLower.Top7034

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

open K1_14 (Shape FX Jet shapeSum)
open K1_14_1 (Source trueEligible coeffAt ambient complete centerEval jetConstant rawWidthCond)
open K1_14_1_2 (evalThree composed composed_center evalThree_ext)
open K1_14_1_3 (sourceHasse seedCoeff cleared mapCoeffs_coeff sourceX)
open KoalaRect (rectComplete rectEvaluated rectAmbient area rectDebit)
open P1_7_1 (nodeRows groupedPoleMoment)

open P1_7_1_3 (evaluate evaluate_eq grouped_bound momentEstimate)
open P1_7_1_2 (six_nodeRows sixPerNode)
open KoalaRect (rectRankFloor)

def dims (x : Box) (m : ℕ) : Shape := ⟨m,x.d,x.r,x.a+x.b⟩
def sides (x : Box) : Fin 2 → ℕ := ![x.a,x.b]
def room (h m g : ℕ) : ℕ := m*179050 - 2*h*g - 1
def rawSum (s : Shape) (h W : ℕ) :=
  shapeSum s (fun q j => W+1+j-q*(131071-h))

def foldShape (s : Shape) (f : ℕ → ℕ → ℕ) : ℕ :=
  evaluate (fun q => evaluate (f q) (min q s.J+1)) (s.B+1)

lemma shape_fold (s : Shape) (f : ℕ → ℕ → ℕ) : shapeSum s f = foldShape s f := by
  simp [shapeSum,foldShape,evaluate_eq]

lemma rawSum_identity (s : Shape) (h W : ℕ) (hw : rawWidthCond h s W) :
    rawSum s h W + (131071-h)*foldShape s (fun q _ => q) =
    (W+1)*foldShape s (fun _ _ => 1) + foldShape s (fun _ j => j) := by
  rw [← shape_fold,← shape_fold,← shape_fold]
  simp only [rawSum,shapeSum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun j hj => ?_
  have h0 := hw q (Nat.le_of_lt_succ (mem_range.mp hq)) j (Nat.le_of_lt_succ (mem_range.mp hj))
  rw [Nat.mul_comm (131071-h),Nat.mul_one]
  omega

def Profitable (x : Box) (m g : ℕ) : Prop :=
  ∀ h : ℕ, 3323 ≤ h → h ≤ 3951 →
  let s := dims x m
  let W := room h m g
  let U := sides x
  rawWidthCond h s W ∧ W+2*h*g < m*179050 ∧ W+(s.B+s.J)*(2*h)+1 ≤ 32200000 ∧
  rectDebit h (nodeRows s) (groupedPoleMoment s.B s.J) U < area U * rawSum s h W

lemma profitable_of {x : Box} {m g R Q I0 N L0 : ℕ}
    (hR : foldShape (dims x m) (fun _ _ => 1) = R)
    (hQ : foldShape (dims x m) (fun q _ => q) = Q)
    (hI : foldShape (dims x m) (fun _ j => j) = I0)
    (hsm : 2*x.r ≤ m) (hms : m+x.r ≤ x.d+1)
    (hN : 262144 * sixPerNode (m-2*x.r) x.r = 6*N)
    (hL : momentEstimate x.d x.r = L0)
    (hgood : ∀ h : ℕ, 3323 ≤ h → h ≤ 3951 →
      let W := room h m g
      let a := (x.a+1)*(x.b+1)
      x.d*(131071-h) ≤ W+1 ∧ W+2*h*g < m*179050 ∧
      W+(x.d+x.r)*(2*h)+1 ≤ 32200000 ∧
      a*N + h*(x.a+x.b+2)*L0 + a*((131071-h)*Q) < a*((W+1)*R + I0)) :
    Profitable x m g := by
  intro h hlo hhi
  let W := room h m g
  let U := sides x
  let s := dims x m
  obtain ⟨hd,hu,hv,hf⟩ := hgood h hlo hhi
  have hw : rawWidthCond h s W := by
    intro q hq j _
    exact (Nat.mul_le_mul_right _ hq).trans (hd.trans (Nat.le_add_right _ _))
  refine ⟨hw,hu,hv,?_⟩
  have hn : nodeRows s = N :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6) ((six_nodeRows s hsm hms).trans hN)
  have hm : groupedPoleMoment s.B s.J ≤ L0 := (grouped_bound _ _).trans hL.le
  have he := rawSum_identity s h W hw
  change rawSum s h W + (131071-h)*foldShape (dims x m) _ =
    (W+1)*foldShape (dims x m) _ + foldShape (dims x m) _ at he
  rw [hQ,hR,hI] at he
  change area U * N + h*(U 0+U 1+2)*L0 + area U*((131071-h)*Q) <
    area U*((W+1)*R + I0) at hf
  rw [← he,Nat.mul_add (area U)] at hf
  have hx := Nat.lt_of_add_lt_add_right hf
  change rectDebit h (nodeRows s) (groupedPoleMoment s.B s.J) U < area U * rawSum s h W
  rw [rectDebit,hn]
  exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _ hm) _) hx


lemma volume1 : Profitable bound1 85 0 := by
  refine profitable_of (R := 2862) (Q := 186642) (I0 := 35568) (N := 19674169344) (L0 := 5774377)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide +kernel) ?_
  intro h hlo hhi
  simp only [room,bound1]
  omega

lemma volume2 : Profitable bound2 95 1 := by
  refine profitable_of (R := 3555) (Q := 259280) (I0 := 49300) (N := 27270840320) (L0 := 8956669)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide +kernel) ?_
  intro h hlo hhi
  simp only [room,bound2]
  omega

lemma volume7 : Profitable bound7 155 6 := by
  refine profitable_of (R := 9457) (Q := 1129940) (I0 := 217168) (N := 117480882176) (L0 := 63235028)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide +kernel) ?_
  intro h hlo hhi
  simp only [room,bound7]
  omega

end
end Koala7034
