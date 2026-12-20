import ProximityPrize.SubmissionLower.Slices7034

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

open Koala6979.Solve09.Order2Peel (seedSlice2 jetCoeff_seedSlice2)
open Koala7000.TriNodeRank (LocalTri localTrunc coeff_localTrunc localCenter localShear localOrdContact
  triOrdContact_finrank_eq)
open Koala7000.Anchor25Q (localJetToSource localCenter_comp localCenter_zero localCenter_preserves_triSupport
  fwdLocal fwdToShear shearToFwd shearToFwd_fwdToShear fwdToShear_comp_fwdLocal localTrunc_eq_zero_iff
  fwdLocal_range_finrank_eq)


def move (α : L) (e : ℕ) (Q : JetL) : JetL :=
  localCenter (-α) 0 (fwdLocal L e 0 (localCenter α 0 Q))

lemma center_C (α : L) (p : Polynomial L) : localCenter α 0 (MvPolynomial.C p) =
    MvPolynomial.C (Polynomial.aeval (Polynomial.X + Polynomial.C α) p) := by
  simp [localCenter]

lemma center_X (α : L) (i : Fin 3) : localCenter α 0 (MvPolynomial.X i) = MvPolynomial.X i := by
  fin_cases i <;> simp [localCenter]

lemma move_C (α : L) (e : ℕ) (p : Polynomial L) :
    move α e (MvPolynomial.C p) = MvPolynomial.C p := by
  rw [move,show fwdLocal L e 0 (localCenter α 0 (MvPolynomial.C p)) =
      localCenter α 0 (MvPolynomial.C p) from by simp [center_C,fwdLocal],
    localCenter_comp,neg_add_cancel,add_zero,localCenter_zero]

lemma shift_derivative (α : L) (e : ℕ) :
    Polynomial.aeval (Polynomial.X + Polynomial.C (-α))
      ((Polynomial.X ^ e : Polynomial L).derivative) = (line α ^ e).derivative := by
  simp [line,Polynomial.derivative_pow,sub_eq_add_neg]

lemma move_y (α : L) (e : ℕ) :
    move α e (MvPolynomial.X 0) = MvPolynomial.C (line α ^ e) * MvPolynomial.X 0 := by
  rw [move,center_X,show fwdLocal L e 0 (MvPolynomial.X 0) =
    MvPolynomial.C (Polynomial.X ^ e) * MvPolynomial.X 0 from by simp [fwdLocal],
    map_mul,center_C,center_X]
  simp [line,sub_eq_add_neg]

lemma move_z (α : L) (e : ℕ) : move α e (MvPolynomial.X 1) =
    MvPolynomial.C (line α ^ e) * MvPolynomial.X 1 +
      MvPolynomial.C (line α ^ e).derivative * MvPolynomial.X 0 := by
  rw [move,center_X,show fwdLocal L e 0 (MvPolynomial.X 1) =
      MvPolynomial.C (Polynomial.X ^ e) * MvPolynomial.X 1 +
      MvPolynomial.C ((Polynomial.X ^ e : Polynomial L).derivative) * MvPolynomial.X 0 from by
        simp [fwdLocal],map_add,map_mul,map_mul,center_C,center_C,center_X,center_X,shift_derivative]
  simp [line,sub_eq_add_neg]

lemma shear_local {x : Box} {Q : JetL} (hQ : Fits x Q) (α : L) (e : ℕ) :
    shear α e (localJetToSource Q) = localJetToSource (move α e Q) := by
  have hl : (line α).map (MvPolynomial.C : L →+* SeedPoly) = lin α := by simp [line,lin]
  rw [show Q = _ from Q.as_sum]
  simp only [move,map_sum]
  refine sum_congr rfl fun m hm => ?_
  have hc : m 2 = 0 := by
    have ht := hQ _ hm
    simp only [TriSupport] at ht
    omega
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by intro i;simp),Fin.prod_univ_three,hc,pow_zero,
    mul_one]
  simp only [map_mul,map_pow]
  rw [←move,←move,←move,move_C,move_y,move_z]
  simp only [localJetToSource,map_C,map_X,map_add,map_mul,Polynomial.coe_mapRingHom,
    ← Polynomial.derivative_map,Polynomial.map_pow,hl]
  simp [shear,tw,yr,zr]

lemma shear_embed {x : Box} {Q : JetL} (hQ : Fits x Q) (α : L) (e : ℕ) (s : Idx2) :
    shear α e (embed s Q) = embed s (move α e Q) := by
  rw [embed,map_mul,shear_local hQ]
  simp [embed,shear]

lemma rt_map (α : L) (n : ℕ) :
    localJetToSource (MvPolynomial.C (line α ^ n)) = rt α ^ n := by
  simp [localJetToSource,rt,lin,line]

lemma embed_div {α : L} {n : ℕ} {Q : JetL}
    (hd : MvPolynomial.C (line α ^ n) ∣ Q) (s : Idx2) :
    rt α ^ n ∣ embed s Q := by
  have hv := _root_.map_dvd localJetToSource hd
  rw [rt_map] at hv
  exact dvd_mul_of_dvd_right hv _

lemma col_div {α : L} {n : ℕ} {P : Source2}
    (hd : rt α ^ n ∣ P) (s : Idx2) : MvPolynomial.C (line α ^ n) ∣ col s P := by
  obtain ⟨P,rfl⟩ := hd
  rw [←rt_map]
  exact ⟨col s P,by rw [localJetToSource,map_C,Polynomial.coe_mapRingHom,col_factor]⟩

lemma shear_div {x : Box} {P : Source2} (hp : P ∈ Rect x) (α : L) (e n : ℕ) :
    rt α ^ n ∣ shear α e P ↔
    ∀ i : Ind x, MvPolynomial.C (line α ^ n) ∣ move α e (col (index i) P) := by
  have hu : shear α e P = assemble x (fun i => move α e (col (index i) P)) := by
    conv_lhs => rw [decompose hp,assemble,map_sum]
    exact sum_congr rfl fun i _ => shear_embed (fits_col hp _) α e _
  rw [hu]
  constructor
  · intro hd i
    simpa only [col_assemble] using col_div hd (index i)
  intro h
  exact dvd_sum fun i _ => embed_div (h i) _

lemma move_div (α : L) (e n : ℕ) (Q : JetL) :
    MvPolynomial.C (line α ^ n) ∣ move α e Q ↔
    MvPolynomial.C (Polynomial.X ^ n) ∣ fwdLocal L e 0 (localCenter α 0 Q) := by
  constructor
  · intro h
    have hv := _root_.map_dvd (localCenter α 0) h
    rw [center_C,move,localCenter_comp,add_neg_cancel,add_zero,localCenter_zero] at hv
    simpa [line] using hv
  intro h
  have hv := _root_.map_dvd (localCenter (-α) 0) h
  rw [center_C] at hv
  simpa [line,sub_eq_add_neg,move] using hv


end
end Koala7034
