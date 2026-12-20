import ProximityPrize.SubmissionLower.Weight7034
import ProximityPrize.SubmissionLower.R6960RescueSourceReceipt2
import ProximityPrize.SubmissionLower.R6960HelperPrefix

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

def row : Source →+* Source2 :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

lemma row_monomial (i j : ℕ) (c : Polynomial SeedPoly) :
    row (Polynomial.monomial j (Polynomial.monomial i c)) =
      monomial (Finsupp.single 0 i + Finsupp.single 1 j) c := by
  rw [row,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_monomial,Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_monomial,MvPolynomial.X_pow_eq_monomial,MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.C_mul_monomial,monomial_mul]
  simp

lemma coeff_row (P : Source) (e : Idx3) :
    (row P).coeff e = if e 2 = 0 then (P.coeff (e 1)).coeff (e 0) else 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,MvPolynomial.coeff_add,hp,hq,Polynomial.coeff_add,Polynomial.coeff_add];split <;> simp
  | monomial j a =>
    induction a using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add,map_add,MvPolynomial.coeff_add,hp,hq,Polynomial.coeff_add,Polynomial.coeff_add]
      split <;> simp
    | monomial i c =>
      rw [row_monomial,coeff_monomial,Polynomial.coeff_monomial]
      have he : Finsupp.single 0 i + Finsupp.single 1 j = e ↔ i = e 0 ∧ j = e 1 ∧ e 2 = 0 := by
        constructor
        · intro h;rw [← h];simp
        · rintro ⟨h1,h2,h3⟩
          ext k;fin_cases k <;> simp [h1,h2,h3]
      simp only [he]
      by_cases h1 : i = e 0 <;> by_cases h2 : j = e 1 <;>
        by_cases h3 : e 2 = 0 <;> simp [h1,h2,h3,Polynomial.coeff_monomial]

lemma row_flat (P : Source) : Flat (row P) := by
  intro e he
  by_contra h
  exact (mem_support_iff.mp he) (by rw [coeff_row,ite_eq_right_iff.mpr (fun hn => (h hn).elim)])

lemma row_ne {P : Source} (hp : P ≠ 0) : row P ≠ 0 := by
  intro h0
  apply hp
  apply Polynomial.ext;intro j;apply Polynomial.ext;intro i
  have h := coeff_row P (jetMon3 i j 0)
  rw [h0,ite_eq_left (by rfl)] at h
  exact h.symm

lemma row_hasse (P : Source) (k : ℕ) :
    row (sourceHasse 0 k P) = sourceHasse2 0 k (row P) := by
  apply MvPolynomial.ext;intro e
  apply Polynomial.ext;intro a;apply MvPolynomial.ext;intro s
  change _ = coeffAt2 _ _ _ _
  rw [coeffAt2_sourceHasse2,coeff_row,coeff_row]
  split
  · simp [sourceHasse]
  · simp

lemma row_eval (P : Source) (z : K) (S : Polynomial K) :
    evalAt2 (row P) z S = composed (seedPair z) (liftPoly S) P := by
  let R := liftPoly S
  let ev : Source2 →+* Polynomial L :=
    eval₂Hom (Polynomial.mapRingHom (evalSeedAt z)) ![R,R.derivative,hasse2 R]
  have he : ev.comp row = composed (seedPair z) R := by
    apply evalThree_ext
    · intro c
      simp [ev,row,composed,evalSeedAt,MvPolynomial.aeval_eq_eval]
    · simp [ev,row,composed]
    · simp [ev,row,composed]
    · simp [ev,row,composed]
  exact RingHom.congr_fun he P

lemma composed_clear {h : ℕ} (D : PoleData h) (P : Source) (k : ℕ) (z : K) (S : Polynomial K) :
    composed (seedPair z) (liftPoly S) (cleared D 0 k P) =
      D.block 0 ^ (2*k) * evalAt2 (sourceHasse2 0 k (row P)) z S := by
  rw [cleared,map_mul,← row_hasse,row_eval]
  congr 1
  generalize D.block 0 ^ (2*k) = B
  induction B using Polynomial.induction_on' with
  | add p q hp hq => simp only [sourceX,Polynomial.map_add,map_add] at *;rw [hp,hq]
  | monomial i c =>
    rw [sourceX,Polynomial.map_monomial,← Polynomial.C_mul_X_pow_eq_monomial,
      map_mul,map_mul,map_pow,map_pow,← Polynomial.C_mul_X_pow_eq_monomial]
    simp [jetConstant,composed,evalThree]

lemma row_ambient {h W : ℕ} {s : Shape} {U : Fin 2 → ℕ} {P : Source}
    (hp : P ∈ rectAmbient h s W U) :
    row P ∈ Weighted ⟨s.B,s.J,U 0,U 1⟩ (131071+h) (W+(s.B+s.J)*(2*h)+1) := by
  intro e a u hn
  by_contra he
  rw [coeffAt2,coeff_row] at he
  split at he
  case isFalse => simp at he
  next hzero =>
    have h : trueEligible h s W (e 1) (e 0) a u := of_not_not (fun h0 => he (hp.1 _ _ _ _ h0))
    have hU := hp.2 (e 1) (e 0) a u he
    apply hn
    simp only [triWeightedEligible,TriSupport,RectParam,grade2,jetOrder2,hzero,add_zero,mul_zero]
    exact ⟨⟨h.1,h.2.1,le_rfl,h.2.1⟩,⟨hU 0,hU 1⟩,by have := h.2.2.2;omega⟩

end
end Koala7034
