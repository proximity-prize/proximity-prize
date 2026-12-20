import ProximityPrize.SubmissionLower.TwoSeed7034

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
  evalSeedAt evalAt2 evalAt2_mul evalAt2_add evalAt2_C sourceHasse2 coeffAt2_sourceHasse2 seedCoeff_coeff_eq forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triLayerCount triCount
  triDegreeSum triIndexSum triDegSqSum triRank LocalJet)
open Koala7000.Plucker (jetMon3 triSupportFinset mem_triSupportFinset card_triSupportFinset
  sum_deg_triSupportFinset sum_idx_triSupportFinset sum_degSq_triSupportFinset sourceCoeff2
  forward2Gen sourceHasse2Gen coeff_sourceHasse2Gen SingleSeedSlice SimplePoleKer
  singleLift TriWeightedAmbient triWeightedEligible)
open Koala7000.Anchor25Q (localVal t_pow_dvd_forward2Gen_iff IsPrimitiveX IsOnePole toPoly4 ofPoly4
  isOnePole_ofPoly4 toPoly4_ofPoly4 ofPoly4_toPoly4 gauss_lemma_onePole)
open scoped Polynomial

abbrev intoBase := algebraMap (Polynomial L) BaseField

def pairEval (z : K) (S : Polynomial K) : Fin 4 → BaseField :=
  ![intoBase (Polynomial.C (seedPair z 1)),intoBase (liftPoly S),
    intoBase (liftPoly S).derivative,intoBase (Polynomial.C (seedPair z 0))]

private lemma pair_thaw (z : K) (S : Polynomial K) (Q : FourX) :
    eval (pairEval z S) (MvPolynomial.map intoBase Q) = intoBase (evalAt2 (thaw Q) z S) := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    rw [thaw,eval₂Hom_C,RingHom.comp_apply,Polynomial.coe_mapRingHom,evalAt2_C,
      Polynomial.map_map,map_C,eval_C]
    have h : (evalSeedAt z).comp MvPolynomial.C = RingHom.id L := by
      ext a
      simp [evalSeedAt]
    rw [h,Polynomial.map_id]
  | add p q hp hq => rw [map_add,map_add,map_add,evalAt2_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,evalAt2_mul,map_mul,hp]
    congr 1
    fin_cases i <;> simp [thaw,evalAt2,evalSeedAt,pairEval]

lemma pair_eval (z : K) (S : Polynomial K) {P : Source2} (h : Flat P) :
    eval (pairEval z S) (toBase P) = intoBase (evalAt2 P z S) := by
  rw [toBase,RingHom.comp_apply,pair_thaw,thaw_pre h]

private lemma map_seed_power (n : ℕ) (z : L) :
    intoBase (Polynomial.C (z ^ n)) = intoBase (Polynomial.C z) ^ n := by
  rw [map_pow,map_pow]

lemma pair_label {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) (γ : K) :
    pairEval (M.label γ) (F.scalar γ) = labelJet M F γ := by
  unfold pairEval
  have he : intoBase (Polynomial.C (seedPair (M.label γ) 1)) =
      (jetPoint M F γ 3)^p7000 := map_seed_power p7000 (algebraMap K L (M.label γ))
  rw [he]
  rfl

lemma toBase_eval {h A : ℕ} {u del} (M : P1.ModelAt h u del) {Γ : Finset K}
    (F : P1.FamilyAt A M Γ) (γ : K) {P : Source2} (hp : Flat P) :
    eval (labelJet M F γ) (toBase P) = intoBase (evalAt2 P (M.label γ) (F.scalar γ)) := by
  rw [← pair_label,pair_eval _ _ hp]

lemma flat_hasse {P : Source2} (hp : Flat P) (i : Fin 2) (j : ℕ) :
    Flat (sourceHasse2 i j P) := by
  intro e he
  by_contra hne
  have h0 : P.coeff e = 0 := notMem_support_iff.mp (fun h => hne (hp _ h))
  apply mem_support_iff.mp he
  apply Polynomial.ext;intro a;apply MvPolynomial.ext;intro u
  change coeffAt2 (sourceHasse2 i j P) e a u = 0
  rw [coeffAt2_sourceHasse2]
  simp [coeffAt2,h0]

lemma pre_hasse (P : Source2) (hp : Flat P) (j : ℕ) (m : Idx4) :
    (pre (sourceHasse2 0 j P)).coeff m =
    Polynomial.C (((m 3+j).choose j : ℕ) : L) * (pre P).coeff (m + Finsupp.single 3 j) := by
  have he : vars (m+Finsupp.single 3 j) = vars m := by ext i;fin_cases i <;> simp [vars]
  have hu : seeds (m+Finsupp.single 3 j) = seeds m + Finsupp.single 0 j := by
    ext i;fin_cases i <;> simp [seeds]
  apply Polynomial.ext
  intro a
  rw [Polynomial.coeff_C_mul,coeff_pre (flat_hasse hp _ _),coeff_pre hp,he,hu,coeffAt2_sourceHasse2,seedCoeff_coeff_eq]
  rfl

lemma toBase_hasse {P : Source2} (hp : Flat P) (j : ℕ) :
    toBase (sourceHasse2 0 j P) = hasseZ4 j (toBase P) := by
  ext m
  rw [coeff_hasseZ4,toBase,RingHom.comp_apply,RingHom.comp_apply,coeff_map,coeff_map,
    pre_hasse P hp,map_mul]
  simp

end
end Koala7034
