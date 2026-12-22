import ProximityPrize.SubmissionLower.Volume7034
import ProximityPrize.SubmissionLower.Far7000Chart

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

lemma nonzero_row {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (hlo : 3695 ≤ h) (hhi : h ≤ 4431) {x : Box} {m g : ℕ}
    (hd : x.d < K1.p) (hv : Profitable x m g) :
    ∃ P ∈ rectComplete Crt word (dims x m) (room h m g) (sides x), P ≠ 0 := by
  let s := dims x m
  let W := room h m g
  let U := sides x
  obtain ⟨hw,_,_,hgain⟩ := hv h hlo hhi
  have hr := rectRankFloor (by omega : 0 < h) (by omega)
    (hhi.trans_lt (by decide)) Crt word s W U (le_refl _) hd hw (le_refl _) (le_refl _)
  by_contra! h0
  have hz (t : ℕ) (ht : t ∈ range (W+1)) : rectEvaluated Crt word s t U = ⊥ := by
    apply bot_unique
    apply Submodule.span_le.mpr
    rintro _ ⟨Q,hQ,rfl⟩
    have hmem : Q ∈ rectComplete Crt word s W U :=
      ⟨K1_14_1.complete_mono Crt word rfl rfl rfl le_rfl (Nat.le_of_lt_succ (mem_range.mp ht)) hQ.1,hQ.2⟩
    rw [h0 Q hmem,map_zero]
    exact Submodule.zero_mem _
  have hsum : (∑ t ∈ range (W+1), Module.finrank FX (rectEvaluated Crt word s t U)) = 0 :=
    Finset.sum_eq_zero fun t ht => by rw [hz t ht];simp
  rw [hsum,add_zero] at hr
  exact (not_le_of_gt hgain) hr

def wordAt {u del} (M : P1.ModelAt 35523 u del) (i : I) : L := algebraMap K L (M.word i)

lemma marks {u del} (M : P1.ModelAt 35523 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178846 M Γ) {γ : K} (hγ : γ ∈ Γ) :
    (liftPoly (F.scalar γ)).natDegree ≤ 131071 + M.overhead.toNat ∧
    ∃ hits : Finset I, 178846 ≤ hits.card ∧
      ∀ i ∈ hits, (liftPoly (F.scalar γ)).eval (nodeL i) = wordAt M i := by
  constructor
  · have hm := (F.mark γ hγ).scalar_degree
    rw [liftPoly,Polynomial.natDegree_map]
    rcases hm with h0 | hle
    · simp [h0]
    · have hk_val : (P1.k : ℤ) - 1 = 131071 := by decide
      omega
  refine ⟨(F.mark γ hγ).bad.support,(F.mark γ hγ).bad.agreement,?_⟩
  intro i hi
  dsimp only [liftPoly,nodeL,wordAt]
  rw [Polynomial.eval_map_apply,(F.mark γ hγ).scalar_hits i hi]

lemma row_zero {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    (hnode : ∀ i k, (D.block i).eval (nodeL k) ≠ 0)
    {s : Shape} {W g : ℕ} {Q : Source} (hq : Q ∈ complete Crt word s W)
    (hw : W+2*h*g < s.m * 178846)
    (z : K) (S : Polynomial K) (hres : MarkResidues D z S)
    (hdeg : (liftPoly S).natDegree ≤ 131071+h)
    (hits : Finset I) (hcard : 178846 ≤ hits.card)
    (hhits : ∀ i ∈ hits, (liftPoly S).eval (nodeL i) = word i)
    (j : ℕ) (hj : j ≤ g) : evalAt2 (sourceHasse2 0 j (row Q)) z S = 0 := by
  have hq' : cleared D 0 j Q ∈ complete Crt word s (W+2*h*j) :=
    ⟨⟨K1_14_1_3.ambient_cleared D hq.1.1 0 j,K1_14_1_3_1.proof h D word s Q hq.1.2 0 j⟩,
      K1_14_1_3_2.proof h D Crt s Q hq.2 0 j⟩
  have hv := P0_10_1.contact_vanish Crt word hnode z S hres hdeg hits hcard hhits s
    (W+2*h*j) ((Nat.add_le_add_left (Nat.mul_le_mul_left _ hj) W).trans_lt hw)
    (centerEval (cleared D 0 j Q)) (Submodule.subset_span ⟨_,hq',rfl⟩)
  rw [composed_center,composed_clear] at hv
  exact (mul_eq_zero.mp ((map_eq_zero_iff _ (IsFractionRing.injective (Polynomial L) FX)).mp hv)).resolve_left
    (pow_ne_zero _ (D.monic 0).ne_zero)

theorem initial {u del} (M : P1.ModelAt 35523 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178846 M Γ) (hlo : 3695 ≤ M.overhead) (hhi : M.overhead ≤ 4431)
    {x : Box} {m g : ℕ} (hd : x.d < K1.p) (hv : Profitable x m g) :
    ∃ p : Poly4, p ≠ 0 ∧ box p ≤ x ∧
      (∀ γ ∈ Γ, ZeroAt (labelJet M F γ) g p) ∧ LastHeight M p := by
  obtain ⟨D,⟨Crt⟩,hnode,hres⟩ := Lower6960.Far7000PoleChart.of_family M F
  let h := M.overhead.toNat
  have h0 : 3695 ≤ h := by omega
  have h1 : h ≤ 4431 := by omega
  obtain ⟨Q,hQ,hn⟩ := nonzero_row Crt (wordAt M) h0 h1 hd hv
  have hp := row_ne hn
  have hf := row_flat Q
  have hwt : row Q ∈ Weighted x (131071+h) (room h m g + (x.d+x.r)*(2*h)+1) :=
    row_ambient (s := dims x m) (U := sides x) ⟨hQ.1.1.1,hQ.2⟩
  have hb := (rect_iff.mp (weighted_rect hwt)).2
  obtain ⟨_,hw,hmax,_⟩ := hv h h0 h1
  refine ⟨toBase (row Q),toBase_ne hf hp,hb,?_,?_⟩
  · intro γ hγ j hj
    obtain ⟨hg,hits,hs,hg'⟩ := marks M F hγ
    have hh := row_zero Crt (wordAt M) hnode hQ.1 hw (M.label γ) (F.scalar γ)
      (hres _ hγ) hg hits hs hg' j hj
    rw [← toBase_hasse hf,toBase_eval M F γ (flat_hasse hf _ _),hh,map_zero]
  · intro P hP hdv
    change ht (131071+h) P ≤ 4600000
    have hx := (ht_pow_le (by omega) hP hwt hp hdv).trans_le hmax
    omega

theorem primary_exists {u del} (M : P1.ModelAt 35523 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178846 M Γ) (hlo : 3695 ≤ M.overhead) (hhi : M.overhead ≤ 4431) :
    Nonempty (Primary M F) := by
  obtain ⟨p,np,bp,vp,_⟩ := initial M F hlo hhi (x := bound1) (by decide) volume1
  obtain ⟨q,nq,bq,vq,_⟩ := initial M F hlo hhi (x := bound2) (by decide) volume2
  obtain ⟨r,nr,br,vr,h⟩ := initial M F hlo hhi (x := bound6) (by decide) volume6
  exact ⟨⟨p,q,r,np,nq,nr,bp,bq,br,(fun γ hγ => by simpa [hasseZ4_zero] using vp _ hγ 0 le_rfl),
    vq,vr,h⟩⟩

end
end Koala7034
