import ProximityPrize.SubmissionLower.LocalCost7034
import ProximityPrize.SubmissionLower.Centered7034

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


lemma fits_spanJ {x : Box} {n : ℕ} (Q : SpanJ x n) : Fits x Q.1 := by
  intro m hm
  obtain ⟨a,ha⟩ := Polynomial.support_nonempty.mpr (mem_support_iff.mp hm)
  exact of_not_not fun h => (Polynomial.mem_support_iff.mp ha)
    (Q.2 m a (fun h' => h h'.1))

lemma Fits.center {x : Box} {P : JetL} (hp : Fits x P) (α : L) : Fits x (localCenter α 0 P) :=
  localCenter_preserves_triSupport α 0 hp

lemma Fits.trunc {x : Box} {P : JetL} (hp : Fits x P) (n : ℕ) :
    localTrunc L n P ∈ SpanJ x n := by
  intro m a h
  rw [coeff_localTrunc];split
  · next ha =>
      have hz : m ∉ P.support := fun hm => h ⟨hp _ hm,ha⟩
      rw [notMem_support_iff.mp hz,Polynomial.coeff_zero]
  · rfl

def coordJ (x : Box) (α : L) (n : ℕ) (i : Ind x) : Rect x →ₗ[L] SpanJ x n where
  toFun Q := ⟨localTrunc L n (localCenter α 0 (col (index i) Q.1)),
    ((fits_col Q.2 _).center α).trunc n⟩
  map_add' P Q := by apply Subtype.ext;simp only [Submodule.coe_add,map_add]
  map_smul' c P := by
    apply Subtype.ext
    simp only [Submodule.coe_smul_of_tower,map_smul,RingHom.id_apply]

def takeJ (x : Box) (α : L) (e n : ℕ) : Rect x →ₗ[L] ResultJ x e n :=
  LinearMap.pi fun i => (testJ x e n).rangeRestrict.comp (coordJ x α n i)

lemma takeJ_onto (x : Box) (α : L) (e n : ℕ) : Function.Surjective (takeJ x α e n) := by
  intro R
  choose Q hQ using (fun i => (R i).2)
  let f : Ind x → JetL := fun i => localCenter (-α) 0 (Q i).1
  have h : assemble x f ∈ Rect x := by
    exact Submodule.sum_mem _ fun i _ => embed_mem ((fits_spanJ (Q i)).center (-α)) i
  refine ⟨⟨assemble x f,h⟩,?_⟩
  funext i
  apply Subtype.ext
  change testJ x e n (coordJ x α n i ⟨_,h⟩) = (R i).1
  rw [←hQ i]
  refine congrArg (testJ x e n) (Subtype.ext ?_)
  change localTrunc L n (localCenter α 0 (col (index i) (assemble x f))) = (Q i).1
  rw [col_assemble]
  simp only [f,localCenter_comp,add_neg_cancel,add_zero,localCenter_zero,trunc_fix]

lemma takeJ_ker (x : Box) (α : L) (e n : ℕ) (P : Rect x) :
    takeJ x α e n P = 0 ↔ rt α ^ n ∣ shear α e P.1 := by
  rw [shear_div P.2,funext_iff]
  refine forall_congr' fun i => ?_
  rw [Subtype.ext_iff,move_div]
  change localTrunc L n (opJ e (localTrunc L n (localCenter α 0 (col (index i) P.1)))) = 0 ↔ _
  rw [trunc_opJ,localTrunc_eq_zero_iff,fwd_div]


end
end Koala7034
