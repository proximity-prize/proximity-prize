import ProximityPrize.SubmissionLower.Slices7034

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


abbrev SpanJ (x : Box) (n : ℕ) := LocalTri L n x.d x.r x.r 0
def opJ (e : ℕ) : JetL →ₐ[Polynomial L] JetL :=
  if e = 1 then localShear L else fwdLocal L e 0

def testJ (x : Box) (e n : ℕ) : SpanJ x n →ₗ[L] JetL :=
  ((localTrunc L n).comp ((opJ e).restrictScalars L).toLinearMap).domRestrict (SpanJ x n)

abbrev ResultJ (x : Box) (e n : ℕ) := Ind x → LinearMap.range (testJ x e n)

instance finite_spanJ (x : Box) (n : ℕ) : Module.Finite L (SpanJ x n) :=
  finite_localTri _ _ _ _

instance finite_testJ (x : Box) (e n : ℕ) : Module.Finite L (LinearMap.range (testJ x e n)) :=
  Module.Finite.range (testJ x e n)

def area (x : Box) := (x.a+1)*(x.b+1)
def polarRank (x : Box) (e n : ℕ) :=
  n*triCount x.d x.r x.r 0 - e*triDegreeSum x.d x.r x.r 0
def bill (x : Box) (e n : ℕ) :=
  area x * if e = 1 then triRank n x.d x.r x.r 0 else polarRank x e n

lemma result_dim (x : Box) (e n : ℕ) (h : e = 1 ∨ e*x.d+x.r ≤ n) :
    Module.finrank L (ResultJ x e n) = bill x e n := by
  change Module.finrank L (Ind x → ↥(LinearMap.range (testJ x e n))) = _
  letI : Module.Free L ↥(LinearMap.range (testJ x e n)) := Module.Free.of_divisionRing L ↥(LinearMap.range (testJ x e n))
  rw [Module.finrank_pi_fintype]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,smul_eq_mul,bill,
    area]
  by_cases he : e = 1
  · subst e
    have hop : opJ 1 = localShear L := by simp [opJ]
    rw [testJ,hop,ite_eq_left rfl]
    exact congrArg ((x.a+1)*(x.b+1)*·)
      (triOrdContact_finrank_eq L n x.d x.r x.r 0)
  · have hop : opJ e = fwdLocal L e 0 := by simp [opJ,he]
    rw [testJ,hop,ite_eq_right he]
    exact congrArg ((x.a+1)*(x.b+1)*·)
      (fwdLocal_range_finrank_eq e x.d x.r 0 n (h.resolve_left he)).2

lemma fwd_div (e n : ℕ) (P : JetL) :
    (MvPolynomial.C (Polynomial.X ^ n) ∣ opJ e P) ↔
    MvPolynomial.C (Polynomial.X ^ n) ∣ fwdLocal L e 0 P := by
  by_cases he : e = 1
  · subst e
    rw [opJ,ite_eq_left rfl,←fwdToShear_comp_fwdLocal]
    constructor
    · intro h
      have hv := _root_.map_dvd (shearToFwd L) h
      rw [shearToFwd_fwdToShear] at hv
      simpa [shearToFwd] using hv
    · intro h
      simpa [fwdToShear] using _root_.map_dvd (fwdToShear L) h
  rw [opJ,ite_eq_right he]

lemma trunc_fix {x : Box} {n : ℕ} (Q : SpanJ x n) :
    localTrunc L n Q.1 = Q.1 := by
  apply MvPolynomial.ext;intro m;apply Polynomial.ext;intro a
  rw [coeff_localTrunc];split
  · rfl
  · next ha => exact (Q.2 m a (fun h => ha h.2)).symm

lemma trunc_opJ (e n : ℕ) (P : JetL) :
    localTrunc L n (opJ e (localTrunc L n P)) = localTrunc L n (opJ e P) := by
  rw [← sub_eq_zero,←map_sub,←map_sub,localTrunc_eq_zero_iff]
  have hd : (MvPolynomial.C (Polynomial.X ^ n) : JetL) ∣ localTrunc L n P - P := by
    rw [←localTrunc_eq_zero_iff,map_sub]
    apply MvPolynomial.ext;intro m;apply Polynomial.ext;intro a
    simp only [coeff_sub,Polynomial.coeff_sub,coeff_localTrunc,MvPolynomial.coeff_zero,Finsupp.zero_apply,Polynomial.coeff_zero]
    split_ifs <;> simp
  have h := _root_.map_dvd (opJ e) hd
  rwa [show opJ e (MvPolynomial.C (Polynomial.X ^ n)) = MvPolynomial.C (Polynomial.X ^ n) from
    (opJ e).commutes _] at h


end
end Koala7034
