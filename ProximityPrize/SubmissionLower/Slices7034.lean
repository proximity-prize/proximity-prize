import ProximityPrize.SubmissionLower.Limit7034
import ProximityPrize.SubmissionLower.Anchor25QCodimSimple
import ProximityPrize.SubmissionLower.Seal10Pole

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


abbrev JetL := LocalJet L
abbrev Ind (x : Box) := Fin (x.a+1) × Fin (x.b+1)
def index {x : Box} (i : Ind x) : Idx2 := Finsupp.equivFunOnFinite.symm ![i.1.1,i.2.1]
lemma index_inj {x : Box} : Function.Injective (index (x := x)) := by
  intro i j hij
  exact Prod.ext (Fin.ext (congrArg (fun s : Idx2 => s 0) hij))
    (Fin.ext (congrArg (fun s : Idx2 => s 1) hij))

lemma index_bound {x : Box} (i : Ind x) : RectParam x.a x.b (index i) :=
  ⟨Nat.le_of_lt_succ i.1.2,Nat.le_of_lt_succ i.2.2⟩

lemma index_exists {x : Box} {s : Idx2} (h : RectParam x.a x.b s) :
    ∃ i : Ind x, index i = s := by
  refine ⟨(⟨s 0,Nat.lt_succ_of_le h.1⟩,⟨s 1,Nat.lt_succ_of_le h.2⟩),?_⟩
  ext j;fin_cases j <;> rfl

def col (s : Idx2) : Source2 →ₗ[L] JetL := seedSlice2 s

lemma col_coeff (s : Idx2) (P : Source2) (m : Idx3) (a : ℕ) :
    ((col s P).coeff m).coeff a = coeffAt2 P m a s := jetCoeff_seedSlice2 s P m a

lemma col_ext {P Q : Source2} (h : ∀ s, col s P = col s Q) : P = Q := by
  apply MvPolynomial.ext;intro m;apply Polynomial.ext;intro a;apply MvPolynomial.ext;intro s
  exact (col_coeff s P m a).symm.trans (by rw [h,col_coeff];rfl)

def embed (s : Idx2) (Q : JetL) : Source2 :=
  MvPolynomial.C (Polynomial.C (monomial s 1)) * localJetToSource Q

lemma embed_coeff (s : Idx2) (Q : JetL) (m : Idx3) (a : ℕ) (u : Idx2) :
    coeffAt2 (embed s Q) m a u = if s = u then (Q.coeff m).coeff a else 0 := by
  simp only [coeffAt2,embed,localJetToSource,coeff_C_mul,Polynomial.coeff_C_mul,coeff_map,
    Polynomial.coe_mapRingHom,Polynomial.coeff_map]
  rw [mul_comm,C_mul_monomial,coeff_monomial,mul_one]

lemma col_embed (s u : Idx2) (Q : JetL) :
    col u (embed s Q) = if s = u then Q else 0 := by
  apply MvPolynomial.ext;intro m;apply Polynomial.ext;intro a
  rw [col_coeff,embed_coeff];split <;> simp

def Fits (x : Box) (Q : JetL) : Prop :=
  ∀ m ∈ Q.support, TriSupport x.d x.r x.r 0 m

lemma fits_col {x : Box} {P : Source2} (hp : P ∈ Rect x) (s : Idx2) : Fits x (col s P) := by
  intro m hm
  obtain ⟨a,ha⟩ := Polynomial.support_nonempty.mpr (mem_support_iff.mp hm)
  rw [Polynomial.mem_support_iff,col_coeff] at ha
  exact of_not_not fun h => ha (hp _ _ _ (fun h' => h h'.1))

lemma col_out {x : Box} {P : Source2} (hp : P ∈ Rect x) {s : Idx2}
    (hs : ¬ RectParam x.a x.b s) : col s P = 0 := by
  apply MvPolynomial.ext;intro m;apply Polynomial.ext;intro a
  rw [col_coeff,hp _ _ _ (fun h => hs h.2)]
  simp

lemma embed_mem {x : Box} {Q : JetL} (hq : Fits x Q) (i : Ind x) :
    embed (index i) Q ∈ Rect x := by
  intro m a s hs
  rw [embed_coeff];split
  · next he =>
      subst s
      rw [notMem_support_iff.mp (show m ∉ Q.support from fun h => hs ⟨hq _ h,index_bound _⟩),
        Polynomial.coeff_zero]
  · rfl

def assemble (x : Box) (R : Ind x → JetL) := ∑ i, embed (index i) (R i)

lemma col_assemble (x : Box) (R : Ind x → JetL) (i : Ind x) :
    col (index i) (assemble x R) = R i := by
  simp only [assemble,map_sum,col_embed,index_inj.eq_iff]
  simp

lemma decompose {x : Box} {P : Source2} (hp : P ∈ Rect x) :
    P = assemble x (fun i => col (index i) P) := by
  apply col_ext;intro s
  by_cases hs : RectParam x.a x.b s
  · obtain ⟨i,rfl⟩ := index_exists (x := x) hs
    rw [col_assemble]
  · rw [col_out hp hs,assemble,map_sum]
    exact (sum_eq_zero fun i _ => by
      rw [col_embed,if_neg (show index i ≠ s from fun he => hs (he ▸ index_bound i))]).symm

lemma col_factor (s : Idx2) (p : Polynomial L) (P : Source2) :
    col s (MvPolynomial.C (p.map (MvPolynomial.C : L →+* SeedPoly)) * P) =
      MvPolynomial.C p * col s P := by
  apply MvPolynomial.ext;intro m;apply Polynomial.ext;intro a
  rw [col_coeff,coeffAt2,coeff_C_mul,coeff_C_mul,Polynomial.coeff_mul,Polynomial.coeff_mul,
    coeff_sum]
  exact sum_congr rfl fun i _ => by rw [Polynomial.coeff_map,coeff_C_mul,col_coeff];rfl


end
end Koala7034
