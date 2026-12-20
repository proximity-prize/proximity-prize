import ProximityPrize.SubmissionLower.Holes7034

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


def baseP (p : Polynomial L) := p.map (MvPolynomial.C : L →+* SeedPoly)
def markP (i : Fin 2) (p : Polynomial L) : PA :=
  Polynomial.C (MvPolynomial.X i) * baseP p
def seedI (i : Fin 2) : Idx2 := Finsupp.single i 1
def den {h : ℕ} (D : PoleData h) (i : Fin 2) : PA :=
  baseP (D.constant i) + markP i (D.slope i)
def off {h : ℕ} (D : PoleData h) (i : Fin 2) : PA := markP i (D.offset i)
def shift (w : L) : PA := Polynomial.C (MvPolynomial.C (-w))

lemma baseP_bound (w : Idx2) (p : Polynomial L) : SeedBound w (baseP p) := by
  intro i m hm
  rw [baseP,Polynomial.coeff_map] at hm
  obtain rfl : m = 0 := mem_singleton.mp (support_C_subset (mem_support_iff.mpr hm))
  simp

lemma markP_bound (i : Fin 2) (p : Polynomial L) : SeedBound (seedI i) (markP i p) := by
  intro a m hm
  rw [markP,baseP,Polynomial.coeff_C_mul,Polynomial.coeff_map,mul_comm,coeff_C_mul,MvPolynomial.coeff_X] at hm
  split at hm
  · next he => subst m;exact fun _ => le_rfl
  · simp at hm

lemma den_bound {h : ℕ} (D : PoleData h) (i : Fin 2) : SeedBound (seedI i) (den D i) := by
  intro a m hm
  rw [den,Polynomial.coeff_add,MvPolynomial.coeff_add] at hm
  by_cases hb : ((baseP (D.constant i)).coeff a).coeff m = 0
  · rw [hb,zero_add] at hm
    exact markP_bound _ _ _ _ hm
  exact baseP_bound _ _ _ _ hb

lemma off_bound {h : ℕ} (D : PoleData h) (i : Fin 2) : SeedBound (seedI i) (off D i) :=
  markP_bound i _

lemma shift_bound (w : L) : SeedBound 0 (shift w) := by
  simpa [shift,baseP] using baseP_bound 0 (Polynomial.C (-w))

lemma one_bound : SeedBound 0 1 := by simpa [baseP] using baseP_bound 0 1

lemma baseP_map (p : Polynomial L) (f : Fin 2 → L) :
    (baseP p).map (MvPolynomial.aeval f).toRingHom = p := by
  rw [baseP,Polynomial.map_map,
    show (MvPolynomial.aeval f).toRingHom.comp (MvPolynomial.C : L →+* SeedPoly) = RingHom.id L by
      ext c;simp,Polynomial.map_id]

lemma markP_map (i : Fin 2) (p : Polynomial L) (f : Fin 2 → L) :
    (markP i p).map (MvPolynomial.aeval f).toRingHom = Polynomial.C (f i) * p := by
  rw [markP,Polynomial.map_mul,baseP_map,Polynomial.map_C]
  simp

lemma den_unit {h : ℕ} {D : PoleData h} {u : Hole} (hu : u ∈ holes D) :
    ¬lin u.2 ∣ den D u.1 := by
  intro hd
  have hv := _root_.map_dvd (Polynomial.mapRingHom
    (MvPolynomial.aeval (fun _ : Fin 2 => (0 : L))).toRingHom) hd
  rw [Polynomial.coe_mapRingHom,den,Polynomial.map_add,baseP_map,markP_map,map_zero,zero_mul,add_zero] at hv
  have he : line u.2 ∣ D.constant u.1 := by simpa [line,lin] using hv
  exact (line_prime _).not_isUnit ((D.determinant u.1).isUnit_of_dvd' (dvd_mul_of_dvd_right he _) (hole_div hu))

lemma hole_node {h : ℕ} {D : PoleData h} {u : Hole} (hu : u ∈ holes D)
    {z : K} {S : Polynomial K} (hr : MarkResidues D z S) :
    AtNode u.2 (mult D u) (den D u.1) (off D u.1) z S := by
  have hd : (den D u.1).map (evalSeedAt z) = residueAt D u.1 (seedPair z u.1) := by
    rw [evalSeedAt,den,Polynomial.map_add,baseP_map,markP_map];rfl
  have ho : (off D u.1).map (evalSeedAt z) = Polynomial.C (seedPair z u.1) * D.offset u.1 :=
    markP_map _ _ _
  constructor
  · rw [hd]
    exact fun he => (line_prime _).not_isUnit ((hr u.1).1.isUnit_of_dvd' he (hole_div hu))
  rw [hd,ho]
  exact (hole_dvd hu).trans (hr u.1).2

lemma shift_node {z : K} {S : Polynomial K} {α w : L} (h : (liftPoly S).eval α = w) :
    AtNode α 1 1 (shift w) z S := by
  constructor
  · rw [Polynomial.map_one]
    exact fun h => (line_prime α).not_isUnit (isUnit_of_dvd_one h)
  rw [pow_one,line,Polynomial.dvd_iff_isRoot,Polynomial.IsRoot,Polynomial.map_one,one_mul,
    shift,Polynomial.map_C,Polynomial.eval_add,Polynomial.eval_C,h]
  simp [evalSeedAt]

lemma one_unit (α : L) : ¬lin α ∣ 1 :=
  fun h => (Polynomial.prime_X_sub_C (MvPolynomial.C α : SeedPoly)).not_isUnit (isUnit_of_dvd_one h)


end
end Koala7034
