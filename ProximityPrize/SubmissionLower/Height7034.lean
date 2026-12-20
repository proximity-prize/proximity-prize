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

/-- The two-seed, first-derivative problem has four variables over L[X].
Transferring to the existing four-variable Gauss lemma changes their roles. -/
def monoX (P : Source2) : Source2 := ofPoly4 (pre P)
def Prim (P : Source2) : Prop := Flat P ∧ IsPrimitiveX (monoX P)

lemma prim_ne {P : Source2} (hp : Prim P) : P ≠ 0 := by
  rintro rfl
  exact hp.2.1 (by simp [monoX])

lemma exists_prim {p : Poly4} (hp : p ≠ 0) :
    ∃ (P : Source2) (c : BaseField), c ≠ 0 ∧ Prim P ∧ toBase P = MvPolynomial.C c * p := by
  obtain ⟨P,c,hc,h1,h2,h3⟩ := Koala7000.Cascade26A.exists_primitive_source2_of_poly4 hp
  refine ⟨thaw (toPoly4 P),c,hc,⟨flat_thaw _,?_⟩,?_⟩
  · rw [monoX,pre_thaw,ofPoly4_toPoly4 h1]
    exact h2
  · rw [toBase,RingHom.comp_apply,pre_thaw]
    exact h3

lemma scal_box (p : Poly4) {c : BaseField} (hc : c ≠ 0) :
    box (MvPolynomial.C c * p) = box p := by
  have h : box (MvPolynomial.C c) = ⟨0,0,0,0⟩ := by
    apply le_antisymm
    · refine box_le fun m hm => ?_
      obtain rfl : m = 0 := mem_singleton.mp (support_C_subset hm)
      exact ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩
    · simp [Box.le_iff]
  by_cases hp : p = 0
  · rw [hp,mul_zero]
  rw [box_mul (C_ne_zero.mpr hc) hp,h]
  simp

lemma gauss {P Q : Source2} (hp : Prim P) (hq : Flat Q)
    (hd : toBase P ∣ toBase Q) : ∃ B : Source2, Flat B ∧ Q = P*B := by
  have hd' : MvPolynomial.map (algebraMap (Polynomial L) BaseField) (toPoly4 (monoX P)) ∣
      MvPolynomial.map (algebraMap (Polynomial L) BaseField) (toPoly4 (monoX Q)) := by
    rw [monoX,monoX,toPoly4_ofPoly4,toPoly4_ofPoly4];exact hd
  obtain ⟨B,hB,he⟩ := gauss_lemma_onePole (isOnePole_ofPoly4 _) (isOnePole_ofPoly4 _) hp.2 hd'
  refine ⟨thaw (toPoly4 B),flat_thaw _,?_⟩
  have h := congrArg (fun S => thaw (toPoly4 S)) he
  simp only [map_mul,toPoly4_ofPoly4,thaw_pre hp.1,thaw_pre hq] at h
  exact h

def spatialize : Source2 →+* MvPolynomial (Fin 5) L := toPoly5.comp (ofPoly4.comp pre)

abbrev Idx5 := Fin 5 →₀ ℕ
def first4 (m : Idx5) : Idx4 := Finsupp.equivFunOnFinite.symm ![m 0,m 1,m 2,m 3]
def withX (m : Idx4) (i : ℕ) : Idx5 := Finsupp.equivFunOnFinite.symm ![m 0,m 1,m 2,m 3,i]

lemma first4_withX (m : Idx4) (i : ℕ) : first4 (withX m i) = m := by
  ext j;fin_cases j <;> rfl

lemma spatial_coeff (P : Source2) (m : Idx5) :
    (spatialize P).coeff m = ((pre P).coeff (first4 m)).coeff (m 4) := by
  rw [spatialize,RingHom.comp_apply,RingHom.comp_apply,coeff_toPoly5 (isOnePole_ofPoly4 _)]
  have h := coeff_toPoly4 (isOnePole_ofPoly4 (pre P)) (first4 m) (m 4)
  rw [toPoly4_ofPoly4] at h
  exact h.symm

lemma spatial_ne {P : Source2} (hf : Flat P) (hp : P ≠ 0) : spatialize P ≠ 0 := by
  rw [spatialize,RingHom.comp_apply,RingHom.comp_apply]
  refine toPoly5_ne_zero (isOnePole_ofPoly4 (pre P)) ?_
  intro h
  have h' := congrArg (fun S => thaw (toPoly4 S)) h
  simp only [toPoly4_ofPoly4,thaw_pre hf,map_zero] at h'
  exact hp h'

def wt (k : ℕ) : Fin 5 → ℕ := ![0,k,k-1,0,1]

def ht (k : ℕ) (P : Source2) := weightedTotalDegree (wt k) (spatialize P)

lemma wt_formula (k : ℕ) (m : Idx5) :
    Finsupp.weight (wt k) m = m 4 + m 1*k + m 2*(k-1) := by
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by intro i;simp),Fin.sum_univ_five]
  simp [wt]
  omega

lemma ht_mul (k : ℕ) {P Q : Source2} (hf : Flat P) (hg : Flat Q) (hp : P ≠ 0) (hq : Q ≠ 0) :
    ht k (P*Q) = ht k P + ht k Q := by
  rw [ht,map_mul,weightedTotalDegree_mul _ _ _ (spatial_ne hf hp) (spatial_ne hg hq)]
  rfl

lemma Flat.pow {P : Source2} (hp : Flat P) (n : ℕ) : Flat (P ^ n) := by
  induction n with
  | zero => rw [pow_zero];exact Flat.C 1
  | succ n ih => rw [pow_succ];exact ih.mul hp

lemma ht_pow (k : ℕ) {P : Source2} (hf : Flat P) (hp : P ≠ 0) (n : ℕ) :
    ht k (P^n) = n * ht k P := by
  induction n with
  | zero => simp [ht,weightedTotalDegree]
  | succ n ih =>
    rw [pow_succ,ht_mul k (hf.pow _) hf (pow_ne_zero _ hp) hp,ih,Nat.succ_mul]

lemma wt_bound (k : ℕ) {P : Source2} {m : Idx4} {i : ℕ}
    (hm : ((pre P).coeff m).coeff i ≠ 0) : i + m 1*k + m 2*(k-1) ≤ ht k P := by
  have hx : withX m i ∈ (spatialize P).support := by
    rw [mem_support_iff,spatial_coeff,first4_withX];exact hm
  have hw := Finset.le_sup (f := Finsupp.weight (wt k)) hx
  rw [wt_formula] at hw
  exact hw

lemma ht_le {k H : ℕ} {P : Source2}
    (h : ∀ m i, ((pre P).coeff m).coeff i ≠ 0 → i + m 1*k + m 2*(k-1) ≤ H) :
    ht k P ≤ H := by
  refine Finset.sup_le fun m hm => ?_
  rw [wt_formula]
  rw [mem_support_iff,spatial_coeff] at hm
  exact h _ _ hm

lemma pre_mem_iff (P : Source2) (m : Idx4) :
    m ∈ (pre P).support ↔ m ∈ (toBase P).support := by
  rw [toBase,RingHom.comp_apply,support_map_of_injective _ (IsFractionRing.injective (Polynomial L) BaseField)]

lemma coeff_key {P : Source2} (hf : Flat P) {e : Idx3} {a : ℕ} {u : Idx2}
    (hn : coeffAt2 P e a u ≠ 0) :
    e 2 = 0 ∧ ((pre P).coeff (combine e u)).coeff a ≠ 0 := by
  have h0 : e 2 = 0 := hf e (mem_support_iff.mpr (by
    intro h;apply hn;simp [coeffAt2,h]))
  have h1 : vars (combine e u) = e := by ext i;fin_cases i <;> first | rfl | exact h0.symm
  have h2 : seeds (combine e u) = u := by ext i;fin_cases i <;> rfl
  refine ⟨h0,?_⟩
  rw [coeff_pre hf,h1,h2]
  exact hn

end
end Koala7034
