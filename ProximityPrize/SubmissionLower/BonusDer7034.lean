import ProximityPrize.SubmissionLower.Saving7034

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

open Koala7000.Anchor25Q (sourceHasse2_zero_one_eq_pderiv)


def lower (x : Box) (i : Fin 3) : Box :=
  ⟨x.d - 1,x.r - (if i = 1 then 1 else 0),x.a,x.b⟩
def debit (k : ℕ) (i : Fin 3) := if i = 1 then k-1 else k

lemma pd_nonzero {i : Fin 3} {P : Source2} {e : Idx3} {a : ℕ} {s : Idx2}
    (hn : coeffAt2 (MvPolynomial.pderiv i P) e a s ≠ 0) :
    coeffAt2 P (e+Finsupp.single i 1) a s ≠ 0 := by
  rw [coeffAt2,coeff_pderiv,mul_comm] at hn
  have he : (↑(e i)+1 : PA) =
      Polynomial.C (MvPolynomial.C (↑(e i)+1 : L)) := by simp
  rw [he,Polynomial.coeff_C_mul,coeff_C_mul] at hn
  exact right_ne_zero_of_mul hn

lemma pd_mem {i : Fin 3} (hi : i ≠ 2) {P : Source2} {x : Box} (hp : P ∈ Rect x) :
    MvPolynomial.pderiv i P ∈ Rect (lower x i) := by
  intro e a s h
  by_contra hn
  have hc : TriSupport x.d x.r x.r 0 (e+Finsupp.single i 1) ∧ RectParam x.a x.b s :=
    of_not_not (fun h0 => pd_nonzero hn (hp _ _ _ h0))
  apply h
  fin_cases i <;> simp [lower,TriSupport] at hc hi ⊢ <;> exact ⟨by omega,hc.2⟩

lemma pd_ht {P : Source2} {x : Box} (k : ℕ) {i : Fin 3} (hi : i ≠ 2)
    (hp : P ∈ Rect x) (hn : MvPolynomial.pderiv i P ≠ 0) :
    ht k (MvPolynomial.pderiv i P) + debit k i ≤ ht k P := by
  have hf := (rect_iff.mp (pd_mem hi hp)).1
  obtain ⟨m,hm,he⟩ := exists_mem_eq_sup _ (support_nonempty.mpr (spatial_ne hf hn)) (Finsupp.weight (wt k))
  rw [mem_support_iff,spatial_coeff,coeff_pre hf] at hm
  have hc := wt_bound k (coeff_key (rect_iff.mp hp).1 (pd_nonzero hm)).2
  change (spatialize (MvPolynomial.pderiv i P)).support.sup (Finsupp.weight (wt k)) + debit k i ≤ _
  rw [he,wt_formula]
  change m 4 + (vars (first4 m)+Finsupp.single i 1 : Idx3) 0*k +
    (vars (first4 m)+Finsupp.single i 1 : Idx3) 1*(k-1) ≤ ht k P at hc
  fin_cases i <;> simp [vars,first4,debit,Nat.succ_mul] at hi hc ⊢ <;> omega

lemma no_z {P : Source2} {x : Box} (hp : P ∈ Rect x) (hx : x.r = 0) : dz P = 0 := by
  apply MvPolynomial.ext;intro e
  rw [dz,coeff_pderiv]
  have hne : e+Finsupp.single 1 1 ∉ P.support := by
    intro h
    have ht := (supp_rect hp h).2.2
    simp [hx] at ht
  rw [notMem_support_iff.mp hne,zero_mul]
  rfl

lemma no_zz {P : Source2} {x : Box} (hp : P ∈ Rect x) (hx : x.r = 1) : dz (dz P) = 0 :=
  no_z (pd_mem (i := 1) (by decide) hp) (by simp [lower,hx])

lemma dz_ne {P : Source2} (hf : Flat P) (hx : (box (toBase P)).r = 1) : dz P ≠ 0 := by
  intro hz
  have hr : P ∈ Rect (box (toBase P)) := rect_iff.mpr ⟨hf,le_rfl⟩
  let x := box (toBase P)
  have h0 : P ∈ Rect ⟨x.d,0,x.a,x.b⟩ := by
    intro e a s hh
    by_contra hn
    have hc : TriSupport x.d x.r x.r 0 e ∧ RectParam x.a x.b s :=
      of_not_not fun h => hn (hr _ _ _ h)
    have he : e 1 = 1 := by
      have hr1 : x.r = 1 := hx
      simp only [TriSupport] at hc hh
      apply Nat.le_antisymm (by omega)
      by_contra! hl
      exact hh ⟨by omega,hc.2⟩
    let m := e - Finsupp.single (1 : Fin 3) 1
    have hle : Finsupp.single (1 : Fin 3) 1 ≤ e := Finsupp.single_le_iff.mpr he.ge
    have hh1 : m 1 = 0 := by simp [m,he]
    have ht := congrArg (fun Q : Source2 => Q.coeff m) hz
    change (MvPolynomial.pderiv 1 P).coeff m = 0 at ht
    rw [coeff_pderiv,show m + Finsupp.single 1 1 = e from tsub_add_cancel_of_le hle,
      hh1,Nat.cast_zero,zero_add,mul_one] at ht
    exact hn (by simp [coeffAt2,ht])
  have hy := (rect_iff.mp h0).2
  rw [Box.le_iff] at hy
  have h : (box (toBase P)).r ≤ 0 := hy.2.1
  omega

def third (P : Source2) := dy (dy (dz P))
lemma third_mem {x : Box} {P : Source2} (hp : P ∈ Rect x) :
    third P ∈ Rect (lower (lower (lower x 1) 0) 0) :=
  pd_mem (i := 0) (by decide) (pd_mem (i := 0) (by decide) (pd_mem (i := 1) (by decide) hp))

lemma third_ht {x : Box} {P : Source2} (hp : P ∈ Rect x) (hn : third P ≠ 0) (k : ℕ) :
    ht k (third P) + 3*k ≤ ht k P + 1 := by
  have h₁ : dz P ≠ 0 := fun hz => hn (by simp [third,hz])
  have h₂ : dy (dz P) ≠ 0 := fun hz => hn (by simp [third,hz])
  have h := pd_mem (i := 1) (by decide) hp
  have hu := pd_ht k (i := 1) (by decide) hp h₁
  have hv := pd_ht k (i := 0) (by decide) h h₂
  have hw := pd_ht k (i := 0) (by decide) (pd_mem (i := 0) (by decide) h) hn
  simp only [debit,Fin.reduceEq,ite_true,ite_false,dy,dz,third] at hu hv hw ⊢
  omega


end
end Koala7034
