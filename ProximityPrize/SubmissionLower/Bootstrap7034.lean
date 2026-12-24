import ProximityPrize.SubmissionLower.BonusCensus7034
import ProximityPrize.SubmissionLower.Primary7034
import ProximityPrize.SubmissionLower.Top7034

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

open Koala7024.Contact (Factors factors_exist)
open Koala7000.Cascade26A (CancelZ cancelZ_scale hasseZ4_mul_one)


/-- For degree three and rank one, the smallest values of lam
    occur only in the upper part of the height interval. -/
lemma height_of_short_lam {h : ℕ} (D : PoleData h) {P : Source2} {x : Box}
    (hp : Prim P) (hx : box (toBase P) = x) (hd : x.d = 3) (hr : x.r = 1)
    (hl : lam x P D < 381932) : 3760 ≤ h := by
  have h₁ := ht_lower (k := 131071+h) (by omega) hp.1 (prim_ne hp)
  rw [hx,hd,hr] at h₁
  have h₂ := savings_bound D P (x := x) (by omega) (by omega)
  rw [dep,hd,hr] at h₂
  change saves D (valP x P D) + 2*h ≤ 2*h*4 at h₂
  unfold lam at hl
  omega

structure CaseData (x : Box) (h l : ℕ) (v : I → ℕ) : Prop where
  small_box : x ≤ small
  pos : 1 ≤ x.r
  rd : x.r ≤ x.d
  hmin : 3738 ≤ h
  hmax : h ≤ 4657
  lmin : startAt x ≤ l
  lmax : l ≤ 4600000
  shortHeight : x.d = 3 → x.r = 1 → l < 381932 → 3760 ≤ h
  cap : ∀ j, v j ≤ dep x
  paid : ∃ A : Finset I, 178798 ≤ A.card ∧ ∑ j ∈ A, v j ≤ l
  bonus : x.d ≤ 4 → x.r = 1 → HighPaid v h l ∨ LowPaid v l

def Table : Prop := ∀ (x : Box) (h l : ℕ) (v : I → ℕ), CaseData x h l v →
  ∃ (y : Box) (s c g : ℕ), Usable x y s c g h l v ∧ Rates x y

def Output {h : ℕ} (P : Source2) (D : PoleData h) (w : I → L) (y : Box) : Prop :=
  ∃ Q ∈ Rect y, ¬ toBase P ∣ toBase Q ∧ ∀ z S A, Good P D w z S A → evalAt2 Q z S = 0

lemma escape {h : ℕ} {D : PoleData h} {P : Source2} {w : I → L}
    (hno : ¬Output P D w small) (hr : 1 ≤ (box (toBase P)).r)
    {y : Box} (hy : y ≤ small) (hyr : y.r = 0) {Q : Source2}
    (hq : Q ∈ Rect y) (hn : Q ≠ 0) :
    ∃ z S A, Good P D w z S A ∧ evalAt2 Q z S ≠ 0 := by
  by_contra! hv
  apply hno
  refine ⟨Q,rect_mono hq hy,?_,hv⟩
  intro hd
  have hx := (box_dvd (toBase_ne (rect_iff.mp hq).1 hn) hd).trans (rect_iff.mp hq).2
  rw [Box.le_iff] at hx
  omega

lemma get_output {h : ℕ} {D : PoleData h} (hd : separated D) (w : I → L)
    (hlo : 3738 ≤ h) (hhi : h ≤ 4657) (htab : Table) {P : Source2} (hp : Prim P)
    (hr : 1 ≤ (box (toBase P)).r) (hb : box (toBase P) ≤ small) (hw : ht (131071+h) P ≤ 4600000) :
    ∃ y : Box, (y = small ∨ Rates (box (toBase P)) y) ∧ Output P D w y := by
  by_cases hno : Output P D w small
  · exact ⟨small,Or.inl rfl,hno⟩
  let x := box (toBase P)
  have hpx : P ∈ Rect x := rect_iff.mpr ⟨hp.1,le_rfl⟩
  have hrd : x.r ≤ x.d := Box.rd _
  obtain ⟨z,S,A,hm,_⟩ := escape hno hr (y := ⟨0,0,0,0⟩) (by simp [Box.le_iff]) rfl (rect_one _) one_ne_zero
  have hv : CaseData x h (lam x P D) (valO x P w) := by
    refine ⟨hb,hr,hrd,hlo,hhi,lam_lower D hp rfl hr hrd hhi,(lam_upper _ _ _).trans hw,
      height_of_short_lam D (x := x) hp rfl,
      valO_le _ _ _,⟨A,hm.size,(good_bounds hd hpx hm).1⟩,?_⟩
    intro hd4 hr1
    by_cases hz : third P = 0
    · have hcap : lower x 1 ≤ small := by
        have hc : x ≤ small := hb
        simp [Box.le_iff,small,lower,hr1] at hc ⊢
        omega
      obtain ⟨z',S',A',hg,he⟩ := escape hno hr hcap (by simp [lower,hr1])
        (pd_mem (i := 1) (by decide) hpx) (dz_ne hp.1 hr1)
      exact Or.inr (low_counted hd hpx hd4 hr1 hg hz he)
    · have hcap : lower (lower (lower x 1) 0) 0 ≤ small := by
        have hc : x ≤ small := hb
        simp [Box.le_iff,small,lower,hr1] at hc ⊢
        omega
      obtain ⟨z',S',A',hg,he⟩ := escape hno hr hcap (by simp [lower,hr1]) (third_mem hpx) hz
      exact Or.inl (high_counted hd hpx hr1 hg he)
  obtain ⟨y,s,c,g,hu,hp'⟩ := htab _ _ _ _ hv
  exact ⟨y,Or.inr hp',partner_active hd hp rfl ⟨z,S,A,hm⟩ hu⟩

theorem last_of_table {u del} (M : P1.ModelAt 35619 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178798 M Γ) (hlo : 3738 ≤ M.overhead) (hhi : M.overhead ≤ 4657)
    (htab : Table) : LastStep M F := by
  obtain ⟨D,_,hnode,hres⟩ := Lower6960.Far7000PoleChart.of_family M F
  intro P hp _ hm hb hw
  obtain ⟨y,hprice,Q,hq,hdiv,hzero⟩ :=
    get_output (D := D) hnode (wordAt M) (by omega) (by omega) htab hp hm.2 hb hw
  obtain ⟨hf,hy⟩ := rect_iff.mp hq
  refine ⟨toBase Q,hdiv,?_,?_⟩
  · rcases hprice with rfl|h
    · exact Or.inl hy
    exact Or.inr ⟨y,hy,h⟩
  intro γ hγ hv hz
  obtain ⟨hdeg,A,hA,hh⟩ := marks M F hγ
  rw [toBase_eval M F γ hp.1] at hv
  rw [←toBase_hasse hp.1,toBase_eval M F γ (flat_hasse hp.1 _ _)] at hz
  have hg : Good P D (wordAt M) (M.label γ) (F.scalar γ) A := by
    refine ⟨⟨hres γ hγ,hdeg,hA,hh⟩,?_,?_⟩
    · exact IsFractionRing.injective (Polynomial L) BaseField (hv.trans (map_zero intoBase).symm)
    · intro h;exact hz (by rw [h,map_zero])
  rw [toBase_eval M F γ hf,hzero _ _ _ hg,map_zero]

theorem close_table {u del} (M : P1.ModelAt 35619 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178798 M Γ) (hlo : 3738 ≤ M.overhead) (hhi : M.overhead ≤ 4657)
    (htab : Table) : Γ.card ≤ 268620000000000000 := by
  obtain ⟨C⟩ := primary_exists M F hlo hhi
  exact high_count M F hlo hhi C (last_of_table M F hlo hhi htab)


end
end Koala7034
