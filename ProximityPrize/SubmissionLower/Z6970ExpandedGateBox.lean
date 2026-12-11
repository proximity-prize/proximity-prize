import ProximityPrize.SubmissionLower.Z6970ExpandedCappedArithmetic
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex

section Merged_Z6970ExpandedAmbientCore
set_option Elab.async false

-- merged module Z6970H2307Cofactor
section Merged_Z6970H2307Cofactor

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

namespace Height2307Cofactor
noncomputable section

open K1_13 (Geom)
open K1_13_2_2 (JetExp gradeWeight oldWeight)
open ExpandedColumns6970 (jetColumns jetExponents)

open MvPolynomial
open scoped BigOperators

def fitsBox (b j t : ℕ) (m : JetExp) : Prop :=
  m.weight gradeWeight≤b ∧ m.weight oldWeight≤j ∧ m 3≤t

noncomputable instance (b j t : ℕ) (m : JetExp) : Decidable (fitsBox b j t m) := by
  unfold fitsBox
  infer_instance

noncomputable def ambCount (b j t : ℕ) : ℕ :=
  (jetColumns.filter (fitsBox b j t)).card

private theorem down {a b : JetExp} (h : a+b ∈ jetExponents) : b ∈ jetExponents := by
  obtain ⟨hB,hJ,hT,hcap⟩ := h
  change (a+b).weight gradeWeight ≤ 4024 at hB
  change (a+b).weight oldWeight ≤ 1679 at hJ
  change (a+b) 3 ≤ 500 at hT
  change (a+b) 1 + (a+b) 2 + (a+b) 3 ≤
    ExpandedTaper6970.cap ((a+b).weight gradeWeight) at hcap
  rw [map_add] at hB hJ hcap
  simp only [Finsupp.add_apply] at hT hcap
  have hc := ExpandedTaper6970.cap_antitone
    (show b.weight gradeWeight ≤ a.weight gradeWeight+b.weight gradeWeight by omega)
  exact ⟨by omega,by omega,by omega,by omega⟩

/-- The leading monomial remains in the ambient columns after removing a fixed factor. -/
private theorem lead_in_box {P Q : MvPolynomial (Fin 4) Geom} {b j : ℕ}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hB : P.totalDegree = b)
    (hJ : weightedTotalDegree oldWeight P = j)
    (support : ∀ m ∈ (P*Q).support, m ∈ jetExponents) :
    MonomialOrder.degLex.degree Q ∈ jetColumns.filter (fitsBox (4024-b) (1679-j) 500) := by
  let m := MonomialOrder.degLex.degree Q
  have hm : m ∈ Q.support := MonomialOrder.degLex.degree_mem_support hQ
  have hp := support _ (MonomialOrder.degLex.degree_mem_support (mul_ne_zero hP hQ))
  rw [MonomialOrder.degLex.degree_mul hP hQ] at hp
  have hd : m ∈ jetExponents := down hp
  have hdeg (w : Fin 4 → ℕ) (H : ∀ s ∈ (P*Q).support, s.weight w ≤ 4024) :
      weightedTotalDegree w (P*Q) ≤ 4024 :=
    Finset.sup_le H
  have bd : (P*Q).totalDegree ≤ 4024 := by
    rw [← weightedTotalDegree_one]
    exact hdeg gradeWeight (fun a ha => (support a ha).1)
  have id : weightedTotalDegree oldWeight (P*Q) ≤ 1679 :=
    Finset.sup_le fun a ha => (support a ha).2.1
  rw [totalDegree_mul_of_isDomain hP hQ,hB] at bd
  rw [weightedTotalDegree_mul _ _ _ hP hQ,hJ] at id
  have bq : m.weight gradeWeight ≤ Q.totalDegree := by
    rw [← weightedTotalDegree_one]
    exact le_weightedTotalDegree gradeWeight hm
  have jq : m.weight oldWeight ≤ weightedTotalDegree oldWeight Q :=
    le_weightedTotalDegree oldWeight hm
  change m ∈ jetColumns.filter (fitsBox (4024-b) (1679-j) 500)
  exact Finset.mem_filter.mpr ⟨ExpandedColumns6970.jetExponents_finite.mem_toFinset.mpr hd,
    ⟨show m.weight gradeWeight ≤ 4024-b by omega,
      show m.weight oldWeight ≤ 1679-j by omega,hd.2.2.1⟩⟩

noncomputable def remaining (b j : ℕ) : ℕ :=
  if b≤4024 ∧ j≤1679 then ambCount (4024-b) (1679-j) 500 else 0

/-- Projection to the surviving wide columns is injective on all cofactors of a fixed product. -/
theorem rank {r b j : ℕ} (P : MvPolynomial (Fin 4) Geom) (hP : P ≠ 0)
    (hB : P.totalDegree = b) (hJ : weightedTotalDegree oldWeight P = j)
    (e : Fin r → MvPolynomial (Fin 4) Geom) (hli : LinearIndependent Geom e)
    (hs : ∀ i m, m ∈ (e i).support → m ∈ jetExponents)
    (hd : ∀ i, P ∣ e i) :
    r ≤ remaining b j := by
  classical
  by_cases h0 : r=0
  · simp [h0]
  choose Q hQ using hd
  have hQne (i : Fin r) : Q i ≠ 0 := by
    intro hz
    exact hli.ne_zero i (by rw [hQ i,hz,mul_zero])
  have hQli : LinearIndependent Geom Q := by
    apply LinearIndependent.of_comp (LinearMap.mulLeft Geom P)
    have heq : (LinearMap.mulLeft Geom P) ∘ Q = e := funext fun i => (hQ i).symm
    rwa [heq]
  let U := restrictSupport Geom jetExponents
  let V := U.comap (LinearMap.mulLeft Geom P)
  let C := jetColumns.filter (fitsBox (4024-b) (1679-j) 500)
  let W := restrictSupport Geom (C : Set JetExp)
  have memV (i : Fin r) : Q i ∈ V := by
    change P * Q i ∈ U
    rw [← hQ i]
    exact (mem_restrictSupport_iff Geom).mpr (hs i)
  have projMem (q : V) : filterSupport (fun m => m∈C) q.val ∈ W := by
    apply (mem_restrictSupport_iff Geom).mpr
    intro m hm
    by_contra hmc
    have hc := mem_support_iff.mp hm
    rw [coeff_filterSupport] at hc
    exact hc (if_neg hmc)
  let project : V →ₗ[Geom] W :=
    ((filterSupport (fun m => m∈C)).domRestrict V).codRestrict W projMem
  have ker : LinearMap.ker project = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro q hz
    apply Subtype.ext
    by_contra hq
    have support : ∀ m ∈ (P*q.val).support, m ∈ jetExponents :=
      (mem_restrictSupport_iff Geom).mp q.property
    have member := lead_in_box hP hq hB hJ support
    have hc := congrArg (fun z : W => z.val.coeff (MonomialOrder.degLex.degree q.val)) hz
    change (filterSupport (fun m => m∈C) q.val).coeff _ = 0 at hc
    rw [coeff_filterSupport,if_pos member] at hc
    exact (MonomialOrder.degLex.coeff_degree_ne_zero_iff.mpr hq) hc
  have independent : LinearIndependent Geom (fun i => (⟨Q i,memV i⟩ : V)) :=
    LinearIndependent.of_comp V.subtype hQli
  have projected := (project.linearIndependent_iff_of_injOn
    (LinearMap.ker_eq_bot.mp ker).injOn).mpr independent
  letI : Module.Finite Geom W := restrictSupport_finite C.finite_toSet
  have dim : r ≤ Module.finrank Geom W := by simpa using projected.fintype_card_le_finrank
  rw [finrank_restrictSupport_finset] at dim
  let i : Fin r := ⟨0, Nat.pos_of_ne_zero h0⟩
  have capB : (e i).totalDegree ≤ 4024 := by
    rw [← weightedTotalDegree_one]
    exact Finset.sup_le fun a ha => (hs i a ha).1
  have capJ : weightedTotalDegree oldWeight (e i) ≤ 1679 :=
    Finset.sup_le fun a ha => (hs i a ha).2.1
  rw [hQ i, totalDegree_mul_of_isDomain hP (hQne i),hB] at capB
  rw [hQ i,weightedTotalDegree_mul _ _ _ hP (hQne i),hJ] at capJ
  simpa [remaining, show b≤4024 by omega,show j≤1679 by omega,C,ambCount] using dim

end
end Height2307Cofactor

end Merged_Z6970H2307Cofactor

-- merged module Z6970ExpandedAmbientCore
section Merged_Z6970ExpandedAmbientCore

set_option Elab.async false
set_option autoImplicit false

namespace ExpandedLayerBank6970
noncomputable section
open K1_13_6 (GenericField)
open MvPolynomial
open ExpandedColumns6970 (jetExponents)

def ambient : Submodule GenericField (MvPolynomial (Fin 4) GenericField) :=
  restrictSupport GenericField jetExponents

instance : Module.Finite GenericField ambient :=
  restrictSupport_finite ExpandedColumns6970.jetExponents_finite

end
end ExpandedLayerBank6970

end Merged_Z6970ExpandedAmbientCore

end Merged_Z6970ExpandedAmbientCore


set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000

namespace ExpandedGateBox6970

open K1_13_6 (GenericField)
open K1_13_2_2 (JetExp oldWeight gradeWeight)
open ExpandedColumns6970 (jetColumns jetExponents)
open MvPolynomial Finset
open ExpandedLayerBank6970 (ambient)

def fitsBox (b j t : ℕ) (m : JetExp) : Prop :=
  m.weight gradeWeight ≤ b ∧ m.weight oldWeight ≤ j ∧ m 3 ≤ t

noncomputable instance (b j t : ℕ) (m : JetExp) : Decidable (fitsBox b j t m) := by
  unfold fitsBox; infer_instance

noncomputable def ambCount (b j t : ℕ) : ℕ := (jetColumns.filter (fitsBox b j t)).card




theorem ambCount_mono {b j t b' j' t' : ℕ} (hb : b ≤ b') (hj : j ≤ j') (ht : t ≤ t') :
    ambCount b j t ≤ ambCount b' j' t' := by
  unfold ambCount
  apply Finset.card_le_card
  intro m hm
  obtain ⟨hc, hf⟩ := Finset.mem_filter.mp hm
  exact Finset.mem_filter.mpr ⟨hc, ⟨hf.1.trans hb, hf.2.1.trans hj, hf.2.2.trans ht⟩⟩

end ExpandedGateBox6970

namespace ExpandedExactAmbient6970
open K1_13_2_2 (JetExp oldWeight gradeWeight mem_cumulativeColumns)
open K1_13_2_2_3 (cappedColumns mem_cappedColumns capped_card)
open ExpandedColumns6970 (jetColumns sumGrade sumOld gradeCap)
open Low6969GateCell (cappedN capped_eq sumUpTo sumUpTo_eq)
open scoped BigOperators

def bound (b : ℕ) : ℕ := min 4025 (b+1)
def index (j : ℕ) : ℕ := min 1679 j

def count (b j t : ℕ) : ℤ :=
  sumUpTo (fun q => cappedN (gradeCap q) (index j) (min 500 t)) (bound b)

private noncomputable def grid (b j t : ℕ) : Finset (Σ _ : ℕ, JetExp) :=
  (Finset.range (bound b)).sigma fun q => cappedColumns (gradeCap q) (index j) (min 500 t)

private noncomputable def pad (x : Σ _ : ℕ, JetExp) : JetExp :=
  x.2 + Finsupp.single 0 (x.1 - gradeCap x.1)

private theorem pad_spec {b j t : ℕ} {x : Σ _ : ℕ, JetExp} (hx : x ∈ grid b j t) :
    (pad x).weight gradeWeight = x.1 ∧
    (pad x).weight oldWeight = x.2.weight oldWeight ∧
    (∀ i : Fin 4, i ≠ 0 → pad x i = x.2 i) := by
  obtain ⟨q,m⟩ := x
  have hm := (mem_cappedColumns.mp (Finset.mem_sigma.mp hx).2).1
  have hg : m.weight gradeWeight = gradeCap q := by
    exact_mod_cast (mem_cumulativeColumns.mp hm).1
  have hq : gradeCap q ≤ q := min_le_left _ _
  have h0 : pad ⟨q,m⟩ 0 = m 0 + (q-gradeCap q) := by simp [pad]
  have hsucc (i : Fin 4) (hi : i ≠ 0) : pad ⟨q,m⟩ i = m i := by
    simp [pad,Finsupp.single_eq_of_ne hi]
  refine ⟨?_, ?_, hsucc⟩
  · change (pad ⟨q,m⟩).weight gradeWeight = q
    rw [sumGrade, h0, hsucc 1 (by decide), hsucc 2 (by decide), hsucc 3 (by decide)]
    rw [sumGrade] at hg
    omega
  · rw [sumOld,sumOld,hsucc 1 (by decide),hsucc 2 (by decide),hsucc 3 (by decide)]

private theorem map_mem {b j t : ℕ} {x : Σ _ : ℕ, JetExp} (hx : x ∈ grid b j t) :
    pad x ∈ jetColumns.filter (ExpandedGateBox6970.fitsBox b j t) := by
  obtain ⟨q,m⟩ := x
  have hq : q < bound b := Finset.mem_range.mp (Finset.mem_sigma.mp hx).1
  obtain ⟨hm,ht⟩ := mem_cappedColumns.mp (Finset.mem_sigma.mp hx).2
  obtain ⟨hg,hi⟩ := mem_cumulativeColumns.mp hm
  obtain ⟨eB,eJ,eOther⟩ := pad_spec hx
  dsimp only at eB eJ eOther
  have hgrade : m.weight gradeWeight = gradeCap q := by exact_mod_cast hg
  have hindex : m.weight oldWeight ≤ index j := by exact_mod_cast hi
  have htop : m 3 ≤ min 500 t := by exact_mod_cast ht
  have hD : gradeCap q ≤ ExpandedTaper6970.cap q := min_le_right _ _
  have hb : q ≤ 4024 ∧ q ≤ b := by unfold bound at hq; omega
  apply Finset.mem_filter.mpr
  refine ⟨?_,⟨eB.trans_le hb.2,eJ.trans_le (hindex.trans (min_le_right _ _)),?_⟩⟩
  · apply ExpandedColumns6970.jetExponents_finite.mem_toFinset.mpr
    change (pad ⟨q,m⟩).weight gradeWeight ≤ 4024 ∧
      (pad ⟨q,m⟩).weight oldWeight ≤ 1679 ∧ _
    refine ⟨eB.trans_le hb.1,eJ.trans_le (hindex.trans (min_le_left _ _)),?_,?_⟩
    · rw [eOther 3 (by decide)]
      exact htop.trans (min_le_left _ _)
    · rw [eB,eOther 1 (by decide),eOther 2 (by decide),eOther 3 (by decide)]
      rw [sumGrade] at hgrade
      omega
  · rw [eOther 3 (by decide)]
    exact htop.trans (min_le_right _ _)

private theorem pad_injective (b j t : ℕ) : Set.InjOn pad (grid b j t : Set (Σ _ : ℕ, JetExp)) := by
  intro x hx y hy hxy
  obtain ⟨q,m⟩ := x
  obtain ⟨q',m'⟩ := y
  have eQ : q = q' := (pad_spec hx).1.symm.trans
    ((congrArg (fun e : JetExp => e.weight gradeWeight) hxy).trans (pad_spec hy).1)
  subst q'
  have em : m = m' := by
    apply add_right_cancel (b := Finsupp.single (0 : Fin 4) (q-gradeCap q))
    exact hxy
  subst m'
  rfl

private noncomputable def unpad (m : JetExp) : Σ _ : ℕ, JetExp :=
  let q := m.weight gradeWeight
  ⟨q,Finsupp.equivFunOnFinite.symm ![m 0-(q-gradeCap q),m 1,m 2,m 3]⟩

private theorem unpad_coeff_zero (m : JetExp) :
    (unpad m).2 0 = m 0-(m.weight gradeWeight-gradeCap (m.weight gradeWeight)) := rfl

private theorem unpad_coeff_succ (m : JetExp) (i : Fin 4) (hi : i ≠ 0) :
    (unpad m).2 i = m i := by
  fin_cases i <;> first | exact (hi rfl).elim | rfl

private theorem unpad_removed {m : JetExp} (hm : m ∈ ExpandedColumns6970.jetExponents) :
    m.weight gradeWeight-gradeCap (m.weight gradeWeight) ≤ m 0 := by
  let q := m.weight gradeWeight
  have hc : m 1 + m 2 + m 3 ≤ ExpandedTaper6970.cap q := hm.2.2.2
  have hg := sumGrade m
  have hq : q = m 0 + m 1 + m 2 + m 3 := hg
  show q-gradeCap q ≤ m 0
  unfold gradeCap
  omega

private theorem unpad_mem {b j t : ℕ} {m : JetExp}
    (hm : m ∈ jetColumns.filter (ExpandedGateBox6970.fitsBox b j t)) :
    unpad m ∈ grid b j t := by
  obtain ⟨hcol,hfit⟩ := Finset.mem_filter.mp hm
  have hm' := ExpandedColumns6970.jetExponents_finite.mem_toFinset.mp hcol
  let q := m.weight gradeWeight
  have hq : q < bound b := by
    have h := hm'.1
    have h' := hfit.1
    unfold bound
    change q ≤ 4024 at h
    change q ≤ b at h'
    omega
  have hremove := unpad_removed hm'
  have hg : (unpad m).2.weight gradeWeight = gradeCap q := by
    rw [sumGrade,unpad_coeff_zero,unpad_coeff_succ m 1 (by decide),
      unpad_coeff_succ m 2 (by decide),unpad_coeff_succ m 3 (by decide)]
    have h := sumGrade m
    have hq' : gradeCap q ≤ q := min_le_left _ _
    change q = _ at h
    change m 0-(q-gradeCap q)+m 1+m 2+m 3 = _
    change q-gradeCap q ≤ m 0 at hremove
    omega
  have hi : (unpad m).2.weight oldWeight = m.weight oldWeight := by
    rw [sumOld,sumOld,unpad_coeff_succ m 1 (by decide),
      unpad_coeff_succ m 2 (by decide),unpad_coeff_succ m 3 (by decide)]
  have htop : (unpad m).2 3 ≤ min 500 t := by
    rw [unpad_coeff_succ m 3 (by decide)]
    exact le_min hm'.2.2.1 hfit.2.2
  apply Finset.mem_sigma.mpr
  refine ⟨Finset.mem_range.mpr hq, mem_cappedColumns.mpr ⟨mem_cumulativeColumns.mpr ⟨?_,?_⟩,?_⟩⟩
  · exact_mod_cast hg
  · rw [hi]
    exact_mod_cast (show m.weight oldWeight ≤ index j from le_min hm'.2.1 hfit.2.1)
  · exact_mod_cast htop

private theorem pad_unpad {m : JetExp} (hm : m ∈ ExpandedColumns6970.jetExponents) :
    pad (unpad m) = m := by
  ext i
  by_cases hi : i = 0
  · subst i
    simp only [pad,Finsupp.add_apply,Finsupp.single_eq_same]
    change (unpad m).2 0 + (m.weight gradeWeight-gradeCap (m.weight gradeWeight)) = m 0
    rw [unpad_coeff_zero,Nat.sub_add_cancel (unpad_removed hm)]
  · simp [pad,Finsupp.single_eq_of_ne hi,unpad_coeff_succ m i hi]

theorem count_eq (b j t : ℕ) : count b j t = (ExpandedGateBox6970.ambCount b j t : ℤ) := by
  have size : ((grid b j t).card : ℤ) = count b j t := by
    unfold grid count
    rw [Finset.card_sigma,Nat.cast_sum,sumUpTo_eq]
    apply Finset.sum_congr rfl
    intro q _
    rw [capped_card K1_13_2_2_2.proof]
    have h : min (500 : ℤ) (t : ℤ) = ((min 500 t : ℕ) : ℤ) := by omega
    rw [h,capped_eq]
  rw [← size]
  unfold ExpandedGateBox6970.ambCount
  exact_mod_cast Finset.card_bij
    (s := grid b j t) (t := jetColumns.filter (ExpandedGateBox6970.fitsBox b j t))
    (fun x _ => pad x) (fun _ hx => map_mem hx)
    (fun _ hx _ hy h => pad_injective b j t hx hy h)
    (fun y hy => ⟨unpad y,unpad_mem hy,pad_unpad
      (ExpandedColumns6970.jetExponents_finite.mem_toFinset.mp (Finset.mem_filter.mp hy).1)⟩)


end ExpandedExactAmbient6970
