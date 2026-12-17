import ProximityPrize.SubmissionLower.GraphCharge91
import ProximityPrize.SubmissionLower.Solve14Flow

/-!
# Exact slope of the cleared fifth-coordinate recursion

The three weights are treated by the same inequality. In particular
the loss at differentiating by the last coordinate is retained even
for a low index cap. This produces the short and long linear systems
on the actual marked graph.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

variable [regime87 : ContactRegime87]

namespace Koala6979.Solve14
noncomputable section
open Finset MvPolynomial
open P1 (K I)
open K1_13 (Geom Row extend atJet)
open K1_13_6 (GenericField)
open Koala6978.Jet4.AlgGeo (coeffDerivRow coeff_coeffDerivRow partialFlow5
  totalDeriv flowNumerator5 separant5)
open Part23 (five graphCap graphDirection)
open Proof04 (chartSlices rowMap deg idx)

section Weights
variable {w:Fin 5 → ℕ} {d e δ v:ℕ}

private theorem partial_zero {i:Fin 5} {P:Row 5}
    (h:weightedTotalDegree w P < w i):pderiv i P = 0:=by
  apply pderiv_eq_zero_of_degreeOf_eq_zero
  apply Nat.eq_zero_of_le_zero
  rw [degreeOf_eq_sup]
  apply Finset.sup_le
  intro m hm
  by_contra! hi
  have h₁:m i * w i ≤ m.weight w:=by
    rw [Finsupp.weight_eq_sum]
    simpa only [smul_eq_mul,nsmul_eq_mul] using
      single_le_sum (f:=fun t => m t * w t) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have h₂:m.weight w ≤ weightedTotalDegree w P:=
    Finset.le_sup (f:=fun t => t.weight w) hm
  exact h.not_ge ((Nat.le_mul_of_pos_left _ hi).trans (h₁.trans h₂))

private theorem coeff_bound (w:Fin 5 → ℕ) (f:Row 5) :
    weightedTotalDegree w (coeffDerivRow f) ≤ weightedTotalDegree w f:=by
  unfold weightedTotalDegree
  apply Finset.sup_mono
  intro m hm
  by_contra h
  exact (MvPolynomial.mem_support_iff.mp hm) (by
    rw [coeff_coeffDerivRow,MvPolynomial.notMem_support_iff.mp h,Polynomial.derivative_zero])

theorem partial_weight (shift: ∀ i:Fin 4,w i.succ ≤ w i.castSucc + δ)
    {u:Row 5} (hu:weightedTotalDegree w u ≤ d) :
    weightedTotalDegree w (partialFlow5 u) ≤ d+δ:=by
  apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
  unfold partialFlow5
  apply Submodule.add_mem
  · apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
    exact (coeff_bound _ _).trans (hu.trans (Nat.le_add_right _ _))
  apply Submodule.sum_mem
  intro i _
  by_cases h:d < w i.castSucc
  · rw [partial_zero (hu.trans_lt h),mul_zero,zero_mul]
    exact Submodule.zero_mem _
  apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
  rw [mul_assoc]
  refine (weightedTotalDegree_mul_le w _ _).trans ?_
  rw [weightedTotalDegree_C,zero_add]
  refine (weightedTotalDegree_mul_le w _ _).trans ?_
  have hp:= (weightedTotalDegree_pderiv_le_sub w i.castSucc u).trans (Nat.sub_le_sub_right hu _)
  have hx:weightedTotalDegree w (MvPolynomial.X i.succ:Row 5) ≤ w i.succ:=
    mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
      (X_mem_restrictWeightedDegree _ _ _ le_rfl)
  have hs:=shift i
  omega

theorem flow_weight (shift: ∀ i:Fin 4,w i.succ ≤ w i.castSucc + δ)
    {g u:Row 5} (hg:weightedTotalDegree w g ≤ e) (he:w 4 ≤ e)
    (hu:weightedTotalDegree w u ≤ d) (hd:w 4 ≤ d) :
    weightedTotalDegree w (flowNumerator5 g u) ≤ d+(e-w 4+δ):=by
  apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
  unfold flowNumerator5
  apply Submodule.sub_mem
  · apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
    refine (weightedTotalDegree_mul_le _ _ _).trans ?_
    exact (Nat.add_le_add ((weightedTotalDegree_pderiv_le_sub w 4 g).trans
      (Nat.sub_le_sub_right hg _)) (partial_weight shift hu)).trans (by omega)
  · apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
    refine (weightedTotalDegree_mul_le _ _ _).trans ?_
    exact (Nat.add_le_add ((weightedTotalDegree_pderiv_le_sub w 4 u).trans
      (Nat.sub_le_sub_right hu _)) (partial_weight shift hg)).trans (by omega)

theorem num_weight (shift: ∀ i:Fin 4,w i.succ ≤ w i.castSucc + δ)
    {g:Row 5} (hg:weightedTotalDegree w g ≤ e) (he:w 4 ≤ e)
    (init:w 4 ≤ 4*v) (inc:e-w 4+δ ≤ v) (n:ℕ) :
    weightedTotalDegree w (num g n) ≤ (n+4)*v:=by
  induction n with
  | zero =>
    rw [num]
    refine (weightedTotalDegree_mul_le _ _ _).trans ?_
    rw [weightedTotalDegree_C,zero_add]
    exact mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
      (X_mem_restrictWeightedDegree _ _ _ init)
  | succ n ih =>
    have hd:w 4 ≤ (n+4)*v:=
      init.trans (Nat.mul_le_mul_right v (Nat.le_add_left 4 n))
    have hs:weightedTotalDegree w (separant5 g) ≤ e-w 4:=
      (weightedTotalDegree_pderiv_le_sub w 4 g).trans (Nat.sub_le_sub_right hg _)
    have ht: (n+1+4)*v = (n+4)*v+v:=by rw [show n+1+4 = n+4+1 by omega,Nat.succ_mul]
    rw [ht,num]
    apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
    apply Submodule.sub_mem
    · apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
      exact (flow_weight shift hg he ih hd).trans (Nat.add_le_add_left inc _)
    · apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr
      refine (weightedTotalDegree_mul_le _ _ _).trans ?_
      refine (Nat.add_le_add (weightedTotalDegree_mul_le w _ _) ih).trans ?_
      rw [weightedTotalDegree_C,zero_add,add_comm _ ((n+4)*v)]
      exact Nat.add_le_add_left ((partial_weight shift hs).trans inc) _

end Weights

def FlowFit (F:Row 4) (b j:ℕ):=derived F ∈ five.box GenericField (graphCap b j)

theorem fit_self {F:Row 4} (hb:2 ≤ deg (rowMap F)) (hj:3 ≤ idx (rowMap F)) :
    FlowFit F (deg (rowMap F)) (idx (rowMap F)):=by
  rw [FlowFit,derived,Proof04.flow_eq]
  exact Proof04.flow_five (f:=F) (by omega) hj

theorem num_plain91 {F:Row 4} {b j:ℕ} (hb:2 ≤ b) (hj:3 ≤ j)
    (he:FlowFit F b j) (n:ℕ) :
    rowMap (num (totalDeriv F) n) ∈ (chartSlices GenericField hb hj).space (n+4):=by
  have hw (i:Fin 3):weightedTotalDegree (five.wt i) (totalDeriv F) ≤ graphCap b j i:=by
    rw [← Proof04.rowMap_wt]
    exact five.mem_box.mp he i
  apply five.mem_box.mpr
  intro i
  change weightedTotalDegree (five.wt i) _ ≤ ((n+4) • graphDirection b j) i
  rw [Proof04.rowMap_wt,Pi.smul_apply,nsmul_eq_mul]
  fin_cases i
  · have h:weightedTotalDegree (1:Fin 5 → ℕ) (totalDeriv F) ≤ b:=hw 0
    exact num_weight (w:=1) (δ:=0) (v:=b-1) (by simp) h
      (show 1 ≤ b by omega) (show 1 ≤ 4*(b-1) by omega) le_rfl n
  · have h:weightedTotalDegree Fin.val (totalDeriv F) ≤ j+1:=hw 1
    exact num_weight (w:=Fin.val) (δ:=1) (v:=j-2) (fun _ => le_rfl) h
      (show 4 ≤ j+1 by omega) (show 4 ≤ 4*(j-2) by omega) (show j+1-4+1 ≤ j-2 by omega) n
  · let t:Fin 5 → ℕ:=Pi.single 4 1
    have h:weightedTotalDegree t (totalDeriv F) ≤ 1:=hw 2
    exact num_weight (w:=t) (δ:=1) (v:=1)
      (by intro i; fin_cases i <;> simp [t,Pi.single_apply]) h
      (by decide) (by decide) (by decide) n

theorem num_fits {F:Row 4} {b j:ℕ} (hb:2 ≤ b) (hj:3 ≤ j)
    (he:FlowFit F b j) (n:ℕ) :
    rowMap (num (totalDeriv F) n) ∈ (field91 F hb hj).space (n+4):=by
  classical
  have ht:=num_plain91 hb hj he n
  refine ⟨ht,?_⟩
  change _ ∈ (target91 F hb hj).space _ ⊔ (vanish91 F).restrictScalars GenericField
  unfold target91
  by_cases on : on91 F b j
  · rw [ite_eq_left on]
    obtain ⟨j7,jb,fb,fj⟩:=on
    have hs:Jet91.Spec ⟨b,j,F.degreeOf 3+2⟩ F:=by
      refine ⟨hb,show 6≤j by omega,show 2≤F.degreeOf 3+2 by omega,?_,?_,?_⟩
      · change F.totalDegree ≤ b
        unfold Proof04.deg at fb
        rw [Proof04.rowMap_wt,weightedTotalDegree_one] at fb
        exact fb.le
      · change K1_13.indexDegree F≤j
        rw [K1_13_1.indexDegree_eq]
        unfold Proof04.idx at fj
        rw [Proof04.rowMap_wt] at fj
        exact fj.le
      · exact Nat.le_add_right _ _
    have hp := numShadow91 hs hb hj n
    unfold vanish91
    unfold allowed91 at hp
    rw [← raw91] at hp
    exact hp
  · rw [ite_eq_right on]
    exact Submodule.mem_sup_left ht

theorem test_fits {F:Row 4} (hb:2 ≤ deg (rowMap F)) (hj:3 ≤ idx (rowMap F)) (i:ℕ) :
    testRow F i ∈ (field91 F hb hj).space (133500+i):=by
  have h:=num_fits hb hj (fit_self hb hj) (133496+i)
  rw [show 133496+i+4 = 133500+i by omega] at h
  exact h

def prefixAt {w:I → K} {s:Scalar} {Δ:Labels} {F:Row 4}
    (hm:Part19.Messages6979 w Δ s)
    (hb:2 ≤ deg (rowMap F)) (hj:3 ≤ idx (rowMap F))
    (onF: ∀ a ∈ Δ,atJet F (extend (s a)) = 0) :
    Prefix F (field91 F hb hj) s Δ where
  D:=vector F
  rule:=vector_rule F
  tangent:=tangent_graph F
  row:=testRow F
  next:=test_step F
  fits:=test_fits hb hj
  hit:=fun i a ha => test_hit hm ha (onF a ha) i

end
end Koala6979.Solve14
