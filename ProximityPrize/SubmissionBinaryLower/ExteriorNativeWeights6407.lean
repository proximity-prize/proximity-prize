import ProximityPrize.SubmissionBinaryLower.ExteriorNativeSyzygy6407
import ProximityPrize.SubmissionBinaryLower.ExteriorLocator6407
import ProximityPrize.SubmissionBinaryLower.ExteriorSimpleRoots6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ExteriorNative

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6401KerDOrders B6407Table4Common B6407Table4Common.KerD45Data
open B6407ExteriorHasse
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

noncomputable def planeIndices {D : KerD45Data} (S : KerD45Syzygy D) : Finset I :=
  Finset.univ.filter S.isU0

theorem R_degree_plus_Q2_native {D : KerD45Data} (S : KerD45Syzygy D) :
    S.R.natDegree+S.Q2.natDegree≤2*D.W_F-5*wY+1 := by
  have lo := D.hWF_lo
  by_cases hz : S.R=0
  · have e := S.two_mul_natDegree_p_add_Q2_le
    rw [hz,natDegree_zero]
    omega
  have h20 := S.natDegree_R_mul_M20_le
  have h21 := S.natDegree_R_mul_M21_le
  have h10 := S.natDegree_R_mul_M10_le
  have eq : S.R^2*S.Q2.comp (X^2)=(S.R*S.M20.comp (X^2))^2+
      (S.R*S.M21.comp (X^2))*(S.R*S.M10.comp (X^2)) := by
    simp only [KerD45Syzygy.Q2,add_comp,mul_comp,pow_comp]
    ring
  have b1 := natDegree_pow_le_of_le 2 h20
  have b2 : ((S.R*S.M21.comp (X^2))*(S.R*S.M10.comp (X^2))).natDegree≤2*(2*D.W_F-5*wY+1) :=
    natDegree_mul_le.trans (by omega)
  have deg : (S.R^2*S.Q2.comp (X^2)).natDegree≤2*(2*D.W_F-5*wY+1) := by
    rw [eq]
    exact (natDegree_add_le _ _).trans (max_le b1 b2)
  have qn : S.Q2.comp (X^2)≠0 := fun z => S.Q2_ne_zero ((comp_X_sq_eq_zero_iff _).mp z)
  rw [natDegree_mul (pow_ne_zero _ hz) qn,natDegree_pow,natDegree_comp_X_sq] at deg
  omega

theorem R_degree_plus_Q2 {D : KerD45Data} (S : KerD45Syzygy D) (wf : D.W_F≤5511799) :
    S.R.natDegree+S.Q2.natDegree≤5780724 := by
  have h := R_degree_plus_Q2_native S
  norm_num [wY] at h
  omega

theorem plane_degree_budget {D : KerD45Data} (S : KerD45Syzygy D)
    (wf : D.W_F≤5511799) (uniform : ∀ i,D.k i=2) :
    let l := 2097152-(planeIndices S).card
    let e := max (S.p.comp (X^2)).natDegree (S.R.natDegree-1048575)
    (planeIndices S).card+l=2097152 ∧ e+2*l≤537845 ∧
      (S.p.comp (X^2)).natDegree≤e ∧ S.R.natDegree≤1048575+e := by
  dsimp only
  let G := planeIndices S
  let l := 2097152-G.card
  let e := max (S.p.comp (X^2)).natDegree (S.R.natDegree-1048575)
  have ng : G.card≤2097152 := by
    rw [←BinaryIRSProfile.card_index,←Finset.card_univ]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have count : G.card+l=2097152 := by unfold l; omega
  have filter_none (P : I→Prop) [DecidablePred P] (hn : ∀ i,¬P i) :
      ((Finset.univ : Finset I).filter P)=∅ := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
    exact hn i
  have n1 : D.n1=0 := by
    unfold KerD45Data.n1
    rw [filter_none _ (fun i => by rw [uniform i]; decide),Finset.card_empty]
  have n2 : D.n2=2097152 := by
    unfold KerD45Data.n2
    have e : (Finset.univ.filter fun i : I => D.k i=2)=Finset.univ := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,uniform i,and_self]
    rw [e,Finset.card_univ,BinaryIRSProfile.card_index]
  have n3 : D.n3=0 := by
    unfold KerD45Data.n3
    rw [filter_none _ (fun i => by rw [uniform i]; decide),Finset.card_empty]
  have nt : D.nt=0 := by
    unfold KerD45Data.nt
    apply Finset.sum_eq_zero
    intro i _
    rw [uniform i]
    decide
  have n2U : S.n2U=G.card := by
    unfold KerD45Syzygy.n2U G planeIndices
    apply congrArg Finset.card
    ext i
    simp only [planeIndices,Finset.mem_filter,Finset.mem_univ,uniform i,true_and,G]
  have q := S.Q2_U_bound
  rw [n1,n2,n3,nt,n2U] at q
  have qlo : 2*2097152+2*l≤S.Q2.natDegree := by omega
  have pdeg := S.two_mul_natDegree_p_add_Q2_le
  norm_num [wY] at pdeg
  have δbound : (S.p.comp (X^2)).natDegree+2*l≤537845 := by
    rw [natDegree_comp_X_sq]
    omega
  have Rbound := R_degree_plus_Q2 S wf
  have Rb : (S.R.natDegree-1048575)+2*l≤537845 := by omega
  have eb : e+2*l≤537845 := by
    unfold e
    rw [←max_add_add_right]
    exact max_le δbound Rb
  have de : (S.R.natDegree-1048575)≤e := le_max_right _ _
  have rb : S.R.natDegree≤1048575+e := by omega
  exact ⟨count,eb,le_max_left _ _,rb⟩

theorem in_plane_value {D : KerD45Data} (S : KerD45Syzygy D) {i : I}
    (hi : i∈planeIndices S) :
    S.R.eval (BinaryIRSProfile.domain i)=
      (S.p.comp (X^2)).eval (BinaryIRSProfile.domain i)*D.y i := by
  have h : S.isU0 i := (Finset.mem_filter.mp hi).2
  unfold KerD45Syzygy.isU0 KerD45Syzygy.U_eval at h
  rw [eval_comp,eval_pow,eval_X]
  have e := CharTwo.add_self_eq_zero (S.p.eval (BinaryIRSProfile.domain i^2)*D.y i)
  linear_combination h-e

private theorem f1_at_scalar (D : KerD45Data) (y : K) :
    D.f1.eval (C y)=D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0 := by
  rw [D.f1_eq_sum,Fin.sum_univ_three]
  simp [eval_add,eval_mul,eval_C,eval_pow,eval_X]
  ring

private theorem shifted_constant {L : Type*} [Field L] (p : B6401ContactKerD.BiPoly L) (x y : L) :
    (p.eval (C y)).comp (C x+X)=(shiftBi x y p).coeff 0 := by
  rw [coeff_zero_eq_eval_zero]
  unfold shiftBi
  rw [eval_comp,eval_add,eval_C,eval_X,add_zero]
  have e := (Polynomial.eval_map_apply (f:=compRingHom (C x+X)) (p:=p) (C y)).symm
  simpa only [coe_compRingHom,C_comp] using e

theorem receiver_cube (D : KerD45Data) (i : I) (uniform : D.k i=2) :
    (X-C (BinaryIRSProfile.domain i))^3∣
      D.gj 2*(C (D.y i))^4+D.gj 1*(C (D.y i))^2+D.gj 0 := by
  set x := BinaryIRSProfile.domain i
  set y := D.y i
  rw [←f1_at_scalar D y]
  apply pow_dvd_of_shift_coeff_zero _ x _
  intro j hj
  rw [shifted_constant D.f1 x y]
  exact (D.local_biMult_f0_f1 i).2 j 0 (by rw [uniform]; omega)

theorem receiver_middle_zero (D : KerD45Data) (i : I) (uniform : D.k i=2) :
    (D.gj 1).eval (BinaryIRSProfile.domain i)=0 := by
  set x := BinaryIRSProfile.domain i
  set y := D.y i
  have s := (D.local_biMult_f0_f1 i).2
  rw [uniform] at s
  have e := s 0 2 (by decide)
  change ((shiftBi x y D.f1).coeff 2).coeff 0=0 at e
  rw [D.shiftBi_f1_eq,Fin.sum_univ_three] at e
  simp only [Fin.val_zero,Fin.val_one,Fin.val_two,coeff_add,coeff_C_mul_X_pow] at e
  norm_num at e
  simpa [coeff_zero_eq_eval_zero,eval_add,eval_mul,eval_comp,
    KerD45Data.A1sh,KerD45Data.Bsh,KerD45Data.gj] using e

theorem native_op_zero_with_coefficient {D : KerD45Data} (S : KerD45Syzygy D)
    (wf : D.W_F≤5511799) (uniform : ∀ i,D.k i=2) :
    ∃ κ : K[X],κ.natDegree≤0 ∧ hasseDeriv 2 Ndom=κ*Ndom.derivative ∧
      op (D.gj 2) κ (Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2))=0 := by
  obtain ⟨κ,κd,κeq⟩ := locator_operator_coefficient
  obtain ⟨cnt,cap,δD,RD⟩ := plane_degree_budget S wf uniform
  let good := (planeIndices S).map BinaryIRSProfile.domain
  let y (x : K) := if h : ∃ i : I,BinaryIRSProfile.domain i=x then D.y (Classical.choose h) else 0
  have y_eq (i : I) : y (BinaryIRSProfile.domain i)=D.y i := by
    unfold y
    have hi : ∃ j : I,BinaryIRSProfile.domain j=BinaryIRSProfile.domain i := ⟨i,rfl⟩
    rw [dif_pos hi]
    exact congrArg D.y (BinaryIRSProfile.domain.injective (Classical.choose_spec hi))
  refine ⟨κ,κd,κeq,?_⟩
  apply op_zero_band _ _ _ _ _ Ndom κ κeq (derivative_comp_square S.p) good y
    (2097152-(planeIndices S).card) (max (S.p.comp (X^2)).natDegree (S.R.natDegree-1048575))
    (by simpa only [good,Finset.card_map] using cnt) cap
    (by have h := D.natDegree_gj_le 2; norm_num [wY] at h; omega) (by have h := D.natDegree_gj_le 1; norm_num [wY] at h; omega)
    (by have h := D.natDegree_gj_le 0; norm_num [wY] at h; omega) δD RD locator_degree.le κd
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    exact locator_root i
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    rw [y_eq]
    exact in_plane_value S hi
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    exact receiver_middle_zero D i (uniform i)
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    rw [y_eq]
    exact receiver_cube D i (uniform i)

theorem native_op_zero {D : KerD45Data} (S : KerD45Syzygy D)
    (wf : D.W_F≤5511799) (uniform : ∀ i,D.k i=2) :
    ∃ κ : K[X],κ.natDegree≤0 ∧
      op (D.gj 2) κ (Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2))=0 := by
  obtain ⟨κ,kd,_,van⟩ := native_op_zero_with_coefficient S wf uniform
  exact ⟨κ,kd,van⟩

end ProximityPrize.SubmissionBinaryLower.B6407ExteriorNative
