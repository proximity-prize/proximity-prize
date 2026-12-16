import ProximityPrize.SubmissionBinaryLower.P0Profile6407
import ProximityPrize.SubmissionBinaryLower.GroupOfHighThreeProfile6407
import ProximityPrize.SubmissionBinaryLower.ZeroMiddleBootstrap6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407P0Profile

open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5700
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X


private theorem receiverOrder46 (D : KerD45Data) (i : I) :
    (X-C (BinaryIRSProfile.domain i))^(2*D.k i-1)∣
      D.gj 2*(C (D.y i))^4+D.gj 1*(C (D.y i))^2+D.gj 0 := by
  set x := BinaryIRSProfile.domain i
  set y := D.y i
  have f1_at : D.f1.eval (C y)=D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0 := by
    rw [D.f1_eq_sum,Fin.sum_univ_three]
    simp [eval_add,eval_mul,eval_C,eval_pow,eval_X]
    ring
  have shift : (D.f1.eval (C y)).comp (C x+X)=(shiftBi x y D.f1).coeff 0 := by
    rw [coeff_zero_eq_eval_zero]
    unfold shiftBi
    rw [eval_comp,eval_add,eval_C,eval_X,add_zero]
    have e := (Polynomial.eval_map_apply (f:=compRingHom (C x+X)) (p:=D.f1) (C y)).symm
    simpa only [coe_compRingHom,C_comp] using e
  rw [←f1_at]
  apply pow_dvd_of_shift_coeff_zero _ x _
  intro j hj
  rw [shift]
  exact (D.local_biMult_f0_f1 i).2 j 0 (by omega)


/-- An order at least three supplies a common linear factor. The Hasse
operator gains three powers of it. Dividing first leaves the four powers
from an incident plane point available independently. -/
private theorem order46 (a b c δ R M κ : K[X]) (x y : K)
    (hκ : hasseDeriv 2 M = κ*M.derivative) (flat : δ.derivative=0)
    (dom : M.eval x=0) (lead : (X-C x)∣a) (mid : (X-C x)^2∣b)
    (root : (X-C x)^4 ∣ a*(C y)^4 + b*(C y)^2+c) :
    (X-C x)^3 ∣ op a κ (M*(b*R^2+c*δ^2)) ∧
    (R.eval x=δ.eval x*y → (X-C x)^7 ∣ op a κ (M*(b*R^2+c*δ^2))) := by
  let ℓ := X-C x
  have ln : ℓ ≠ 0 := X_sub_C_ne_zero _
  have mid1 : ℓ∣b := (dvd_pow_self _ (by decide : (2:ℕ)≠0)).trans mid
  have low : ℓ∣c := by
    have d := dvd_sub ((dvd_pow_self ℓ (by decide : (4:ℕ)≠0)).trans root)
      (dvd_add (dvd_mul_of_dvd_left lead ((C y)^4)) (dvd_mul_of_dvd_left mid1 ((C y)^2)))
    rwa [add_sub_cancel_left] at d
  obtain ⟨A,ha⟩ : ∃ A, a=ℓ*A := lead
  obtain ⟨B,hb⟩ : ∃ B, b=ℓ*B := mid1
  obtain ⟨G,hc⟩ : ∃ G, c=ℓ*G := low
  have mb : ℓ∣B := by
    rw [hb,pow_two] at mid
    exact (mul_dvd_mul_iff_left ln).mp mid
  have rc : ℓ^3∣A*(C y)^4+B*(C y)^2+G := by
    apply (mul_dvd_mul_iff_left ln).mp
    rw [mul_add,mul_add,← mul_assoc,← mul_assoc ℓ B,← ha,← hb,← hc,← pow_succ']
    exact root
  rw [ha,hb,hc,show M*(ℓ*B*R^2+ℓ*G*δ^2)=ℓ*(M*(B*R^2+G*δ^2)) by ring,
    B6407ZeroMiddle.op_common_factor]
  refine ⟨dvd_mul_right _ _,fun on => ?_⟩
  rw [show (7:ℕ)=3+4 by decide,pow_add]
  exact mul_dvd_mul dvd_rfl (op_local_dvd A B G δ R M κ hκ flat x y dom on
    (dvd_iff_isRoot.mp mb) rc)

private theorem weight_sum46 {J : Type*} [Fintype J] [DecidableEq J] (G : Finset J) (k : J→ℕ) :
    (∑ i, ((if i∈G then 4 else 0)+(if 3≤ k i then 3 else 0))) =
      4*G.card + 3*(Finset.univ.filter fun i => 3 ≤ k i).card := by
  have ge : Finset.univ.filter (fun i => i∈G) = G := by ext; simp
  rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,ge,
    Finset.sum_const,Finset.sum_const,smul_eq_mul,smul_eq_mul]
  ring

theorem order46_profile {D : KerD45Data} (S : KerD45Syzygy D)
    (budget : 2*(D.gj 2).natDegree+
      (Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2)).natDegree <
        4*(highPlaneSites S).card + 3*D.n3) :
    ∃ κ : K[X], κ.natDegree ≤ 0 ∧ hasseDeriv 2 Ndom = κ*Ndom.derivative ∧
      op (D.gj 2) κ (Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2))=0 := by
  obtain ⟨κ,kd,hκ⟩ := locator_operator_coefficient
  let a := D.gj 2
  let b := D.gj 1
  let c := D.gj 0
  let δ := S.p.comp (X^2)
  let G := highPlaneSites S
  let H := Ndom*(b*S.R^2+c*δ^2)
  let P := op a κ H
  refine ⟨κ,kd,hκ,?_⟩
  change P=0
  by_contra pn
  let w (i : I) := (if i∈G then 4 else 0)+(if 3≤ D.k i then 3 else 0)
  have dv (i : I) (_ : i∈(Finset.univ : Finset I)) :
      (X-C (BinaryIRSProfile.domain i))^(w i) ∣ P := by
    have rb := receiverOrder46 D i
    have md := B6407HighThreeProfile.native_middle_contact (D:=D) i
    by_cases three : 3≤ D.k i
    · have ad : (X-C (BinaryIRSProfile.domain i)) ∣ a := by
        simpa only [pow_one] using (pow_dvd_pow _ (by omega : 1≤2*D.k i-5)).trans (D.pow_dvd_g2_of_k i)
      have dd := order46 a b c δ S.R Ndom κ (BinaryIRSProfile.domain i) (D.y i) hκ
        (derivative_comp_square _) (locator_root i) ad
        ((pow_dvd_pow _ (by omega : 2 ≤ 2*D.k i-3)).trans md)
        ((pow_dvd_pow _ (by omega : 4 ≤ 2*D.k i-1)).trans rb)
      by_cases good : i∈G
      · simp only [w,if_pos good,if_pos three]
        exact dd.2 (in_plane_value S (Finset.mem_filter.mp good).1)
      · simp only [w,if_neg good,if_pos three]
        exact dd.1
    by_cases good : i∈G
    · obtain ⟨on,high⟩ := Finset.mem_filter.mp good
      have bd : (X-C (BinaryIRSProfile.domain i)) ∣ b := by
        simpa only [pow_one] using (pow_dvd_pow _ (by omega : 1≤2*D.k i-3)).trans md
      simp only [w,if_pos good,if_neg three]
      exact op_local_dvd a b c δ S.R Ndom κ hκ (derivative_comp_square _)
        (BinaryIRSProfile.domain i) (D.y i) (locator_root i) (in_plane_value S on)
        (dvd_iff_isRoot.mp bd) ((pow_dvd_pow _ (by omega : 3 ≤ 2*D.k i-1)).trans rb)
    · simp [w,good,three]
  have low := sum_ord_le_natDegree_of_dvd Finset.univ BinaryIRSProfile.domain
    BinaryIRSProfile.domain.injective P pn w dv
  have eq : ∑ i, w i = 4*G.card + 3*D.n3 := by
    unfold KerD45Data.n3
    exact weight_sum46 G D.k
  rw [eq] at low
  exact (not_le_of_gt ((op_degree a κ H a.natDegree H.natDegree le_rfl kd le_rfl).trans_lt budget)) low

end ProximityPrize.SubmissionBinaryLower.B6407P0Profile
