import ProximityPrize.SubmissionBinaryLower.QuarticPencil6407
import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearLine6407
import ProximityPrize.SubmissionBinaryLower.B6401Table4Common
import ProximityPrize.SubmissionBinaryLower.P0Profile6407
import ProximityPrize.SubmissionBinaryLower.GroupOfHighThreeProfile6407
import Mathlib.FieldTheory.Perfect
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceBetaSource6407

-- Source unit ZeroMiddleBootstrap6407.lean
section UnitOfZeroMiddleBootstrap6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddle

open Polynomial B6407ExteriorHasse
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
set_option Elab.async false
local notation (priority := high) "X" => Polynomial.X
variable {K : Type*} [Field K] [CharP K 2]

/-- Only the supplied high sites are needed to force the global Hasse equation. -/
theorem operator_zero_on {I : Type*} (x : I↪K) (y : I→K) (high : Finset I)
    (a c M κ : K[X]) (hκ : hasseDeriv 2 M=κ*M.derivative) (kd : κ.natDegree≤0)
    (cube : ∀ i∈high,(X-C (x i))^3∣a*(C (y i))^4+c)
    (dom : ∀ i∈high,M.eval (x i)=0)
    (degree : 2*a.natDegree+M.natDegree+c.natDegree<4*high.card) :
    op a κ (M*c)=0 := by
  let x' : ↥high ↪ K := ⟨fun i => x i.val, x.injective.comp Subtype.val_injective⟩
  apply operator_zero x' (fun i => y i.val) a c M κ hκ kd
    (fun i => cube i.val i.property) (fun i => dom i.val i.property)
  simpa only [Fintype.card_coe] using degree

/-- A common factor of the numerator and denominator scales the operator
cubically. No derivative assumption on the common factor is needed. -/
theorem op_common_factor (g a κ J : K[X]) :
    op (g*a) κ (g*J)=g^3*op a κ J := by
  unfold op
  simp only [hasse2_mul,derivative_mul]
  have two : (2:K[X])=0 := CharP.cast_eq_zero _ 2
  linear_combination two*(g^2*a^2*g.derivative*J.derivative+
    (g^2*a^2*hasseDeriv 2 g+g*a^2*g.derivative^2+
      2*g^2*a*a.derivative*g.derivative+κ*g^2*a^2*g.derivative)*J)

private theorem derivative_hasse_two (p : K[X]) :
    (hasseDeriv 2 p).derivative=hasseDeriv 3 p := by
  have h := LinearMap.congr_fun (hasseDeriv_comp (R:=K) 1 2) p
  have three : (3:K[X])=1 := by
    rw [show (3:K[X])=2+1 by norm_num,CharTwo.two_eq_zero,zero_add]
  simpa [hasseDeriv_one,nsmul_eq_mul,three] using h

private theorem hasse_three_product_at_zero (M V : K[X]) (x : K)
    (m0 : M.eval x=0) (v0 : V.eval x=0) (v1 : V.derivative.eval x=0) :
    (hasseDeriv 3 (M*V)).eval x=M.derivative.eval x*(hasseDeriv 2 V).eval x := by
  rw [hasseDeriv_mul]
  have e : Finset.antidiagonal 3={(0,3),(1,2),(2,1),(3,0)} := by decide
  rw [e]
  simp [hasseDeriv_zero,hasseDeriv_one,m0,v0,v1]

/-- At a point where the leading coefficient is a unit, the residue
of c/a agrees with the ratio through order two. -/
theorem unit_ratio_cube (a c M κ : K[X]) (x r : K)
    (hκ : hasseDeriv 2 M=κ*M.derivative) (m0 : M.eval x=0)
    (m1 : M.derivative.eval x≠0) (an : a.eval x≠0)
    (ratio : c.eval x=a.eval x*r)
    (kill : op a κ (M*c)=0) :
    (X-C x)^3∣c-a*C r := by
  let V := c-a*C r
  let J := M*V
  have v0 : V.eval x=0 := by simp [V,ratio]
  have clear : op a κ J=0 := by
    have e : J=M*c+C (-r)*(a*M) := by
      unfold J V
      rw [map_neg]
      ring
    have dc : (C (-r) : K[X]).derivative=0 := derivative_C
    have hc : hasseDeriv 2 (C (-r) : K[X])=0 := hasseDeriv_C _ _ (by decide)
    rw [e,op_add,kill,op_mul_flat _ _ _ _ dc hc,
      op_aM _ _ _ hκ,mul_zero,add_zero]
  have j0 : J.eval x=0 := by simp [J,m0]
  have j1 : J.derivative.eval x=0 := by simp [J,derivative_mul,m0,v0]
  have t2 := congrArg (fun p : K[X] => p.eval x) clear
  have t2' : (a.eval x)^2*(hasseDeriv 2 J).eval x=0 := by
    simpa only [op,eval_add,eval_mul,eval_pow,eval_zero,j0,j1,mul_zero,add_zero] using t2
  have j2 := (mul_eq_zero.mp t2').resolve_left (pow_ne_zero _ an)
  have v1 : V.derivative.eval x=0 := by
    have calc' : M.derivative.eval x*V.derivative.eval x=0 := by
      simpa only [J,hasse2_mul,eval_add,eval_mul,m0,v0,mul_zero,zero_mul,zero_add,add_zero] using j2
    exact (mul_eq_zero.mp calc').resolve_left m1
  have jdd : J.derivative.derivative=0 := B6407GradedShear.second_derivative_zero J
  have t3 := congrArg (fun p : K[X] => p.derivative.eval x) clear
  have t3' : (a.eval x)^2*(hasseDeriv 3 J).eval x=0 := by
    simpa only [op,derivative_add,derivative_mul,derivative_square,derivative_hasse_two,
      eval_add,eval_mul,eval_pow,eval_zero,derivative_zero,j0,j1,j2,jdd,
      mul_zero,zero_mul,zero_add,add_zero] using t3
  have j3 := (mul_eq_zero.mp t3').resolve_left (pow_ne_zero _ an)
  have v2 : (hasseDeriv 2 V).eval x=0 := by
    have q : M.derivative.eval x*(hasseDeriv 2 V).eval x=0 := by
      simpa only [J,hasse_three_product_at_zero M V x m0 v0 v1] using j3
    exact (mul_eq_zero.mp q).resolve_left m1
  apply B6401Table4Common.pow_dvd_of_shift_coeff_zero
  intro n hn
  rw [show V.comp (C x+X)=taylor x V by simp [taylor_apply,add_comm],taylor_coeff]
  interval_cases n
  · simpa only [hasseDeriv_zero,LinearMap.id_apply] using v0
  · simpa only [hasseDeriv_one] using v1
  · exact v2

/-- At a shared simple root the common linear factor can be removed before
taking the ratio jet. The restored contact has order at least four. -/
theorem shared_simple_ratio_four (a c M κ : K[X]) (x r : K)
    (hκ : hasseDeriv 2 M=κ*M.derivative) (m0 : M.eval x=0)
    (m1 : M.derivative.eval x≠0) (az : a.eval x=0)
    (simple : a.derivative.eval x≠0)
    (cube : (X-C x)^3∣c-a*C r)
    (kill : op a κ (M*c)=0) :
    (X-C x)^4∣c-a*C r := by
  let ℓ := X-C x
  have ac : ℓ∣a := dvd_iff_isRoot.mpr az
  have cc : ℓ∣c := by
    have ll : ℓ∣ℓ^3 := by simpa only [pow_one] using (pow_dvd_pow ℓ (by decide : 1≤3))
    have t : ℓ∣c-a*C r := ll.trans cube
    have u := dvd_add t (dvd_mul_of_dvd_left ac (C r))
    simpa only [sub_add_cancel] using u
  obtain ⟨a₀,ha⟩ := ac
  obtain ⟨c₀,hc⟩ := cc
  have un : a₀.eval x≠0 := by
    intro z
    apply simple
    rw [ha,derivative_mul]
    simp [ℓ,z]
  have e : c-a*C r=ℓ*(c₀-a₀*C r) := by rw [ha,hc]; ring
  have lb : ℓ^2∣c₀-a₀*C r := by
    change ℓ^3∣c-a*C r at cube
    rw [e,show ℓ^3=ℓ*ℓ^2 by ring] at cube
    exact (mul_dvd_mul_iff_left (X_sub_C_ne_zero x)).mp cube
  have ratio : c₀.eval x=a₀.eval x*r := by
    have ll : ℓ∣ℓ^2 := by simpa only [pow_one] using (pow_dvd_pow ℓ (by decide : 1≤2))
    have t : ℓ∣c₀-a₀*C r := ll.trans lb
    have q := dvd_iff_isRoot.mp t
    change (c₀-a₀*C r).eval x=0 at q
    simpa [eval_sub,eval_mul,sub_eq_zero] using q
  have cut : op a₀ κ (M*c₀)=0 := by
    rw [ha,hc,show M*(ℓ*c₀)=ℓ*(M*c₀) by ring,op_common_factor] at kill
    exact (mul_eq_zero.mp kill).resolve_left (pow_ne_zero _ (X_sub_C_ne_zero x))
  rw [e,show ℓ^4=ℓ*ℓ^3 by ring]
  exact mul_dvd_mul_left ℓ (unit_ratio_cube a₀ c₀ M κ x r hκ m0 m1 un ratio cut)

end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddle
end UnitOfZeroMiddleBootstrap6407

-- Source unit TripleGate46.lean
section UnitOfTripleGate46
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
    (∑ i, ((if i∈G then 4 else 0)+(if 3≤k i then 3 else 0))) =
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
  let w (i : I) := (if i∈G then 4 else 0)+(if 3≤D.k i then 3 else 0)
  have dv (i : I) (_ : i∈(Finset.univ : Finset I)) :
      (X-C (BinaryIRSProfile.domain i))^(w i) ∣ P := by
    have rb := receiverOrder46 D i
    have md := B6407HighThreeProfile.native_middle_contact (D:=D) i
    by_cases three : 3≤D.k i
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
end UnitOfTripleGate46

-- Source unit HasseEliminantRoot6407.lean
section UnitOfHasseEliminantRoot6407
set_option Elab.async false

-- merged module HasseEliminant6407
section Merged_HasseEliminant6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HasseEliminant

open Polynomial B6407ExteriorHasse
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 5500

section Field
variable {K : Type*} [Field K] [CharP K 2]

noncomputable def L (κ T : K[X]) : K[X] :=
  hasseDeriv 2 T+κ*T.derivative





end Field


open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6407Table4Common B6407ExteriorNative
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X






end ProximityPrize.SubmissionBinaryLower.B6407HasseEliminant

end Merged_HasseEliminant6407

-- merged module HasseEliminantRoot6407
section Merged_HasseEliminantRoot6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HasseEliminant

open Polynomial B6407ExteriorHasse
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5700

section Field
variable {K : Type*} [Field K] [CharP K 2]

theorem derivative_hasse2 (T : K[X]) : (hasseDeriv 2 T).derivative=hasseDeriv 3 T := by
  have e := LinearMap.congr_fun (hasseDeriv_comp (R:=K) 1 2) T
  simp only [LinearMap.comp_apply,LinearMap.smul_apply,hasseDeriv_one] at e
  change (hasseDeriv 2 T).derivative=_
  have three : (3:K[X])=1 := by
    have two : (2:K[X])=0 := CharP.cast_eq_zero _ 2
    linear_combination two
  change _ = 3 • _ at e
  have h : ((3:ℕ):K[X])=1 := by exact_mod_cast three
  simpa only [nsmul_eq_mul,h,one_mul] using e




end Field

open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6407Table4Common B6407ExteriorNative
local notation "K" => BinaryIRSProfile.Field
local notation "E" => AlgebraicClosure BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X




end ProximityPrize.SubmissionBinaryLower.B6407HasseEliminant

end Merged_HasseEliminantRoot6407
end UnitOfHasseEliminantRoot6407

-- Source unit NativePlaceFourth6407.lean
section UnitOfNativePlaceFourth6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407Table4Common B6407ExteriorNative B6407ExteriorHasse B6407Table4Common.KerD45Data
open B6407Table4Common.KerD45Syzygy
open B6407HasseEliminant B6407TerminalResultant B6401Params B6407P0Profile
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1700000

local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
local notation (priority := high) "X" => Polynomial.X

private theorem hasse2_derivative_eq_hasse3 (P : K[X]) :
    hasseDeriv 2 P.derivative = hasseDeriv 3 P := by
  have e := LinearMap.congr_fun (hasseDeriv_comp (R := K) 2 1) P
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, hasseDeriv_one] at e
  change _ = 3 • _ at e
  have h : ((3 : ℕ) : K[X]) = 1 := by
    have two : (2 : K[X]) = 0 := CharP.cast_eq_zero _ 2
    norm_cast at two ⊢
  simpa only [nsmul_eq_mul, h, one_mul] using e

private theorem fourth_of_flat (P : K[X]) (hd : P.derivative = 0)
    (h₂ : hasseDeriv 2 P = 0) : ∃ U : K[X], P = U^4 := by
  obtain ⟨Q, hq⟩ := (derivative_eq_zero_iff_sq P).mp hd
  rw [hq, hasse2_square] at h₂
  obtain ⟨U, hu⟩ := (derivative_eq_zero_iff_sq Q).mp (sq_eq_zero_iff.mp h₂)
  exact ⟨U, by rw [hq, hu, ← pow_mul]⟩

private theorem L_mul_cube (a κ J : K[X]) :
    L κ (a^3 * J) = a * op a κ J := by
  unfold L op
  rw [show a^3 = a^2*a by ring]
  simp only [hasse2_mul, hasse2_square, derivative_mul, derivative_square, zero_mul, zero_add]
  ring

/-- The Hasse equation determines the two fourth-power components polynomially. -/
theorem polynomial_fourth_components (P M κ : K[X]) (μ : K) (μn : μ ≠ 0)
    (md : M.derivative = C μ) (kd : κ.derivative = 0)
    (mh : hasseDeriv 2 M = κ * M.derivative) (flat : L κ P = 0) :
    ∃ A B : K[X], P = A^4 + M*B^4 := by
  have p3 : hasseDeriv 3 P = 0 := by
    have e := congrArg Polynomial.derivative flat
    rw [L, derivative_add, derivative_hasse2, derivative_mul, kd,
      B6407ScaledShearPullback.derivative_twice_zero, derivative_zero, zero_mul, mul_zero,
      add_zero, add_zero] at e
    exact e
  let Q := C μ⁻¹ * P.derivative
  have qd : Q.derivative = 0 := by
    simp [Q, derivative_mul, B6407ScaledShearPullback.derivative_twice_zero]
  have q₂ : hasseDeriv 2 Q = 0 := by
    simp [Q, hasse2_mul, hasseDeriv_C, hasse2_derivative_eq_hasse3, p3]
  obtain ⟨B, b⟩ := fourth_of_flat Q qd q₂
  have pd : P.derivative = M.derivative*B^4 := by
    rw [md, ← b]
    unfold Q
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ μn, map_one, one_mul]
  have p₂ : hasseDeriv 2 P = hasseDeriv 2 M * B^4 := by
    rw [mh, mul_assoc, ← pd]
    unfold L at flat
    exact eq_neg_of_add_eq_zero_left flat |>.trans (CharTwo.neg_eq _)
  let J := P - M*B^4
  have jd : J.derivative = 0 := by
    simp only [J, derivative_sub, derivative_mul, derivative_fourth, mul_zero, add_zero,
      ← pd, sub_self]
  have j₂ : hasseDeriv 2 J = 0 := by
    simp only [J, map_sub, hasse2_mul, derivative_fourth, hasse2_fourth, mul_zero, add_zero,
      ← p₂, sub_self]
  obtain ⟨A, hA⟩ := fourth_of_flat J jd j₂
  exact ⟨A, B, by exact sub_eq_iff_eq_add.mp hA⟩

/-- Clear the plane denominator once, then apply the polynomial Hasse equation. -/
theorem native_fourth_normal_form_of_hasse_gate {D : KerD45Data} (S : KerD45Syzygy D)
    (κ : K[X]) (kd : κ.natDegree ≤ 0) (mh : hasseDeriv 2 Ndom = κ*Ndom.derivative)
    (gate : op (D.gj 2) κ (Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2)) = 0) :
    ∃ R T : E, (D.f1.map planeMap).eval (planeValue S) / planeMap (D.gj 2) =
      (planeMap Ndom)^3 * R^4 + (planeMap Ndom)^4 * T^4 := by
  let a := D.gj 2
  let b := D.gj 1
  let c := D.gj 0
  let δ := S.p.comp (X^2)
  let M := Ndom
  let H := δ^4*c + δ^2*S.R^2*b + S.R^4*a
  have hg : op a κ (M*H) = 0 := by
    have e : M*H = δ^2*(M*(b*S.R^2+c*δ^2)) + S.R^4*(a*M) := by
      dsimp only [H]
      ring
    rw [e, op_add, op_mul_flat _ _ _ _ (derivative_square _) (by
      rw [hasse2_square, show δ.derivative = 0 from derivative_comp_square _, zero_pow (by decide)]),
      op_mul_flat _ _ _ _ (derivative_fourth _) (hasse2_fourth _), op_aM _ _ _ mh]
    change op a κ (M*(b*S.R^2+c*δ^2)) = 0 at gate
    rw [gate, mul_zero, mul_zero, add_zero]
  obtain ⟨md, μn, _⟩ := locator_structure
  obtain ⟨A, B, parts⟩ := polynomial_fourth_components (a^3*(M*H)) M κ _ μn md
    (derivative_of_natDegree_zero (Nat.eq_zero_of_le_zero kd)) mh (by rw [L_mul_cube, hg, mul_zero])
  have nz (p : K[X]) (hp : p ≠ 0) : planeMap p ≠ 0 :=
    fun h => hp ((IsFractionRing.injective K[X] E) (h.trans (map_zero planeMap).symm))
  have an : planeMap a ≠ 0 := nz _ D.g2_ne_zero
  have dn : planeMap δ ≠ 0 := nz _ (fun h => S.hp ((comp_X_sq_eq_zero_iff _).mp h))
  have mn : planeMap M ≠ 0 := nz _ (fun h => μn (C_eq_zero.mp (by
    change Ndom = 0 at h
    rw [← md, h, derivative_zero])))
  refine ⟨planeMap A / (planeMap a * planeMap M * planeMap δ),
    planeMap B / (planeMap a * planeMap M * planeMap δ), ?_⟩
  have e := congrArg planeMap parts
  simp only [map_mul, map_pow, map_add] at e
  rw [(mapped_native_contact_forms S).1]
  simp only [quartic, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  change (planeMap a*(planeMap S.R/planeMap δ)^4 +
      planeMap b*(planeMap S.R/planeMap δ)^2 + planeMap c)/planeMap a = _
  calc
    _ = (planeMap a ^ 3 * (planeMap M * planeMap H)) /
        (planeMap a ^ 4 * planeMap M * planeMap δ ^ 4) := by
      simp only [H, map_add, map_mul, map_pow]
      field_simp
      ring
    _ = _ := by
      rw [e]
      field_simp
      dsimp only [M]
      ring


theorem native_fourth_normal_form_of_high_sites {D : KerD45Data} (S : KerD45Syzygy D)
    (budget : 2*(D.gj 2).natDegree +
      (Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2)).natDegree < 4*(highPlaneSites S).card) :
    ∃ R T : E, (D.f1.map planeMap).eval (planeValue S) / planeMap (D.gj 2) =
      (planeMap Ndom)^3 * R^4 + (planeMap Ndom)^4 * T^4 := by
  obtain ⟨κ, kd, mh, gate⟩ := hasse_zero_of_high_sites_with_coefficient S budget
  exact native_fourth_normal_form_of_hasse_gate S κ kd mh gate

private theorem card_highPlaneSites {D : KerD45Data} (S : KerD45Syzygy D) :
    (highPlaneSites S).card = S.n2U + S.n3U := by
  classical
  let s := (Finset.univ : Finset BinaryIRSProfile.Index).filter fun i => D.k i = 2 ∧ S.isU0 i
  let t := (Finset.univ : Finset BinaryIRSProfile.Index).filter fun i => 3 ≤ D.k i ∧ S.isU0 i
  have dis : Disjoint s t := by
    apply Finset.disjoint_left.mpr
    intro i hs ht
    have a := ((Finset.mem_filter.mp hs).2).1
    have b := ((Finset.mem_filter.mp ht).2).1
    omega
  have e : highPlaneSites S = s ∪ t := by
    ext i
    simp only [highPlaneSites, planeIndices, Finset.mem_union, s, t, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hu, hi⟩
      by_cases h₂ : D.k i = 2
      · exact Or.inl ⟨h₂, hu⟩
      · exact Or.inr ⟨by omega, hu⟩
    · rintro (⟨hi, hu⟩ | ⟨hi, hu⟩) <;> exact ⟨hu, by omega⟩
  rw [e, Finset.card_union_of_disjoint dis]
  have s_card : s.card = S.n2U := by
    unfold n2U
    apply congrArg Finset.card
    ext i
    simp only [s, Finset.mem_filter]
  have t_card : t.card = S.n3U := by
    unfold n3U
    apply congrArg Finset.card
    ext i
    simp only [t, Finset.mem_filter]
  rw [s_card, t_card]

/-- The native raw-coordinate degree bound pays for the missing off-plane sites. -/
theorem native_hasse_budget_of_profile {D : KerD45Data} (S : KerD45Syzygy D)
    (gate : 7*D.W_F + 2097152 + 8 < 8*(D.n2+2*D.n3)+3*D.n3+23*wY) :
    2*(D.gj 2).natDegree +
      (Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2)).natDegree < 4*(highPlaneSites S).card + 3*D.n3 := by
  classical
  let δ := S.p.comp (X^2)
  let e := max δ.natDegree (S.R.natDegree - wY)
  have lo := D.hWF_lo
  have pd := S.two_mul_natDegree_p_add_Q2_le
  have rd := R_degree_plus_Q2_native S
  have dδ : δ.natDegree + S.Q2.natDegree ≤ 2*D.W_F - 6*wY := by
    simpa only [δ, natDegree_comp_X_sq] using pd
  have redis : (S.R.natDegree - wY) + S.Q2.natDegree ≤ 2*D.W_F - 6*wY + 1 := by
    omega
  have eb : e + S.Q2.natDegree ≤ 2*D.W_F - 6*wY + 1 := by
    change max δ.natDegree (S.R.natDegree - wY) + S.Q2.natDegree ≤ _
    rw [← max_add_add_right]
    exact max_le (dδ.trans (Nat.le_succ _)) redis
  have eq := S.Q2_U_bound
  have qlo : 4*(D.n2 + 2*D.n3) ≤ S.Q2.natDegree + 2*(highPlaneSites S).card := by
    rw [card_highPlaneSites S]
    omega
  have a := D.natDegree_gj_le 2
  have b := D.natDegree_gj_le 1
  have c := D.natDegree_gj_le 0
  norm_num at a b c
  have dR : S.R.natDegree ≤ wY + e := by
    have h : S.R.natDegree - wY ≤ e := le_max_right _ _
    omega
  have dδe : δ.natDegree ≤ e := le_max_left _ _
  have t₁ : (D.gj 1 * S.R^2).natDegree ≤ D.W_F+1-wY+2*e := by
    exact natDegree_mul_le.trans (by rw [natDegree_pow]; omega)
  have t₂ : (D.gj 0 * δ^2).natDegree ≤ D.W_F+1-wY+2*e := by
    exact natDegree_mul_le.trans (by rw [natDegree_pow]; omega)
  have dH : (Ndom*(D.gj 1*S.R^2+D.gj 0*δ^2)).natDegree ≤ 2097152+(D.W_F+1-wY+2*e) := by
    refine natDegree_mul_le.trans ?_
    rw [locator_degree]
    exact Nat.add_le_add_left ((natDegree_add_le _ _).trans (max_le t₁ t₂)) _
  change 2*(D.gj 2).natDegree + (Ndom*(D.gj 1*S.R^2+D.gj 0*δ^2)).natDegree < _
  omega

theorem native_fourth_normal_form_of_profile {D : KerD45Data} (S : KerD45Syzygy D)
    (gate : 7*D.W_F + 2097152 + 8 < 8*(D.n2+2*D.n3)+3*D.n3+23*wY) :
    ∃ R T : E, (D.f1.map planeMap).eval (planeValue S) / planeMap (D.gj 2) =
      (planeMap Ndom)^3 * R^4 + (planeMap Ndom)^4 * T^4 :=
  by
    obtain ⟨κ,kd,mh,kill⟩ := order46_profile S (native_hasse_budget_of_profile S gate)
    exact native_fourth_normal_form_of_hasse_gate S κ kd mh kill


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativePlaceFourth6407

-- Source unit NativePlaceNormalize6407.lean
section UnitOfNativePlaceNormalize6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6407ExteriorHasse

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5500

private theorem cleared_fourth_normalization {F : Type*} [Field F] [CharP F 2]
    (a b c p q M v R T d γ : F[X])
    (pd : p^2=(a*c).derivative) (qd : q^2=(a*b).derivative) (md : M.derivative=γ^4)
    (clear : a*v^4+b*v^2*d^2+c*d^4=a*M^3*R^4+a*M^4*T^4) :
    q*v*d+p*d^2 = a*M*(γ*R)^2 := by
  have e := congrArg (fun U : F[X] => (a*U).derivative) clear
  have lhs : a*(a*v^4+b*v^2*d^2+c*d^4) = (a*v^2)^2+(a*b)*(v*d)^2+(a*c)*d^4 := by ring
  have rhs : a*(a*M^3*R^4+a*M^4*T^4) = (a^2*(M^2*M))*R^4+(a*M^2*T^2)^2 := by ring
  change (a*(a*v^4+b*v^2*d^2+c*d^4)).derivative =
    (a*(a*M^3*R^4+a*M^4*T^4)).derivative at e
  rw [lhs,rhs] at e
  simp only [derivative_add, derivative_mul (f := a*b), derivative_mul (f := a*c),
    derivative_mul (f := a^2*(M^2*M)), derivative_mul (f := a^2), derivative_mul (f := M^2),
    derivative_square, derivative_fourth, zero_mul, mul_zero, zero_add, add_zero,
    md, ← pd, ← qd] at e
  have sq : (q*v*d+p*d^2)^2 = (a*M*(γ*R)^2)^2 := by
    rw [add_pow_char _ _ 2]
    linear_combination e
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp sq).elim id (fun h => h.trans (CharTwo.neg_eq _))

open B6407Table4Common B6407Table4Common.KerD45Data B6407TerminalResultant B6407ExteriorNative
open B6407ProfileTowerMinors B6401Params B6401KerDOrders
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary

local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]

/-- Differentiate the cleared native fourth-power equation to recover the
normalized determinant factor in the true rational function field. -/
theorem native_normalized_plane_fourth {D : KerD45Data} (S : KerD45Syzygy D)
    (p q : K[X]) (pd : p^2=(D.gj 2*D.gj 0).derivative) (qd : q^2=(D.gj 2*D.gj 1).derivative)
    (R T : E) (normal : (D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
      (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4) :
    ∃ γ : K, γ^4=Ndom.coeff 1 ∧
      planeMap q*planeValue S+planeMap p=
        planeMap Ndom*planeMap (D.gj 2)*(planeMap (C γ)*R)^2 := by
  let a := D.gj 2
  let b := D.gj 1
  let c := D.gj 0
  let δ := S.p.comp (X^2)
  obtain ⟨Nr,Dr,drn,hr⟩ := IsFractionRing.div_surjective K[X] R
  obtain ⟨Nt,Dt,dtn,ht⟩ := IsFractionRing.div_surjective K[X] T
  let d := δ*Dr*Dt
  let v := S.R*Dr*Dt
  let r := Nr*δ*Dt
  let t := Nt*δ*Dr
  have nz (f : K[X]) (fn : f ≠ 0) : planeMap f ≠ 0 :=
    fun h => fn ((IsFractionRing.injective K[X] E) (by simpa using h))
  have dnδ : δ ≠ 0 := fun h => S.hp ((comp_X_sq_eq_zero_iff _).mp h)
  have dnDr := nonZeroDivisors.ne_zero drn
  have dnDt := nonZeroDivisors.ne_zero dtn
  have dn : d ≠ 0 := mul_ne_zero (mul_ne_zero dnδ dnDr) dnDt
  have dn' := nz d dn
  have δn' := nz δ dnδ
  have Drn' := nz Dr dnDr
  have Dtn' := nz Dt dnDt
  have an' := nz a D.g2_ne_zero
  have hv : planeValue S=planeMap v/planeMap d := by
    change planeMap S.R/planeMap δ = _
    simp only [d,v,map_mul]
    field_simp
  have hR : R=planeMap r/planeMap d := by
    rw [← hr]
    simp only [d,r,map_mul]
    field_simp
  have hT : T=planeMap t/planeMap d := by
    rw [← ht]
    simp only [d,t,map_mul]
    field_simp
  have normalP : a*v^4+b*v^2*d^2+c*d^4=a*Ndom^3*r^4+a*Ndom^4*t^4 := by
    apply IsFractionRing.injective K[X] E
    simp only [map_add,map_mul,map_pow]
    rw [(mapped_native_contact_forms S).1,hv,hR,hT] at normal
    simp only [quartic,eval_add,eval_mul,eval_pow,eval_X,eval_C] at normal
    change (planeMap a*(planeMap v/planeMap d)^4+planeMap b*(planeMap v/planeMap d)^2+
      planeMap c)/planeMap a = _ at normal
    field_simp at normal
    linear_combination normal
  let γ := (frobEquiv K).symm ((frobEquiv K).symm (Ndom.coeff 1))
  have gamma : γ^4=Ndom.coeff 1 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul]
    dsimp only [γ]
    rw [frobEquiv_symm_sq,frobEquiv_symm_sq]
  have md : Ndom.derivative=(C γ)^4 := by
    rw [locator_structure.1,← map_pow,gamma]
  have e := cleared_fourth_normalization a b c p q Ndom v r t d (C γ) pd qd md normalP
  have e' := congrArg planeMap e
  simp only [map_add,map_mul,map_pow] at e'
  refine ⟨γ,gamma,?_⟩
  rw [hv,hR]
  field_simp
  linear_combination e'

/-- The native zero-P₀ branch supplies a nonzero normalized determinant root
from the fourth-power form and the native minor identities. -/
theorem native_beta_determinant_of_profile {D : KerD45Data} (S : KerD45Syzygy D)
    (p0 : S.P0=0) (gate : 7*D.W_F + 2097152 + 8 < 8*(D.n2+2*D.n3)+3*D.n3+23*wY)
    (p q r : K[X]) (pd : p^2=(D.gj 2*D.gj 0).derivative)
    (qd : q^2=(D.gj 2*D.gj 1).derivative) (rd : r^2=(D.gj 1*D.gj 0).derivative) :
    ∃ T rootK : E, T ≠ 0 ∧ rootK ≠ 0 ∧ rootK = planeMap (D.gj 2)*T^2 ∧
      (planeMap p)^2+planeMap q*planeMap r=(planeMap Ndom)^2*rootK^2 := by
  obtain ⟨R,T,normal⟩ := native_fourth_normal_form_of_profile S gate
  obtain ⟨γ,_,form⟩ := native_normalized_plane_fourth S p q pd qd R T normal
  let δ := S.p.comp (X^2)
  let U := planeMap (C γ)*R
  let rootK := planeMap (D.gj 2)*U^2
  have nz (f : K[X]) (hn : f ≠ 0) : planeMap f ≠ 0 :=
    fun z => hn ((IsFractionRing.injective K[X] E) (by simpa using z))
  have dn := nz δ (fun z => S.hp ((comp_X_sq_eq_zero_iff _).mp z))
  have Mn : planeMap Ndom ≠ 0 := nz _ (fun h => by
    have d := (locator_structure.1)
    have hc := locator_structure.2.1
    rw [h,derivative_zero,coeff_zero,C_0] at d
    exact hc (by rw [h,coeff_zero]))
  have pp : (planeMap p)^2 = planeMap (D.gj 2*D.gj 0).derivative := by rw [← map_pow,pd]
  have qq : (planeMap q)^2 = planeMap (D.gj 2*D.gj 1).derivative := by rw [← map_pow,qd]
  have rr : (planeMap r)^2 = planeMap (D.gj 1*D.gj 0).derivative := by rw [← map_pow,rd]
  have centre : planeMap r = planeMap q*(planeValue S)^2 := by
    let s := (planeMap r+planeMap q*(planeValue S)^2)/(planeMap Ndom)^2
    have e := mapped_native_shifted_minor S (planeMap q) (planeMap r) (planeMap Ndom) s Mn qq rr rfl
    rw [p0,zero_comp,map_zero] at e
    have zs := sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left (mul_ne_zero (pow_ne_zero 3 dn)
      (pow_ne_zero 4 Mn)))
    have h : planeMap r+planeMap q*(planeValue S)^2=0 :=
      (div_eq_zero_iff.mp zs).resolve_right (pow_ne_zero 2 Mn)
    exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)
  have det : (planeMap p)^2+planeMap q*planeMap r=(planeMap Ndom)^2*rootK^2 := by
    have form' : planeMap q*planeValue S+planeMap p = planeMap Ndom*rootK := by
      dsimp only [rootK,U]
      rw [← mul_assoc]
      exact form
    calc
      _ = (planeMap q*planeValue S+planeMap p)^2 := by rw [centre,add_pow_char _ _ 2,mul_pow]; ring
      _ = _ := by rw [form',mul_pow]
  have k4 := mapped_native_k_square S (planeMap p) (planeMap q) (planeMap r) (planeMap Ndom) (rootK^2)
    pp qq rr det.symm
  have qn := nz (S.Q2.comp (X^2)) (fun z => S.Q2_ne_zero ((comp_X_sq_eq_zero_iff _).mp z))
  have kn : rootK ≠ 0 := by
    intro h
    simp only [h,zero_pow (by decide : 2≠0),mul_zero] at k4
    exact mul_ne_zero (pow_ne_zero 2 dn) qn k4.symm
  have Un : U ≠ 0 := fun h => kn (by simp [rootK,h])
  exact ⟨U,rootK,Un,kn,rfl,det⟩


end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitOfNativePlaceNormalize6407
