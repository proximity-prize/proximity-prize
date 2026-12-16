import ProximityPrize.SubmissionBinaryLower.QuarticPencil6407
import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearLine6407
import ProximityPrize.SubmissionBinaryLower.B6401Table4Common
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
theorem operator_zero_on {I : Type*} (x : I↪K) (y : I→ K) (high : Finset I)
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
