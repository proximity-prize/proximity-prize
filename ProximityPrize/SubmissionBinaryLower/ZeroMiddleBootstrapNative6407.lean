import ProximityPrize.SubmissionBinaryLower.ZeroMiddleBootstrap6407
import ProximityPrize.SubmissionBinaryLower.ExteriorLocator6407
import ProximityPrize.SubmissionBinaryLower.PrefixRawProfile6407
import ProximityPrize.SubmissionBinaryLower.PrefixExactOrder6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddle

open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params B6401ContactKerD B6401QuotInterp B6401KerDOrders
open B6407Table4Common B6407Table4Common.KerD45Data B6407ExteriorHasse B6407Prefix
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 5500
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X

theorem native_zero_middle_slope (D : KerD45Data) (mid : D.gj 1=0) :
    D.f1=C (D.gj 2)*X^4+C (D.gj 0) := by
  rw [D.f1_eq_sum,Fin.sum_univ_three]
  norm_num [mid,add_comm]

private theorem shifted_slope (D : KerD45Data) (mid : D.gj 1=0) (x y : K) :
    shiftBi x y D.f1=C ((D.gj 2).comp (C x+X))*X^4+
      C ((D.gj 2*(C y)^4+D.gj 0).comp (C x+X)) := by
  have t : (C (C y)+X : BiPoly K)^4=(C (C y))^4+X^4 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,←pow_mul,←pow_mul]
  rw [native_zero_middle_slope D mid,shiftBi_add,shiftBi_mul,shiftBi_C,shiftBi_pow,shiftBi_X,t,
    shiftBi_C,mul_add]
  simp only [←map_pow,←map_mul,add_comp,mul_comp,C_comp]
  rw [map_add]
  ring

theorem native_receiver_power (D : KerD45Data) (mid : D.gj 1=0) (i : I) :
    (X-C (BinaryIRSProfile.domain i))^(2*D.k i-1)∣D.gj 2*(C (D.y i))^4+D.gj 0 := by
  apply pow_dvd_of_shift_coeff_zero
  intro n hn
  have h := (D.local_biMult_f0_f1 i).2 n 0 (by omega)
  change ((shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1).coeff 0).coeff n=0 at h
  rw [shifted_slope D mid] at h
  simpa only [coeff_add,coeff_C_mul_X_pow,if_neg (by decide : (0:ℕ)≠4),
    zero_add,coeff_C,ite_true] using h

theorem native_operator_zero (D : KerD45Data) (mid : D.gj 1=0)
    (load : 2*(D.W_F+1-5*wY)+2097152+(D.W_F+1-wY)<
      4*((Finset.univ : Finset I).filter fun i=>2≤D.k i).card) :
    ∃ κ : K[X],hasseDeriv 2 Ndom=κ*Ndom.derivative ∧ op (D.gj 2) κ (Ndom*D.gj 0)=0 := by
  obtain ⟨κ,kd,rel⟩ := B6407ExteriorNative.locator_operator_coefficient
  refine ⟨κ,rel,?_⟩
  apply operator_zero_on BinaryIRSProfile.domain D.y
    ((Finset.univ : Finset I).filter fun i=>2≤D.k i) (D.gj 2) (D.gj 0) Ndom κ rel kd
  · intro i hi
    have k := (Finset.mem_filter.mp hi).2
    exact (pow_dvd_pow _ (by omega : 3≤2*D.k i-1)).trans (native_receiver_power D mid i)
  · intro i _
    exact B6407ExteriorNative.locator_root i
  · have a := D.natDegree_gj_le 2
    have c := D.natDegree_gj_le 0
    have M := B6407ExteriorNative.locator_degree
    have da : (D.gj 2).natDegree≤D.W_F+1-5*wY := a
    have dc : (D.gj 0).natDegree≤D.W_F+1-wY := c
    omega

private theorem locator_derivative_nonzero (i : I) :
    Ndom.derivative.eval (BinaryIRSProfile.domain i)≠0 := by
  obtain ⟨d,n,_⟩ := B6407ExteriorNative.locator_structure
  rwa [d,eval_C]










/-- Every fitting graph at a simple exceptional order-two site spends
at least four orders of the specialized slope coefficient. -/
theorem simple_exceptional_two_fit_four (D : KerD45Data) (mid : D.gj 1=0) (i : I)
    (two : D.k i=2) (az : (D.gj 2).eval (BinaryIRSProfile.domain i)=0)
    (simple : (D.gj 2).derivative.eval (BinaryIRSProfile.domain i)≠0)
    (κ : K[X]) (hκ : hasseDeriv 2 Ndom=κ*Ndom.derivative)
    (kill : op (D.gj 2) κ (Ndom*D.gj 0)=0)
    (P : K[X]) (fit : P.eval (BinaryIRSProfile.domain i)=D.y i) :
    (X-C (BinaryIRSProfile.domain i))^4∣D.f1.eval P := by
  let x := BinaryIRSProfile.domain i
  let y := D.y i
  have cube := native_receiver_power D mid i
  rw [two] at cube
  have c3 : (X-C x)^3∣D.gj 0-D.gj 2*C (y^4) := by
    simpa only [CharTwo.sub_eq_add,←map_pow,add_comm] using cube
  have four := shared_simple_ratio_four (D.gj 2) (D.gj 0) Ndom κ x (y^4) hκ
    (B6407ExteriorNative.locator_root i) (locator_derivative_nonzero i) az simple c3 kill
  have u : (X-C x)∣P-C y := dvd_iff_isRoot.mpr (by simp [IsRoot,x,y,fit])
  have pw : P^4=(C y)^4+(P-C y)^4 := by
    conv_lhs => rw [show P=C y+(P-C y) by ring]
    rw [show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,←pow_mul,←pow_mul]
  rw [native_zero_middle_slope D mid,eval_add,eval_mul,eval_C,eval_pow,eval_X,eval_C,pw,
    show D.gj 2*((C y)^4+(P-C y)^4)+D.gj 0=
        (D.gj 0+D.gj 2*(C y)^4)+D.gj 2*(P-C y)^4 by ring]
  exact dvd_add (by simpa only [CharTwo.sub_eq_add,←map_pow] using four)
    (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd u 4) _)

end ProximityPrize.SubmissionBinaryLower.B6407ZeroMiddle
