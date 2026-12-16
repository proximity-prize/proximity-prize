import ProximityPrize.SubmissionBinaryLower.ReceiverSecantFoundation6411
import ProximityPrize.SubmissionBinaryLower.NativePlaceFourth6407
open Polynomial
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open B6401FactorBound B6402HardFactor B6401Params B6407Table4Common B6407NativeLabelAssembly B6407ZeroMiddle
open B6407ExteriorNative B6407ExteriorHasse B6407HasseEliminant B6407Table4Common.KerD45Data
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
set_option autoImplicit false
set_option maxHeartbeats 1200000

private theorem cube_flat (a κ J : K[X]) :
    L κ (a^3*J)=a*op a κ J := by
  unfold L op
  rw [show a^3=a^2*a by ring]
  simp only [hasse2_mul,hasse2_square,derivative_mul,derivative_square,zero_mul,zero_add]
  ring

/-- The Hasse equation of the native unshifted quartic gives a true rational interpolation of
    the full positive-order received word. Its numerator fourth power is determined by the spatial derivative. -/
theorem zero_middle_unshifted_receiver6411 (D : KerD45Data) (mid : D.gj 1=0)
    (κ : K[X]) (kd : κ.natDegree≤0) (mh : hasseDeriv 2 Ndom=κ*Ndom.derivative)
    (kill : op (D.gj 2) κ (Ndom*D.gj 0)=0) : ∃ B : K[X],
    C (Ndom.coeff 1)*B^4=((D.gj 2)^3*(Ndom*D.gj 0)).derivative ∧
    (∀ i:I, 1≤D.k i → B.eval (BinaryIRSProfile.domain i)=
      (D.gj 2).eval (BinaryIRSProfile.domain i)*D.y i) ∧
    4*B.natDegree≤3*(D.gj 2).natDegree+Ndom.natDegree+(D.gj 0).natDegree := by
  obtain ⟨md,μn,_⟩ := locator_structure
  let a := D.gj 2
  let c := D.gj 0
  let Q := a^3*(Ndom*c)
  have flat : L κ Q=0 := by change L κ (a^3*(Ndom*c))=0; rw [cube_flat,show op a κ (Ndom*c)=0 from kill,mul_zero]
  obtain ⟨A,B,parts⟩ := polynomial_fourth_components Q Ndom κ _ μn md
    (derivative_of_natDegree_zero (Nat.eq_zero_of_le_zero kd)) mh flat
  have der := congrArg Polynomial.derivative parts
  simp only [derivative_add,derivative_mul,derivative_fourth,md,zero_add,mul_zero,add_zero] at der
  refine ⟨B,der.symm,?_,?_⟩
  · intro i hi
    let x := BinaryIRSProfile.domain i
    have dv := native_receiver_power D mid i
    have vd := (pow_dvd_pow (X-C x) (by omega : 1≤2*D.k i-1)).trans dv
    rw [pow_one] at vd
    have zero := dvd_iff_isRoot.mp vd
    have receiver : a.eval x*(D.y i)^4+c.eval x=0 := by
      simpa only [IsRoot,a,c,eval_add,eval_mul,eval_pow,eval_C] using zero
    have mz : Ndom.eval x=0 := locator_root i
    have val := congrArg (fun p:K[X] => p.eval x) der
    simp only [Q,derivative_mul,md,eval_add,eval_mul,eval_pow,eval_C,mz,zero_mul,
      mul_zero,add_zero,zero_add] at val
    apply (iterateFrobenius_inj K 2 2)
    change (B.eval x)^4=(a.eval x*D.y i)^4
    rw [mul_pow]
    apply mul_left_cancel₀ μn
    have cz : c.eval x = a.eval x*(D.y i)^4 := by
      linear_combination receiver - CharTwo.add_self_eq_zero (a.eval x*(D.y i)^4)
    rw [cz] at val
    linear_combination -val
  · have bd := natDegree_derivative_le Q
    have qd := natDegree_mul_le (p:=a^3) (q:=Ndom*c)
    have cd := natDegree_mul_le (p:=Ndom) (q:=c)
    have eq := congrArg natDegree der
    rw [natDegree_C_mul μn,natDegree_pow] at eq
    rw [natDegree_pow] at qd
    change 4*B.natDegree≤3*a.natDegree+Ndom.natDegree+c.natDegree
    change Q.natDegree≤3*a.natDegree+(Ndom*c).natDegree at qd
    omega

#print axioms zero_middle_unshifted_receiver6411
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
