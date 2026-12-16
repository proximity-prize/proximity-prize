import Mathlib.Algebra.Polynomial.HasseDeriv
import ProximityPrize.SubmissionBinaryLower.GroupOfHomogeneousShearDivisibility6407
import Mathlib.FieldTheory.Separable

-- Source unit ExteriorSimpleRoots6407.lean
section UnitOfExteriorSimpleRoots6407
set_option Elab.async false

-- merged module ExteriorHasse6407
section Merged_ExteriorHasse6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ExteriorHasse

open Polynomial
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
variable {K : Type*} [Field K] [CharP K 2]

theorem hasse2_mul (P Q : K[X]) :
    hasseDeriv 2 (P*Q)=hasseDeriv 2 P*Q+P.derivative*Q.derivative+P*hasseDeriv 2 Q := by
  rw [hasseDeriv_mul]
  have e : Finset.antidiagonal 2={(0,2),(1,1),(2,0)} := by decide
  rw [e]
  simp [hasseDeriv_zero,hasseDeriv_one] <;> ring

theorem derivative_square (P : K[X]) : (P^2).derivative=0 := by
  rw [pow_two, derivative_mul, mul_comm (derivative P) P]
  exact CharTwo.add_self_eq_zero _

theorem hasse2_square (P : K[X]) : hasseDeriv 2 (P^2)=(P.derivative)^2 := by
  rw [pow_two,hasse2_mul]
  have htwo : (2:K[X])=0 := CharP.cast_eq_zero _ 2
  linear_combination htwo*P*hasseDeriv 2 P

theorem derivative_fourth (P : K[X]) : (P^4).derivative=0 := by
  rw [show (4:ℕ)=2*2 by decide,pow_mul,derivative_square]

theorem hasse2_fourth (P : K[X]) : hasseDeriv 2 (P^4)=0 := by
  rw [show (4:ℕ)=2*2 by decide,pow_mul,hasse2_square,derivative_square]
  simp

/-- Polynomial numerator of the second-order Hasse condition applied to
the quotient with spatial denominator a. -/
noncomputable def op (a κ J : K[X]) : K[X] :=
  a^2*hasseDeriv 2 J+(a*a.derivative+κ*a^2)*J.derivative+
    (a*hasseDeriv 2 a+a.derivative^2+κ*a*a.derivative)*J

theorem op_add (a κ U V : K[X]) : op a κ (U+V)=op a κ U+op a κ V := by
  unfold op
  rw [map_add,derivative_add]
  ring

theorem op_mul_flat (a κ U V : K[X]) (d : U.derivative=0) (h : hasseDeriv 2 U=0) :
    op a κ (U*V)=U*op a κ V := by
  unfold op
  simp only [hasse2_mul,derivative_mul,d,h,zero_mul,zero_add]
  ring

theorem op_fourth_dvd (a κ U V : K[X]) (h : U^4∣V) : U^4∣op a κ V := by
  obtain ⟨Q,e⟩ := h
  rw [e,op_mul_flat a κ _ _ (derivative_fourth U) (hasse2_fourth U)]
  exact dvd_mul_right _ _

theorem op_aM (a κ M : K[X]) (h : hasseDeriv 2 M=κ*M.derivative) :
    op a κ (a*M)=0 := by
  unfold op
  rw [hasse2_mul,derivative_mul,h]
  have htwo : (2:K[X])=0 := CharP.cast_eq_zero _ 2
  linear_combination htwo*(a^2*hasseDeriv 2 a*M+a^2*a.derivative*M.derivative+
    κ*a^2*a.derivative*M+a*a.derivative^2*M+κ*a^3*M.derivative)


theorem op_degree (a κ J : K[X]) (T D : ℕ)
    (ha : a.natDegree≤ T) (hk : κ.natDegree≤0) (hJ : J.natDegree≤ D) :
    (op a κ J).natDegree≤2*T+D := by
  have ad := (natDegree_derivative_le a).trans (Nat.sub_le _ _) |>.trans ha
  have hd := (natDegree_hasseDeriv_le a 2).trans (Nat.sub_le _ _) |>.trans ha
  have jd := (natDegree_derivative_le J).trans (Nat.sub_le _ _) |>.trans hJ
  have jh := (natDegree_hasseDeriv_le J 2).trans (Nat.sub_le _ _) |>.trans hJ
  have a2 := natDegree_pow_le_of_le 2 ha
  have k2 : (κ*a^2).natDegree≤2*T := natDegree_mul_le.trans (by omega)
  have ka : (κ*a*a.derivative).natDegree≤2*T := by
    have aa : (κ*a).natDegree≤ T := natDegree_mul_le.trans (by omega)
    exact natDegree_mul_le.trans (by omega)
  have mul1 : (a*a.derivative).natDegree≤2*T := natDegree_mul_le.trans (by omega)
  have mul2 : (a*hasseDeriv 2 a).natDegree≤2*T := natDegree_mul_le.trans (by omega)
  have dg1 : (a*a.derivative+κ*a^2).natDegree≤2*T := (natDegree_add_le _ _).trans (max_le mul1 k2)
  have dg2 : (a*hasseDeriv 2 a+a.derivative^2+κ*a*a.derivative).natDegree≤2*T := by
    apply (natDegree_add_le _ _).trans
    exact max_le ((natDegree_add_le _ _).trans (max_le mul2 (natDegree_pow_le_of_le 2 ad))) ka
  have q1 : (a^2*hasseDeriv 2 J).natDegree≤2*T+D := natDegree_mul_le.trans (by omega)
  have q2 : ((a*a.derivative+κ*a^2)*J.derivative).natDegree≤2*T+D := natDegree_mul_le.trans (by omega)
  have q3 : ((a*hasseDeriv 2 a+a.derivative^2+κ*a*a.derivative)*J).natDegree≤2*T+D :=
    natDegree_mul_le.trans (by omega)
  unfold op
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le q1 q2)) q3)

end ProximityPrize.SubmissionBinaryLower.B6407ExteriorHasse

end Merged_ExteriorHasse6407

-- merged module ExteriorDivisibility6407
section Merged_ExteriorDivisibility6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ExteriorHasse

open Polynomial
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
variable {K : Type*} [Field K] [CharP K 2]

theorem square_dvd_of_root_derivative_zero (δ : K[X]) (x : K)
    (root : δ.eval x=0) (flat : δ.derivative=0) :
    (X-C x)^2∣δ := by
  obtain ⟨p,h⟩ := dvd_iff_isRoot.mpr (show IsRoot δ x from root)
  have dd := congrArg (fun q : K[X] => q.eval x) flat
  rw [h,derivative_mul] at dd
  have pz : p.eval x=0 := by simpa using dd
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr (show IsRoot p x from pz)
  refine ⟨q,?_⟩
  rw [h,hq,pow_two,mul_assoc]

theorem on_plane_cube (a b c δ B : K[X]) (x y : K)
    (plane : B.eval x=δ.eval x*y) (xb : b.eval x=0)
    (root : (X-C x)^3∣a*(C y)^4+b*(C y)^2+c) :
    (X-C x)^3∣a*B^4+δ^2*(b*B^2+c*δ^2) := by
  let ℓ := X-C x
  let q := B-δ*C y
  have q0 : q.eval x=0 := by simp [q,plane]
  have dq : ℓ∣q := dvd_iff_isRoot.mpr (show IsRoot q x from q0)
  have db : ℓ∣b := dvd_iff_isRoot.mpr (show IsRoot b x from xb)
  have B_eq : B=δ*C y+q := by unfold q; ring
  have δtwo : (δ*C y+q)^2=(δ*C y)^2+q^2 := add_pow_char _ _ 2
  have δfour : (δ*C y+q)^4=(δ*C y)^4+q^4 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,δtwo,add_pow_char _ _ 2,←pow_mul,←pow_mul]
  have eq : a*B^4+δ^2*(b*B^2+c*δ^2)=
      δ^4*(a*(C y)^4+b*(C y)^2+c)+a*q^4+δ^2*(b*q^2) := by
    rw [B_eq,δtwo,δfour]
    ring
  have cubeB : ℓ^3∣b*q^2 := by
    rw [show ℓ^3=ℓ*ℓ^2 by ring]
    exact mul_dvd_mul db (pow_dvd_pow_of_dvd dq _)
  rw [eq]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right root _)
    (dvd_mul_of_dvd_right ((pow_dvd_pow ℓ (by decide : 3≤4)).trans (pow_dvd_pow_of_dvd dq 4)) _))
    (dvd_mul_of_dvd_right cubeB _)

theorem op_plane (a b c δ B M κ : K[X]) (hκ : hasseDeriv 2 M=κ*M.derivative)
    (δflat : δ.derivative=0) :
    op a κ (M*(a*B^4+δ^2*(b*B^2+c*δ^2)))=
      δ^2*op a κ (M*(b*B^2+c*δ^2)) := by
  have eq : M*(a*B^4+δ^2*(b*B^2+c*δ^2))=
      B^4*(a*M)+δ^2*(M*(b*B^2+c*δ^2)) := by ring
  have flat : hasseDeriv 2 (δ^2)=0 := by rw [hasse2_square,δflat]; simp
  rw [eq,op_add,op_mul_flat _ _ (B^4) _ (derivative_fourth B) (hasse2_fourth B),op_aM a κ M hκ,
    mul_zero,zero_add,op_mul_flat _ _ (δ^2) _ (derivative_square δ) flat]

theorem op_local_dvd (a b c δ B M κ : K[X]) (hκ : hasseDeriv 2 M=κ*M.derivative)
    (δflat : δ.derivative=0) (x y : K) (dom : M.eval x=0)
    (plane : B.eval x=δ.eval x*y) (xb : b.eval x=0)
    (root : (X-C x)^3∣a*(C y)^4+b*(C y)^2+c) :
    (X-C x)^4∣op a κ (M*(b*B^2+c*δ^2)) := by
  let ℓ := X-C x
  have Md : ℓ∣M := dvd_iff_isRoot.mpr (show IsRoot M x from dom)
  by_cases ndz : δ.eval x=0
  · have Bz : B.eval x=0 := by simp [plane,ndz]
    have Bd : ℓ∣B := dvd_iff_isRoot.mpr (show IsRoot B x from Bz)
    have bd : ℓ∣b := dvd_iff_isRoot.mpr (show IsRoot b x from xb)
    have hd1 : ℓ^3∣b*B^2 := by
      rw [show ℓ^3=ℓ*ℓ^2 by ring]
      exact mul_dvd_mul bd (pow_dvd_pow_of_dvd Bd 2)
    have hd2 : ℓ^3∣c*δ^2 := by
      apply dvd_mul_of_dvd_right
      apply (pow_dvd_pow ℓ (by decide : 3≤4)).trans
      rw [show ℓ^4=(ℓ^2)^2 by ring]
      exact pow_dvd_pow_of_dvd (square_dvd_of_root_derivative_zero δ x ndz δflat) 2
    apply op_fourth_dvd
    rw [show ℓ^4=ℓ*ℓ^3 by ring]
    exact mul_dvd_mul Md (dvd_add hd1 hd2)
  · have cop : IsCoprime ℓ δ := (irreducible_X_sub_C x).coprime_iff_not_dvd.mpr
      (fun h => ndz (dvd_iff_isRoot.mp h))
    have ml : ℓ^4∣M*(a*B^4+δ^2*(b*B^2+c*δ^2)) := by
      rw [show ℓ^4=ℓ*ℓ^3 by ring]
      exact mul_dvd_mul Md (on_plane_cube a b c δ B x y plane xb root)
    have dd := op_fourth_dvd a κ ℓ _ ml
    rw [op_plane a b c δ B M κ hκ δflat] at dd
    exact (show IsCoprime (ℓ^4) (δ^2) from cop.pow).dvd_of_dvd_mul_left dd


end ProximityPrize.SubmissionBinaryLower.B6407ExteriorHasse

end Merged_ExteriorDivisibility6407

-- merged module ExteriorSimpleRoots6407
section Merged_ExteriorSimpleRoots6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ExteriorHasse

open Polynomial
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
local notation (priority := high) "X" => Polynomial.X
variable {K : Type*} [Field K] [CharP K 2]

theorem derivative_comp_square (P : K[X]) : (P.comp (X^2)).derivative=0 := by
  rw [derivative_comp,derivative_square,zero_mul]

theorem syzygy_numerator_derivative (b c : K[X]) :
    (b.comp (X^2)+X*c.comp (X^2)).derivative=c.comp (X^2) := by
  rw [derivative_add,derivative_mul,derivative_comp_square,derivative_comp_square,
    derivative_X,one_mul,mul_zero,add_zero,zero_add]





end ProximityPrize.SubmissionBinaryLower.B6407ExteriorHasse

end Merged_ExteriorSimpleRoots6407
end UnitOfExteriorSimpleRoots6407

-- Source unit ExteriorRootCount6407.lean
section UnitOfExteriorRootCount6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407ExteriorHasse

open Polynomial B6407ScaledShearPullback B6407HomogeneousShear
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000
local notation (priority := high) "X" => Polynomial.X
variable {K : Type*} [Field K] [CharP K 2]


theorem denominator_factor (a : K[X]) (an : a≠0) :
    ∃ g : K[X],g≠0 ∧ g.derivative=0 ∧ g*denominator a=a := by
  let d := denominator a
  let g := EuclideanDomain.gcd a a.derivative
  have ga : g∣a := EuclideanDomain.gcd_dvd_left _ _
  have gn : g≠0 := fun z => an (by simpa [z] using ga)
  have fact : g*d=a := EuclideanDomain.mul_div_cancel' gn ga
  obtain ⟨dn,rel⟩ := denominator_nonzero_and_relation a an
  have df : d*a.derivative=d.derivative*a := rel
  have dg := congrArg derivative fact
  rw [derivative_mul] at dg
  have flat : g.derivative=0 := by
    have zero : g.derivative*d*d=0 := by
      have e : d.derivative*(g*d)=d.derivative*a := congrArg (d.derivative * ·) fact
      linear_combination d*dg+df-e
    exact ((mul_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right dn)).resolve_right dn)
  exact ⟨g,gn,flat,fact⟩



end ProximityPrize.SubmissionBinaryLower.B6407ExteriorHasse
end UnitOfExteriorRootCount6407
