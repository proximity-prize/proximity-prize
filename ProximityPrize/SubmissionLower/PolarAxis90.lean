import ProximityPrize.SubmissionLower.PolarFlow90

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Band78A1.Chart90
open Finset Polynomial Module
open scoped Classical
open K1_14 (FX L atX seedEmbedding)
open K1_14_2 (Ambient toJet ODE jetMarkHom toRoot rootSeeds rootIncl)
open K1_14_2_2 (jetPlaneIncl fixedIncl)
open K1_14_3 (fixedEmbedding)
abbrev cX : FX →+* Ambient := MvPolynomial.C
abbrev yo : Ambient := MvPolynomial.X 2
abbrev zo : Ambient := MvPolynomial.X 3

@[simp] lemma incl_c (a:FX) :
  jetPlaneIncl (Polynomial.C (Polynomial.C a))=cX a:=by
  simp [jetPlaneIncl,toJet,fixedIncl,fixedEmbedding,toRoot,rootSeeds,rootIncl,cX]
@[simp] lemma incl_y :
  jetPlaneIncl (Polynomial.C Polynomial.X)=yo:=by
  simp [jetPlaneIncl,toJet,fixedIncl,fixedEmbedding,toRoot,rootSeeds,rootIncl,yo]
@[simp] lemma incl_z :
  jetPlaneIncl Polynomial.X=zo:=by
  simp [jetPlaneIncl,toJet,fixedIncl,fixedEmbedding,toRoot,rootSeeds,rootIncl,zo]

lemma axis_ind {P:Ambient→Prop}
    (c:∀ a:FX,P (cX a)) (y:P yo) (z:P zo)
    (ad:∀a b,P a→P b→P (a+b)) (mu:∀a b,P a→P b→P (a*b))
    (f:ODE) : P (jetPlaneIncl f):=by
  induction f using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add]; exact ad _ _ ha hb
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,incl_z]
    apply mu
    · induction a using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add,map_add]; exact ad _ _ ha hb
      | monomial k b =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,incl_c,incl_y]
        apply mu _ _ (c _)
        induction k with
        | zero => simpa [cX] using c 1
        | succ k ih => rw [pow_succ];exact mu _ _ ih y
    · induction n with
      | zero => simpa [cX] using c 1
      | succ k ih => rw [pow_succ];exact mu _ _ ih z

open MvPolynomial
lemma d_axis (i:Fin 4) (h:i≠2) (k:i≠3) (f:ODE) : pderiv i (jetPlaneIncl f)=0:=by
  refine axis_ind (P:=fun a=>pderiv i a=0) ?_ ?_ ?_ ?_ ?_ f
  · intro a; simp [cX]
  · simp [yo,pderiv_X,Pi.single_apply,h,Ne.symm h]
  · simp [zo,pderiv_X,Pi.single_apply,k,Ne.symm k]
  · intro a b ha hb; rw [map_add,ha,hb,add_zero]
  · intro a b ha hb; rw [pderiv_mul,ha,hb,mul_zero,zero_mul,add_zero]

lemma d_axis_z (f:ODE) : pderiv 3 (jetPlaneIncl f)=jetPlaneIncl f.derivative:=by
  induction f using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add,ha,hb]
  | monomial n a =>
    have h:pderiv 3 (jetPlaneIncl (Polynomial.C a))=0:=by
      induction a using Polynomial.induction_on' with
      | add a b ha hb => simp [ha,hb]
      | monomial i b =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow,incl_c,incl_y]
        simp [cX,yo,pderiv_mul,pderiv_pow,pderiv_X,Pi.single_apply]
    rw [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.derivative_C_mul,Polynomial.derivative_X_pow,
        map_mul jetPlaneIncl,map_pow jetPlaneIncl,map_mul jetPlaneIncl,map_mul jetPlaneIncl,map_pow jetPlaneIncl,incl_z,Polynomial.C_eq_natCast,map_natCast jetPlaneIncl,pderiv_mul,h]
    simp [zo,pderiv_pow,pderiv_X,Pi.single_apply]

end Band78A1.Chart90
end

