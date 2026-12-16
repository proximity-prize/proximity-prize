import ProximityPrize.SubmissionLower.TarTrace90

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Band78A1.Chart90
open Finset Polynomial Module
open scoped Classical

namespace TarDX
open K1_14 (L FX atX seedEmbedding liftPoly)
open K1_14_2_4 K1_14_2_4_2
open P1 (K I node p)
open MvPolynomial
variable {n g H : ℕ} {U:Finset K} {s:K→Polynomial K}

open K1_14_6_1 (derivativeAt Dx Dx_mul rationalJet rationalJet_incl)
variable {W:Type} [Field W] {A:RegularChart U s g H n} {d r:ℕ}
namespace Frame
variable (b:Frame A W)

theorem shifted_value (z:K) (a:U) :
    (Polynomial.map (algebraMap L FX) (shifted s z a)).eval (center-seedEmbedding z)=atX (s a.val):=by
  unfold shifted
  rw [Polynomial.taylor_apply,Polynomial.map_comp,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,
    Polynomial.eval_comp, Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
  have e (z:K):algebraMap L FX (algebraMap K L z)=seedEmbedding z:=by
    rw [IsScalarTower.algebraMap_apply L (Polynomial L) FX]
    rfl
  rw [e,sub_add_cancel,liftPoly,Polynomial.map_map]
  have h:(algebraMap L FX).comp (algebraMap K L)=seedEmbedding:=RingHom.ext e
  rw [h,eval_center]
theorem trace_mark (z:K) (B:Fin (g+1)→U→Polynomial L)
    (h:Narrow (paramAt A) (shifted s z) g r B)
    (q:Fin (g+1)→ℕ→ParameterRing n)
    (eq:∀k i (a:U),MvPolynomial.eval (A.parameter a.val) (q k i)=(B k a).coeff i)
    (a:U) : markEval (A.parameter a.val) (s a.val) (traceQ q z r)=0:=by
  let ψ:=markEval (A.parameter a.val) (s a.val)
  let i:Polynomial L→+*FX:=Polynomial.eval₂RingHom (algebraMap L FX) (center-seedEmbedding z)
  have st:i (shifted s z a)=atX (s a.val):=by
    rw [←shifted_value (s:=s) z a,Polynomial.eval_map]
    rfl
  have ep (k:Fin (g+1)): ψ (∑j∈range r,param n (q k j)*powerX j z)=i (B k a):=by
    have d:(Polynomial.map (algebraMap L FX) (B k a)).natDegree<r:=
      Polynomial.natDegree_map_le.trans_lt (h.2.1 k a)
    have ew: i (B k a)=(Polynomial.map (algebraMap L FX) (B k a)).eval (center-seedEmbedding z):=by
      rw [Polynomial.eval_map];rfl
    rw [ew,Polynomial.eval_eq_sum_range' d,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul,param_mark,eq,Polynomial.coeff_map,powerX,MvPolynomial.eval_C]
  have er:=congrArg i (h.2.2.2 a)
  simp only [map_sum,map_mul,map_pow,map_zero,st] at er
  unfold traceQ
  rw [map_sum]
  have vv: ψ ordinate=atX (s a.val):=MvPolynomial.eval_X _
  change (∑k:Fin (g+1),ψ _)=0
  simp only [map_mul ψ,ep]
  simp only [map_pow,vv]
  exact er
end Frame
end TarDX

end Band78A1.Chart90
end

