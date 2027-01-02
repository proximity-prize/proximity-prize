import ProximityPrize.SubmissionBinaryLower.ProbeGrid72
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.DE.umB
open Polynomial
open scoped Classical BigOperators
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F}{D P B:ℕ}{h l p:F[X]}
abbrev Ix:=Fin 3×Fin 4
def shape(h l:F[X])(a b:F)(i:Ix):F[X]:=
 C a^(2-i.1.val)*(C a*h-C b)^i.1.val*l^i.2.val
lemma fO3(f:Frame S P D h l p)(E:h.natDegree=D)
 (bound:p.natDegree<=S.e.natDegree)
 (n:∀a b:F,a≠0->aoe P (shape h l a b))(k r:ℕ)
 (g:2*S.e.natDegree+k<=B)(s:0<r)(low:r<=P)
 (high:2*D+3*S.U.natDegree+k<(B+1)*r)
 (m:(2*S.e.natDegree+k+1)*r<12*(k+1)):Pb S B:=by
 by_contra G
 let c:=S.e.natDegree
 let v:=S.e^S.ℓ
 let t:=OX S.e*C h-OX p
 let W (i:Ix):F[X][X]:=OX S.e^(2-i.1.val)*t^i.1.val*C (l^i.2.val)
 let T (i:Ix):F[X]:=h^i.1.val*(S.U^i.2.val*v^(3-i.2.val))
 have u:t.natDegree<=c:=by
  apply(natDegree_sub_le _ _).trans
  exact max_le ((natDegree_mul_C_le _ _).trans (aev _)) ((aev p).trans bound)
 have o:(OX S.e).natDegree<=c:=aev _
 have d (i:Ix):(2-i.1.val)*c+i.1.val*c=2*c:=by
  rw[<-add_mul,Nat.sub_add_cancel (by omega)]
 apply via (c:=2*c) G W T (2*D+3*S.U.natDegree) 2 (3*S.ℓ) _ _ _ _ g s
    (by rw[f.len];exact low) high (by simpa [Ix] using m)
 ·intro i
  refine(natDegree_mul_C_le _ _).trans (natDegree_mul_le.trans ?_)
  rw[natDegree_pow,natDegree_pow,<-d i]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ o) (Nat.mul_le_mul_left _ u)
 ·intro i
  have J:v.natDegree<=S.U.natDegree:=by
   unfold v
   rw[natDegree_pow,f.len,f.top];omega
  refine natDegree_mul_le.trans (Nat.add_le_add ?_ (natDegree_mul_le.trans ?_))
  ·rw[natDegree_pow,E];exact Nat.mul_le_mul_right _ (by omega)
  rw[natDegree_pow,natDegree_pow]
  refine(Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ J)).trans ?_
  rw[<-add_mul,Nat.add_sub_of_le (by omega)]
 ·intro R _ _ σ x y nil w z K i
  have ej:(S.e.eval₂ σ x)*((eval₂RingHom σ (x+y)) h)=see σ x y t:=by
   rw[f.ej,eval₂_add,eval₂_mul] at w
   rw[coe_eval₂RingHom,f.high R σ x y]
   unfold t
   rw[map_sub,map_mul,ajZ,ats,ajZ]
   linear_combination w
  obtain⟨j,hj'⟩:=f.pow
  have q:=nil
  rw[f.len,hj'] at q
  have A:(eval₂RingHom σ (x+y)) v=(S.e.eval₂ σ x)^S.ℓ:=by
   unfold v
   rw[map_pow,f.len,hj',coe_eval₂RingHom,axz σ x y j q]
  have eu:(eval₂RingHom σ (x+y)) S.U=(S.e.eval₂ σ x)^S.ℓ*l.eval₂ σ y:=by
   rw[f.eu,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow,f.len,hj'] at z
   rw[f.eu,map_add,map_mul,map_pow,map_pow,f.len,hj']
   simp only[coe_eval₂RingHom,axz σ x y j q,f.low R σ x y]
   linear_combination z
  unfold T W
  rw[map_mul,map_pow,map_mul,map_pow,map_pow,A,eu,map_mul,map_mul,map_pow,map_pow,
    ajZ,ats,eval₂_pow,<-ej]
  have H:(S.e.eval₂ σ x)^(2-i.1.val)*(S.e.eval₂ σ x)^i.1.val=(S.e.eval₂ σ x)^2:=by
   rw[<-pow_add,Nat.sub_add_cancel (by omega)]
  have I:((S.e.eval₂ σ x)^S.ℓ)^i.2.val*((S.e.eval₂ σ x)^S.ℓ)^(3-i.2.val)=(S.e.eval₂ σ x)^(3*S.ℓ):=by
   rw[<-pow_add,Nat.add_sub_of_le (by omega),pow_mul']
  rw[mul_pow,mul_pow,<-H,<-I]
  ring
 ·rw[f.len]
  have top:(fun i:Ix=>(W i).coeff (2*c))=shape h l (S.e.coeff c) (p.coeff c):=by
   funext i
   unfold W shape
   rw[coeff_mul_C,<-d i,coeff_mul_add_eq_of_natDegree_le
    (natDegree_pow_le_of_le _ o) (natDegree_pow_le_of_le _ u),
    coeff_pow_of_natDegree_le o,coeff_pow_of_natDegree_le u]
   simp[t,OX,coeff_sub,coeff_mul_C,coeff_map]
  rw[top]
  exact n _ _ (leadingCoeff_ne_zero.mpr f.en)
