import ProximityPrize.SubmissionBinaryLower.ProbeGrid72
set_option Elab.async false

set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Probe72
open Polynomial
open scoped Classical BigOperators
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
variable {S:Source F} {D P B:ℕ} {h l p:F[X]}
abbrev Ix:=Fin 3 × Fin 4
def shape (h l:F[X]) (a b:F) (i:Ix):F[X]:=
  C a^(2-i.1.val)*(C a*h-C b)^i.1.val*l^i.2.val
theorem smallLayer (f:Frame S P D h l p) (hd:h.natDegree=D)
 (bound:p.natDegree≤S.e.natDegree)
 (rank:∀a b:F,a≠0→Test P (shape h l a b)) (k r:ℕ)
 (cheap:2*S.e.natDegree+k≤B) (pos:0<r) (low:r≤P)
 (high:2*D+3*S.U.natDegree+k<(B+1)*r)
 (count:(2*S.e.natDegree+k+1)*r<12*(k+1)):Cut S B:=by
 by_contra no
 let c:=S.e.natDegree
 let v:=S.e^S.ℓ
 let t:=here S.e*C h-here p
 let W (i:Ix):F[X][X]:=here S.e^(2-i.1.val)*t^i.1.val*C (l^i.2.val)
 let T (i:Ix):F[X]:=h^i.1.val*(S.U^i.2.val*v^(3-i.2.val))
 have td:t.natDegree≤c:=by
  apply (natDegree_sub_le _ _).trans
  exact max_le ((natDegree_mul_C_le _ _).trans (here_deg _)) ((here_deg p).trans bound)
 have ed:(here S.e).natDegree≤c:=here_deg _
 have sum2 (i:Ix):(2-i.1.val)*c+i.1.val*c=2*c:=by
  rw[←add_mul,Nat.sub_add_cancel (by omega)]
 apply via (c:=2*c) no W T (2*D+3*S.U.natDegree) 2 (3*S.ℓ) _ _ _ _ cheap pos
    (by rw[f.len];exact low) high (by simpa [Ix] using count)
 ·intro i
  refine (natDegree_mul_C_le _ _).trans (natDegree_mul_le.trans ?_)
  rw[natDegree_pow,natDegree_pow,←sum2 i]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ ed) (Nat.mul_le_mul_left _ td)
 ·intro i
  have vd:v.natDegree≤S.U.natDegree:=by
   unfold v
   rw[natDegree_pow,f.len,f.top];omega
  refine natDegree_mul_le.trans (Nat.add_le_add ?_ (natDegree_mul_le.trans ?_))
  ·rw[natDegree_pow,hd];exact Nat.mul_le_mul_right _ (by omega)
  rw[natDegree_pow,natDegree_pow]
  refine (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ vd)).trans ?_
  rw[←add_mul,Nat.add_sub_of_le (by omega)]
 ·intro R _ _ σ x y nil hj hu he i
  have ej:(S.e.eval₂ σ x)*((eval₂RingHom σ (x+y)) h)=see σ x y t:=by
   rw[f.ej,eval₂_add,eval₂_mul] at hj
   rw[coe_eval₂RingHom,f.high R σ x y]
   unfold t
   rw[map_sub,map_mul,see_here,see_eval,see_here]
   linear_combination hj
  obtain ⟨j,hj'⟩:=f.pow
  have np:=nil
  rw[f.len,hj'] at np
  have ev:(eval₂RingHom σ (x+y)) v=(S.e.eval₂ σ x)^S.ℓ:=by
   unfold v
   rw[map_pow,f.len,hj',coe_eval₂RingHom,step_pow σ x y j np]
  have eu:(eval₂RingHom σ (x+y)) S.U=(S.e.eval₂ σ x)^S.ℓ*l.eval₂ σ y:=by
   rw[f.eu,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow,f.len,hj'] at hu
   rw[f.eu,map_add,map_mul,map_pow,map_pow,f.len,hj']
   simp only[coe_eval₂RingHom,step_pow σ x y j np,f.low R σ x y]
   linear_combination hu
  unfold T W
  rw[map_mul,map_pow,map_mul,map_pow,map_pow,ev,eu,map_mul,map_mul,map_pow,map_pow,
    see_here,see_eval,eval₂_pow,←ej]
  have te:(S.e.eval₂ σ x)^(2-i.1.val)*(S.e.eval₂ σ x)^i.1.val=(S.e.eval₂ σ x)^2:=by
   rw[←pow_add,Nat.sub_add_cancel (by omega)]
  have tu:((S.e.eval₂ σ x)^S.ℓ)^i.2.val*((S.e.eval₂ σ x)^S.ℓ)^(3-i.2.val)=(S.e.eval₂ σ x)^(3*S.ℓ):=by
   rw[←pow_add,Nat.add_sub_of_le (by omega),pow_mul']
  rw[mul_pow,mul_pow,←te,←tu]
  ring
 ·rw[f.len]
  have top:(fun i:Ix=>(W i).coeff (2*c))=shape h l (S.e.coeff c) (p.coeff c):=by
   funext i
   unfold W shape
   rw[coeff_mul_C,←sum2 i,coeff_mul_add_eq_of_natDegree_le
    (natDegree_pow_le_of_le _ ed) (natDegree_pow_le_of_le _ td),
    coeff_pow_of_natDegree_le ed,coeff_pow_of_natDegree_le td]
   simp[t,here,coeff_sub,coeff_mul_C,coeff_map]
  rw[top]
  exact rank _ _ (leadingCoeff_ne_zero.mpr f.en)
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Probe72
