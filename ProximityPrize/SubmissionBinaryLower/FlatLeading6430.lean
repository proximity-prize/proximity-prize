import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl lY Hv Fl
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1900000
set_option maxRecDepth 4200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] jF
private lemma nz(p:K[X])(a:p≠0):ji p≠0:=
 fun z=>a ((IsFractionRing.injective K[X] E) (by simpa [ji] using z))
private lemma Mn:ji jF≠0:=nz _ (fun z=>by
 have h:=UZ
 rw[z,natDegree_zero] at h
 omega)
lemma hHz{D:kA}(S:pX D)
  (p0:S.P0≠0)(W:D.gj 1≠0)(p q r:K[X])(T:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (u:q^2=(D.gj 2*D.gj 1).derivative)(w:r^2=(D.gj 1*D.gj 0).derivative)
  (cap:∀ i,D.k i<=3)
  (d:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (x:L)(t:x∈uqV D):
  4<=ord x (ext (PE p q r)) +
    max 0 (-ord x (ext (ukS S p q))) +
    ord x (ext (Uy S q r)):=by
 obtain⟨i,hi3,ix'⟩:=Finset.mem_map.mp t
 have s:D.k i=3:=(Finset.mem_filter.mp hi3).2
 have N:x=jK (BinaryIRSProfile.domain i):=ix'.symm
 let v:=ext (Ec S)
 let P:=ext (ji p)
 let Q:=ext (ji q)
 let B:=ext (ji r)
 let M:=ext (ji jF)
 let k:=ext (PE p q r)
 let J:=ext (ukS S p q)
 let U:=ext (Uy S q r)
 have R:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ T)
 have O:M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have F:k≠0:=(_root_.map_ne_zero ext).mpr (ukF S p q r p2 u w)
 have uN:U≠0:=(_root_.map_ne_zero ext).mpr (ukT S p0 q r u w)
 have l:M*J=Q*v+P:=by
  have h:ji jF*ukS S p q=ji q*Ec S+ji p:=by
   unfold ukS
   rw[mul_comm (ji jF),div_mul_cancel₀ _ Mn]
  simpa only[M,J,Q,P,v,map_mul,map_add] using congrArg ext h
 have o:M^2*k=P^2+Q*B:=by
  have h:(ji jF)^2*PE p q r=(ji p)^2+ji q*ji r:=by
   unfold PE
   rw[mul_comm ((ji jF)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only[M,k,P,Q,B,map_mul,map_pow,map_add] using congrArg ext h
 have n:M^2*U=B+Q*v^2:=by
  have h:(ji jF)^2*Uy S q r=ji r+ji q*(Ec S)^2:=by
   unfold Uy
   rw[mul_comm ((ji jF)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only[M,U,B,Q,v,map_mul,map_pow,map_add] using congrArg ext h
 let y:=D.y i
 let a:=ext (ji (C y))
 let V:=ext (Ec S+ji (C y))
 let c:=ext (ji (p+q*C y))
 let b:=ext (ji (r+q*(C y)^2))
 have H:V=v+a:=by simp only[V,v,a,map_add]
 have A:c=P+Q*a:=by simp only[c,P,Q,a,map_add,map_mul]
 have z:b=B+Q*a^2:=by simp only[b,B,Q,a,map_add,map_mul,map_pow]
 obtain⟨e₁,e₂,e₃⟩:=uuy Q P B v a
 have f:M*J=Q*V+c:=by rw[H,A,e₁];exact l
 have j:M^2*k=c^2+Q*b:=by rw[A,z,e₂];exact o
 have g:M^2*U=b+Q*V^2:=by rw[z,H,e₃];exact n
 have me:ord x M=1:=ulo x ⟨i,N⟩
 obtain⟨pc,qc,rc,mix⟩:=dhs S i (by omega) (cap i)
  (d i) W p q r T p2 u w x N
 simp only[s,ite_true] at pc qc rc mix
 obtain⟨m,hm,mq,km,um,_,pp,pos⟩:=dhw
  (p:=c) (q:=Q) (r:=b) (V:=V) (M:=M) (k:=k) (U:=U)
  x R O F uN j g me 1 (by decide) pc qc rc mix
 change 4<=ord x k+max 0 (-ord x J)+ord x U
 by_cases h:ord x Q < m
 ·obtain⟨vn,vo⟩:=pos (by omega)
  have e:=(eeV x R vn O f (pp.imp_right (by omega))).2
  omega
 ·omega
lemma frh{D:kA}(S:pX D)
  (bn:D.gj 1≠0)(p q r:K[X])(qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)
  (On:Hj (St D)≠0)
  (F:q.derivative=0)(u:umN D q=0)
  (R T:E)(norm:(D.f1.map ji).eval (Ec S)/ji (D.gj 2)=
   (ji jF)^3*R^4+(ji jF)^4*T^4)
  (cap:∀ i,D.k i<=3)(x:L):
  let a:=ext (ji (D.gj 2))
  let J:=ext (ukS S p q)
  2*max 0 (-ord x J)<=ord x a-ord x a%2+2*Fb D x:=by
 let a:=ext (ji (D.gj 2))
 let b:=ext (ji (D.gj 1))
 let v:=ext (Ec S)
 let P:=ext (ji p)
 let Q:=ext (ji q)
 let M:=ext (ji jF)
 let J:=ext (ukS S p q)
 let s:=ext (ji (C (jF.coeff 1)))
 let d:=Fb D x
 have aN:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.GV)
 have bN:b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have Qn:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have mN:M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have ln:s≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have l0:ord x s=0:=uiZ x _
 have wa:rationalDerivative Q=0:=by
  dsimp only[Q]
  rw[uh8,ufU,F,map_zero,map_zero]
 have md:rationalDerivative M=s:=by
  dsimp only[M,s]
  rw[uh8,ufU,ue4.1]
 have wk:rationalDerivative M≠0:=md.symm ▸ ln
 have wj:ord x (rationalDerivative M)=0:=by rw[md];exact l0
 have a0:0<=ord x a:=by dsimp only[a];rw[LD];positivity
 have b0:0<=ord x b:=by dsimp only[b];rw[LD];positivity
 have P0:0<=ord x P:=by dsimp only[P];rw[LD];positivity
 have Q0:0<=ord x Q:=by dsimp only[Q];rw[LD];positivity
 have Pv:0<=ord x (P^2*v):=umt S 2 0 p p2 x
 have Qv:0<=ord x (Q^2*v):=umt S 2 1 q q2 x
 have aD:rationalDerivative (a*v)=0\/0<=ord x (rationalDerivative (a*v)):=
  Or.inr (u1m S 2 x)
 have bD:rationalDerivative (b*v)=0\/0<=ord x (rationalDerivative (b*v)):=
  Or.inr (u1m S 1 x)
 change 2*max 0 (-ord x J)<=ord x a-ord x a%2+2*d
 have wm:0<=d:=by unfold d Fb;split<;>omega
 by_cases jp:ord x J<0
 swap
 ·omega
 have jN:J≠0:=fun e=>by rw[e,uli] at jp;omega
 rw[max_eq_right (by linarith only[jp])]
 have l:Q*v+P=M*J:=by
  have h:ji q*Ec S+ji p=ji jF*ukS S p q:=by
   unfold ukS
   rw[mul_comm (ji jF),div_mul_cancel₀ _ Mn]
  simpa only[Q,v,P,M,J,map_add,map_mul] using congrArg ext h
 obtain⟨gamma,_,lin₀⟩:=u0r S p q p2 q2 R T norm
 let g:=ext (ji (C gamma))
 let w:=ext R
 have t:Q*v+P=M*a*(g*w)^2:=by
  simpa only[Q,v,P,M,a,g,w,map_add,map_mul,map_pow] using congrArg ext lin₀
 have wi:J=a*(g*w)^2:=by
  apply mul_left_cancel₀ mN
  rw[<-mul_assoc]
  exact l.symm.trans t
 have O:rationalDerivative (a*J/Q)=0:=by
  rw[wi,show a*(a*(g*w)^2)=(a*g*w)^2 by ring,
   uv7 _ _ Qn,uhJ,wa,zero_mul,mul_zero,add_zero,zero_div]
 have N {W Py:G}(e:ℤ)(H:ord x M=e)
   (ec:(e=0/\d=0)\/e=1/\(d=0\/d=1))
   (t:Q*W+Py=M*J)(p1:Py=0\/e-d<=ord x Py)
   (cl:rationalDerivative (a*W)=0\/0<=ord x (rationalDerivative (a*W)))
   (cb:rationalDerivative (b*W)=0\/2*(e-d)<=ord x (rationalDerivative (b*W)))
   (aed:W≠0->ord x W<=0 ->
    (e-d<=2*ord x Q+ord x W)/\(Py=0\/3*(e-d)<=2*ord x Py+ord x W)):
   2*(-ord x J)<=ord x a-ord x a%2+2*d:=by
  obtain⟨th,pm⟩:=lPR x Qn mN jN t e d H ec Q0 jp p1 aed
  by_cases A:-ord x J<=d
  ·omega
  have po:=pm (lt_of_not_ge A)
  have B:Py=0\/ord x J< ord x Py-1:=po.imp_right (by
   rcases ec with h|⟨h,c⟩
   ·omega
   ·rcases c with h|h<;>omega)
  have we:=mHn x aN Qn jN t O wk wj cl B
  omega
 have wb {e:ℤ}(H:ord x M=e)(z:d=e)(ec:(e=0/\d=0)\/e=1/\(d=0\/d=1)):
   2*(-ord x J)<=ord x a-ord x a%2+2*d:=by
  have py:P=0\/e-d<=ord x P:=Or.inr (by rw[z,sub_self];exact P0)
  have wh:rationalDerivative (b*v)=0\/2*(e-d)<=ord x (rationalDerivative (b*v)):=by
   rw[z,sub_self,mul_zero]
   exact bD
  have pc (vn:v≠0)(_:ord x v<=0):
    (e-d<=2*ord x Q+ord x v)/\(P=0\/3*(e-d)<=2*ord x P+ord x v):=by
   rw[z,sub_self,mul_zero]
   rw[sC x (pow_ne_zero _ Qn) vn,tI x Qn] at Qv
   refine⟨Qv,?_⟩
   by_cases pn:P=0
   ·exact Or.inl pn
   rw[sC x (pow_ne_zero _ pn) vn,tI x pn] at Pv
   exact Or.inr Pv
  exact N e H ec l py aD wh pc
 by_cases U:∃ i:I,x=jK (BinaryIRSProfile.domain i)
 ·obtain⟨i,ix⟩:=U
  have H:ord x M=1:=ulo x ⟨i,ix⟩
  by_cases hi:2<=D.k i
  ·have m:d=0:=by
    unfold d Fb
    apply if_neg
    intro hx
    obtain⟨n,z,e⟩:=Finset.mem_map.mp hx
    change jK (BinaryIRSProfile.domain n)=x at e
    have ni:=BinaryIRSProfile.domain.injective ((jK).injective (e.trans ix))
    have wf:=(Finset.mem_filter.mp z).2
    rw[ni] at wf
    omega
   let y:=D.y i
   let j:=ext (ji (C y))
   let V:=ext (Ec S+ji (C y))
   let f:=ext (ji (p+q*C y))
   have Ve:V=v+j:=by simp only[V,v,j,map_add]
   have Pe:f=P+Q*j:=by simp only[f,P,Q,j,map_add,map_mul]
   have wc:Q*V+f=M*J:=by
    have c:=(uuy Q P 0 v j).1
    rw[Ve,Pe,c]
    exact l
   have p1:f=0\/1-d<=ord x f:=by
    rw[m,sub_zero,ix]
    apply uqD _ _ 1
    have c:=(dja i hi p q r p2 q2 r2).1
    exact c.imp (by intro z;rw[z,map_zero]) (by intro h;rw[ord_algebraMap];exact_mod_cast h)
   obtain⟨ac,bc⟩:=u4x S i (cap i)
   have wd:rationalDerivative (a*V)=0\/0<=ord x (rationalDerivative (a*V)):=by
    unfold a V
    rw[<-map_mul,uh8,ix]
    exact uqD _ _ 0 (ac.imp_right ((by positivity:(0:ℤ)<=↑(2*D.k i-4:ℕ)).trans ·))
   have wg:rationalDerivative (b*V)=0\/2*(1-d)<=ord x (rationalDerivative (b*V)):=by
    unfold b V
    rw[m,<-map_mul,uh8,ix]
    have wl:(2:ℤ)<=↑(2*D.k i-2:ℕ):=by omega
    exact uqD _ _ 2 (bc.imp_right (wl.trans ·))
   obtain⟨_,aed⟩:=djp S p q r qn bn p2 q2 r2 i hi (cap i) x ix
   refine N 1 H (Or.inr ⟨rfl,Or.inl m⟩) wc p1 wd wg ?_
   intro n o
   rw[m,sub_zero]
   exact⟨(aed n o).2.1,(aed n o).1⟩
  ·have m:d=1:=by
    unfold d Fb
    apply if_pos
    exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
   exact wb H m (Or.inr ⟨rfl,Or.inr m⟩)
 ·have H:=usX x U
  have m:d=0:=by
   unfold d Fb
   apply if_neg
   intro hx
   obtain⟨i,_,eq⟩:=Finset.mem_map.mp hx
   exact U ⟨i,eq.symm⟩
  exact wb H m (Or.inl ⟨rfl,m⟩)
