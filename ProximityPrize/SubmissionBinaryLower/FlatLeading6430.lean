import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucP ucB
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
attribute [local irreducible] LY
private theorem nz (p:K[X]) (pn:p≠0):KT p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [KT] using z))
private theorem Mn:KT LY≠0:=nz _ (fun z=>by
 have h:=udu
 rw[z,natDegree_zero] at h
 omega)
theorem Mv5 {D:Mt} (S:Ra D)
  (p0:S.P0≠0) (bn:D.gj 1≠0) (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Kw:∀ i,D.k i≤3)
  (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (x:L) (mem:x∈uqV D):
  4≤ord x (ext (udG p q r))+
    max 0 (-ord x (ext (ukS S p q)))+
    ord x (ext (ud5 S q r)):=by
 obtain ⟨i,hi3,ix'⟩:=Finset.mem_map.mp mem
 have hk3:D.k i=3:=(Finset.mem_filter.mp hi3).2
 have ix:x=jK (BinaryIRSProfile.domain i):=ix'.symm
 let v:=ext (iV S)
 let P:=ext (KT p)
 let Q:=ext (KT q)
 let B:=ext (KT r)
 let M:=ext (KT LY)
 let k:=ext (udG p q r)
 let J:=ext (ukS S p q)
 let U:=ext (ud5 S q r)
 have qN:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have mN:M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have kN:k≠0:=(_root_.map_ne_zero ext).mpr (ukF S p q r p2 q2 r2)
 have uN:U≠0:=(_root_.map_ne_zero ext).mpr (ukT S p0 q r q2 r2)
 have line:M*J=Q*v+P:=by
  have h:KT LY*ukS S p q=KT q*iV S+KT p:=by
   unfold ukS
   rw[mul_comm (KT LY),div_mul_cancel₀ _ Mn]
  simpa only [M,J,Q,P,v,map_mul,map_add] using congrArg ext h
 have det:M^2*k=P^2+Q*B:=by
  have h:(KT LY)^2*udG p q r=(KT p)^2+KT q*KT r:=by
   unfold udG
   rw[mul_comm ((KT LY)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,k,P,Q,B,map_mul,map_pow,map_add] using congrArg ext h
 have quot:M^2*U=B+Q*v^2:=by
  have h:(KT LY)^2*ud5 S q r=KT r+KT q*(iV S)^2:=by
   unfold ud5
   rw[mul_comm ((KT LY)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,U,B,Q,v,map_mul,map_pow,map_add] using congrArg ext h
 let y:=D.y i
 let Ws:=ext (KT (C y))
 let V:=ext (iV S+KT (C y))
 let lN:=ext (KT (p+q*C y))
 let APc:=ext (KT (r+q*(C y)^2))
 have Ve:V=v+Ws:=by simp only[V,v,Ws,map_add]
 have Pe:lN=P+Q*Ws:=by simp only[lN,P,Q,Ws,map_add,map_mul]
 have Be:APc=B+Q*Ws^2:=by simp only[APc,B,Q,Ws,map_add,map_mul,map_pow]
 obtain ⟨AdM,Af5,BgM⟩:=uuy Q P B v Ws
 have DQZ:M*J=Q*V+lN:=by rw[Ve,Pe,AdM];exact line
 have CIw:M^2*k=lN^2+Q*APc:=by rw[Pe,Be,Af5];exact det
 have IyR:M^2*U=APc+Q*V^2:=by rw[Be,Ve,BgM];exact quot
 have me:ord x M=1:=ulo x ⟨i,ix⟩
 obtain ⟨pc,qc,rc,mix⟩:=G1U S i (by omega) (Kw i)
  (ADn i) bn p q r qn p2 q2 r2 x ix
 simp only[hk3,ite_true] at pc qc rc mix
 obtain ⟨m,hm,mq,km,um,_,pp,pos⟩:=G1Y
  (p:=lN) (q:=Q) (r:=APc) (V:=V) (M:=M) (k:=k) (U:=U)
  x qN mN kN uN CIw IyR me 1 (by decide) pc qc rc mix
 change 4≤ord x k+max 0 (-ord x J)+ord x U
 by_cases h:ord x Q<m
 ·obtain ⟨vn,vo⟩:=pos (by omega)
  have e:=(IBd x qN vn mN DQZ (pp.imp_right (by omega))).2
  omega
 ·omega
theorem JnH {D:Mt} (S:Ra D)
  (bn:D.gj 1≠0) (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (On:ABB (udN D)≠0)
  (K3:q.derivative=0) (Kj:umN D q=0)
  (R T:E) (norm:(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (Kw:∀ i,D.k i≤3) (x:L):
  let a:=ext (KT (D.gj 2))
  let J:=ext (ukS S p q)
  2*max 0 (-ord x J)≤ord x a-ord x a%2+2*oM D x:=by
 let a:=ext (KT (D.gj 2))
 let b:=ext (KT (D.gj 1))
 let v:=ext (iV S)
 let P:=ext (KT p)
 let Q:=ext (KT q)
 let M:=ext (KT LY)
 let J:=ext (ukS S p q)
 let lam:=ext (KT (C (LY.coeff 1)))
 let low:=oM D x
 have aN:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc)
 have bN:b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have Qn:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have mN:M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have ln:lam≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have l0:ord x lam=0:=uiZ x _
 have K4:Ou Q=0:=by
  dsimp only[Q]
  rw[uh8,ufU,K3,map_zero,map_zero]
 have md:Ou M=lam:=by
  dsimp only[M,lam]
  rw[uh8,ufU,ue4.1]
 have K9:Ou M≠0:=md.symm ▸ ln
 have md0:ord x (Ou M)=0:=by rw[md];exact l0
 have a0:0≤ord x a:=by dsimp only[a];rw[ucj];positivity
 have b0:0≤ord x b:=by dsimp only[b];rw[ucj];positivity
 have P0:0≤ord x P:=by dsimp only[P];rw[ucj];positivity
 have Q0:0≤ord x Q:=by dsimp only[Q];rw[ucj];positivity
 have Pv:0≤ord x (P^2*v):=umt S 2 0 p p2 x
 have Qv:0≤ord x (Q^2*v):=umt S 2 1 q q2 x
 have aD:Ou (a*v)=0∨0≤ord x (Ou (a*v)):=
  Or.inr (u1m S 2 x)
 have bD:Ou (b*v)=0∨0≤ord x (Ou (b*v)):=
  Or.inr (u1m S 1 x)
 change 2*max 0 (-ord x J)≤ord x a-ord x a%2+2*low
 have ln0:0≤low:=by unfold low oM;split<;>omega
 by_cases jp:ord x J<0
 swap
 ·omega
 have jN:J≠0:=fun e=>by rw[e,uli] at jp;omega
 rw[max_eq_right (by linarith only[jp])]
 have line:Q*v+P=M*J:=by
  have h:KT q*iV S+KT p=KT LY*ukS S p q:=by
   unfold ukS
   rw[mul_comm (KT LY),div_mul_cancel₀ _ Mn]
  simpa only [Q,v,P,M,J,map_add,map_mul] using congrArg ext h
 obtain ⟨gamma,_,lin₀⟩:=u0r S p q p2 q2 R T norm
 let g:=ext (KT (C gamma))
 let w:=ext R
 have lin:Q*v+P=M*a*(g*w)^2:=by
  simpa only [Q,v,P,M,a,g,w,map_add,map_mul,map_pow] using congrArg ext lin₀
 have jEq:J=a*(g*w)^2:=by
  apply mul_left_cancel₀ mN
  rw[←mul_assoc]
  exact line.symm.trans lin
 have K2:Ou (a*J/Q)=0:=by
  rw[jEq,show a*(a*(g*w)^2)=(a*g*w)^2 by ring,
   uv7 _ _ Qn,uhJ,K4,zero_mul,mul_zero,add_zero,zero_div]
 have rows {W Py:G} (e:ℤ) (me:ord x M=e)
   (ec:(e=0∧low=0)∨e=1∧(low=0∨low=1))
   (lin:Q*W+Py=M*J) (p1:Py=0∨e-low≤ord x Py)
   (cl:Ou (a*W)=0∨0≤ord x (Ou (a*W)))
   (cb:Ou (b*W)=0∨2*(e-low)≤ord x (Ou (b*W)))
   (AV0:W≠0→ ord x W≤0→
    (e-low≤2*ord x Q+ord x W)∧(Py=0∨3*(e-low)≤2*ord x Py+ord x W)):
   2*(-ord x J)≤ord x a-ord x a%2+2*low:=by
  obtain ⟨th,pm⟩:=SEP x Qn mN jN lin e low me ec Q0 jp p1 AV0
  by_cases simple: -ord x J≤low
  ·omega
  have po:=pm (lt_of_not_ge simple)
  have strict:Py=0∨ord x J<ord x Py-1:=po.imp_right (by
   rcases ec with h|⟨h,c⟩
   ·omega
   ·rcases c with h|h<;>omega)
  have alpha:=SyS x aN Qn jN lin K2 K9 md0 cl strict
  omega
 have off {e:ℤ} (me:ord x M=e) (z:low=e) (ec:(e=0∧low=0)∨e=1∧(low=0∨low=1)):
   2*(-ord x J)≤ord x a-ord x a%2+2*low:=by
  have py:P=0∨e-low≤ord x P:=Or.inr (by rw[z,sub_self];exact P0)
  have K8:Ou (b*v)=0∨2*(e-low)≤ord x (Ou (b*v)):=by
   rw[z,sub_self,mul_zero]
   exact bD
  have pc (vn:v≠0) (_:ord x v≤0):
    (e-low≤2*ord x Q+ord x v)∧(P=0∨3*(e-low)≤2*ord x P+ord x v):=by
   rw[z,sub_self,mul_zero]
   rw[Tp x (pow_ne_zero _ Qn) vn,Vj x Qn] at Qv
   refine ⟨Qv,?_⟩
   by_cases pn:P=0
   ·exact Or.inl pn
   rw[Tp x (pow_ne_zero _ pn) vn,Vj x pn] at Pv
   exact Or.inr Pv
  exact rows e me ec line py aD K8 pc
 by_cases loc:∃ i:I,x=jK (BinaryIRSProfile.domain i)
 ·obtain ⟨i,ix⟩:=loc
  have me:ord x M=1:=ulo x ⟨i,ix⟩
  by_cases hi:2≤D.k i
  ·have lc:low=0:=by
    unfold low oM
    apply if_neg
    intro hx
    obtain ⟨n,z,e⟩:=Finset.mem_map.mp hx
    change jK (BinaryIRSProfile.domain n)=x at e
    have ni:=BinaryIRSProfile.domain.injective ((jK).injective (e.trans ix))
    have KG:=(Finset.mem_filter.mp z).2
    rw[ni] at KG
    omega
   let y:=D.y i
   let ARw:=ext (KT (C y))
   let V:=ext (iV S+KT (C y))
   let P₁:=ext (KT (p+q*C y))
   have Ve:V=v+ARw:=by simp only[V,v,ARw,map_add]
   have Pe:P₁=P+Q*ARw:=by simp only[P₁,P,Q,ARw,map_add,map_mul]
   have K5:Q*V+P₁=M*J:=by
    have c:=(uuy Q P 0 v ARw).1
    rw[Ve,Pe,c]
    exact line
   have p1:P₁=0∨1-low≤ord x P₁:=by
    rw[lc,sub_zero,ix]
    apply uqD _ _ 1
    have c:=(G3L i hi p q r p2 q2 r2).1
    exact c.imp (by intro z;rw[z,map_zero]) (by intro h;rw[AKm];exact_mod_cast h)
   obtain ⟨ac,bc⟩:=u4x S i (Kw i)
   have K6:Ou (a*V)=0∨0≤ord x (Ou (a*V)):=by
    unfold a V
    rw[←map_mul,uh8,ix]
    exact uqD _ _ 0 (ac.imp_right ((by positivity:(0:ℤ)≤↑(2*D.k i-4:ℕ)).trans ·))
   have K7:Ou (b*V)=0∨2*(1-low)≤ord x (Ou (b*V)):=by
    unfold b V
    rw[lc,←map_mul,uh8,ix]
    have two:(2:ℤ)≤↑(2*D.k i-2:ℕ):=by omega
    exact uqD _ _ 2 (bc.imp_right (two.trans ·))
   obtain ⟨_,AV0⟩:=G3X S p q r qn bn p2 q2 r2 i hi (Kw i) x ix
   refine rows 1 me (Or.inr ⟨rfl,Or.inl lc⟩) K5 p1 K6 K7 ?_
   intro n o
   rw[lc,sub_zero]
   exact ⟨(AV0 n o).2.1,(AV0 n o).1⟩
  ·have lc:low=1:=by
    unfold low oM
    apply if_pos
    exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
   exact off me lc (Or.inr ⟨rfl,Or.inr lc⟩)
 ·have me:=usX x loc
  have lc:low=0:=by
   unfold low oM
   apply if_neg
   intro hx
   obtain ⟨i,_,eq⟩:=Finset.mem_map.mp hx
   exact loc ⟨i,eq.symm⟩
  exact off me lc (Or.inl ⟨rfl,lc⟩)
