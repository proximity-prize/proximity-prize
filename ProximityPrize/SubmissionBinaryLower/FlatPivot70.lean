import ProximityPrize.SubmissionBinaryLower.CollectNative68
import ProximityPrize.SubmissionBinaryLower.FourthAb47
set_option Elab.async false
set_option linter.all false
noncomputable section
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucP ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1900000
set_option maxRecDepth 4200
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "E" =>FractionRing K[X]
local notation "G" =>FractionRing L[X]
local notation "I" =>BinaryIRSProfile.Index
local notation "jK" =>(algebraMap K L)
local notation "ext" =>(extend jK)
attribute [local irreducible] Ndom
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z =>pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private theorem Mn:planeMap Ndom≠0:=nz _ (fun z =>by
 have h:=udu
 rw[z,natDegree_zero] at h
 omega)
theorem uAsC {D:ubN} (S:ubh D)
  (p0:S.P0≠0) (bn:D.gj 1≠0) (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (cap:∀ i,D.k i<=3)
  (primitive:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0\/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (x:L) (mem:x∈uqV D):
  4<=ord x (ext (udG p q r)) +
    max 0 (-ord x (ext (ukS S p q))) +
    ord x (ext (ud5 S q r)):=by
 obtain ⟨i,hi3,ix'⟩:=Finset.mem_map.mp mem
 have hk3:D.k i=3:=(Finset.mem_filter.mp hi3).2
 have ix:x=jK (BinaryIRSProfile.domain i):=ix'.symm
 let v:=ext (planeValue S)
 let P:=ext (planeMap p)
 let Q:=ext (planeMap q)
 let B:=ext (planeMap r)
 let M:=ext (planeMap Ndom)
 let k:=ext (udG p q r)
 let J:=ext (ukS S p q)
 let U:=ext (ud5 S q r)
 have qN:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have mN:M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have kN:k≠0:=(_root_.map_ne_zero ext).mpr (ukF S p q r p2 q2 r2)
 have uN:U≠0:=(_root_.map_ne_zero ext).mpr (ukT S p0 q r q2 r2)
 have line:M*J=Q*v+P:=by
  have h:planeMap Ndom*ukS S p q=planeMap q*planeValue S+planeMap p:=by
   unfold ukS
   rw[mul_comm (planeMap Ndom),div_mul_cancel₀ _ Mn]
  simpa only [M,J,Q,P,v,map_mul,map_add] using congrArg ext h
 have det:M^2*k=P^2+Q*B:=by
  have h:(planeMap Ndom)^2*udG p q r=(planeMap p)^2+planeMap q*planeMap r:=by
   unfold udG
   rw[mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,k,P,Q,B,map_mul,map_pow,map_add] using congrArg ext h
 have quot:M^2*U=B+Q*v^2:=by
  have h:(planeMap Ndom)^2*ud5 S q r=planeMap r+planeMap q*(planeValue S)^2:=by
   unfold ud5
   rw[mul_comm ((planeMap Ndom)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,U,B,Q,v,map_mul,map_pow,map_add] using congrArg ext h
 let y:=D.y i
 let Y₀:=ext (planeMap (C y))
 let V:=ext (planeValue S+planeMap (C y))
 let P₀:=ext (planeMap (p+q*C y))
 let B₀:=ext (planeMap (r+q*(C y)^2))
 have Ve:V=v+Y₀:=by simp only[V,v,Y₀,map_add]
 have Pe:P₀=P+Q*Y₀:=by simp only[P₀,P,Q,Y₀,map_add,map_mul]
 have Be:B₀=B+Q*Y₀^2:=by simp only[B₀,B,Q,Y₀,map_add,map_mul,map_pow]
 obtain ⟨e₁,e₂,e₃⟩:=uuy Q P B v Y₀
 have line':M*J=Q*V+P₀:=by rw[Ve,Pe,e₁];exact line
 have det':M^2*k=P₀^2+Q*B₀:=by rw[Pe,Be,e₂];exact det
 have quot':M^2*U=B₀+Q*V^2:=by rw[Be,Ve,e₃];exact quot
 have me:ord x M=1:=ulo x ⟨i,ix⟩
 obtain ⟨pc,qc,rc,mix⟩:=uADj S i (by omega) (cap i)
  (primitive i) bn p q r qn p2 q2 r2 x ix
 simp only[hk3,ite_true] at pc qc rc mix
 obtain ⟨m,hm,mq,km,um,_,pp,pos⟩:=uADn
  (p:=P₀) (q:=Q) (r:=B₀) (V:=V) (M:=M) (k:=k) (U:=U)
  x qN mN kN uN det' quot' me 1 (by decide) pc qc rc mix
 change 4<=ord x k+max 0 (-ord x J)+ord x U
 by_cases h:ord x Q < m
 ·obtain ⟨vn,vo⟩:=pos (by omega)
  have e:=(uATl x qN vn mN line' (pp.imp_right (by omega))).2
  omega
 ·omega
theorem uAef {D:ubN} (S:ubh D)
  (bn:D.gj 1≠0) (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (On:rationalOdd (udN D)≠0)
  (qFlat:q.derivative=0) (productFlat:umN D q=0)
  (R T:E) (norm:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (cap:∀ i,D.k i<=3) (x:L):
  let a:=ext (planeMap (D.gj 2))
  let J:=ext (ukS S p q)
  2*max 0 (-ord x J)<= ord x a-ord x a%2+2*ucY D x:=by
 let a:=ext (planeMap (D.gj 2))
 let b:=ext (planeMap (D.gj 1))
 let v:=ext (planeValue S)
 let P:=ext (planeMap p)
 let Q:=ext (planeMap q)
 let M:=ext (planeMap Ndom)
 let J:=ext (ukS S p q)
 let lam:=ext (planeMap (C (Ndom.coeff 1)))
 let low:=ucY D x
 have aN:a≠0:=(_root_.map_ne_zero ext).mpr (nz _ D.ucc)
 have bN:b≠0:=(_root_.map_ne_zero ext).mpr (nz _ bn)
 have Qn:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have mN:M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have ln:lam≠0:=(_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have l0:ord x lam=0:=uiZ x _
 have qflat:rationalDerivative Q=0:=by
  dsimp only[Q]
  rw[uh8,ufU,qFlat,map_zero,map_zero]
 have md:rationalDerivative M=lam:=by
  dsimp only[M,lam]
  rw[uh8,ufU,ue4.1]
 have mdN:rationalDerivative M≠0:=md.symm ▸ ln
 have md0:ord x (rationalDerivative M)=0:=by rw[md];exact l0
 have a0:0<= ord x a:=by dsimp only[a];rw[ucj];positivity
 have b0:0<= ord x b:=by dsimp only[b];rw[ucj];positivity
 have P0:0<= ord x P:=by dsimp only[P];rw[ucj];positivity
 have Q0:0<= ord x Q:=by dsimp only[Q];rw[ucj];positivity
 have Pv:0<= ord x (P^2*v):=umt S 2 0 p p2 x
 have Qv:0<= ord x (Q^2*v):=umt S 2 1 q q2 x
 have aD:rationalDerivative (a*v)=0\/0<= ord x (rationalDerivative (a*v)):=
  Or.inr (u1m S 2 x)
 have bD:rationalDerivative (b*v)=0\/0<= ord x (rationalDerivative (b*v)):=
  Or.inr (u1m S 1 x)
 change 2*max 0 (-ord x J)<= ord x a-ord x a%2+2*low
 have ln0:0<= low:=by unfold low ucY;split<;>omega
 by_cases jp:ord x J<0
 swap
 ·omega
 have jN:J≠0:=fun e =>by rw[e,uli] at jp;omega
 rw[max_eq_right (by linarith only[jp])]
 have line:Q*v+P=M*J:=by
  have h:planeMap q*planeValue S+planeMap p=planeMap Ndom*ukS S p q:=by
   unfold ukS
   rw[mul_comm (planeMap Ndom),div_mul_cancel₀ _ Mn]
  simpa only [Q,v,P,M,J,map_add,map_mul] using congrArg ext h
 obtain ⟨gamma,_,lin₀⟩:=u0r S p q p2 q2 R T norm
 let g:=ext (planeMap (C gamma))
 let w:=ext R
 have lin:Q*v+P=M*a*(g*w)^2:=by
  simpa only [Q,v,P,M,a,g,w,map_add,map_mul,map_pow] using congrArg ext lin₀
 have jEq:J=a*(g*w)^2:=by
  apply mul_left_cancel₀ mN
  rw[<-mul_assoc]
  exact line.symm.trans lin
 have aFlat:rationalDerivative (a*J/Q)=0:=by
  rw[jEq,show a*(a*(g*w)^2)=(a*g*w)^2 by ring,
   uv7 _ _ Qn,uhJ,qflat,zero_mul,mul_zero,add_zero,zero_div]
 have rows {W Py:G} (e:ℤ) (me:ord x M=e)
   (ec:(e=0/\low=0)\/e=1/\(low=0\/low=1))
   (lin:Q*W+Py=M*J) (p1:Py=0\/e-low<= ord x Py)
   (cl:rationalDerivative (a*W)=0\/0<= ord x (rationalDerivative (a*W)))
   (cb:rationalDerivative (b*W)=0\/2*(e-low)<= ord x (rationalDerivative (b*W)))
   (contact:W≠0-> ord x W<=0->
    (e-low<=2*ord x Q+ord x W)/\(Py=0\/3*(e-low)<=2*ord x Py+ord x W)):
   2*(-ord x J)<= ord x a-ord x a%2+2*low:=by
  obtain ⟨th,pm⟩:=uCER x Qn mN jN lin e low me ec Q0 jp p1 contact
  by_cases simple: -ord x J<=low
  ·omega
  have po:=pm (lt_of_not_ge simple)
  have strict:Py=0\/ord x J< ord x Py-1:=po.imp_right (by
   rcases ec with h|⟨h,c⟩
   ·omega
   ·rcases c with h|h<;>omega)
  have alpha:=uDdm x aN Qn jN lin aFlat mdN md0 cl strict
  omega
 have off {e:ℤ} (me:ord x M=e) (z:low=e) (ec:(e=0/\low=0)\/e=1/\(low=0\/low=1)):
   2*(-ord x J)<= ord x a-ord x a%2+2*low:=by
  have py:P=0\/e-low<= ord x P:=Or.inr (by rw[z,sub_self];exact P0)
  have bdc:rationalDerivative (b*v)=0\/2*(e-low)<= ord x (rationalDerivative (b*v)):=by
   rw[z,sub_self,mul_zero]
   exact bD
  have pc (vn:v≠0) (_:ord x v<=0):
    (e-low<=2*ord x Q+ord x v)/\(P=0\/3*(e-low)<=2*ord x P+ord x v):=by
   rw[z,sub_self,mul_zero]
   rw[ord_mul x (pow_ne_zero _ Qn) vn,ord_pow x Qn] at Qv
   refine ⟨Qv,?_⟩
   by_cases pn:P=0
   ·exact Or.inl pn
   rw[ord_mul x (pow_ne_zero _ pn) vn,ord_pow x pn] at Pv
   exact Or.inr Pv
  exact rows e me ec line py aD bdc pc
 by_cases loc:∃ i:I,x=jK (BinaryIRSProfile.domain i)
 ·obtain ⟨i,ix⟩:=loc
  have me:ord x M=1:=ulo x ⟨i,ix⟩
  by_cases hi:2<= D.k i
  ·have lc:low=0:=by
    unfold low ucY
    apply if_neg
    intro hx
    obtain ⟨n,z,e⟩:=Finset.mem_map.mp hx
    change jK (BinaryIRSProfile.domain n)=x at e
    have ni:=BinaryIRSProfile.domain.injective ((jK).injective (e.trans ix))
    have bad:=(Finset.mem_filter.mp z).2
    rw[ni] at bad
    omega
   let y:=D.y i
   let Y₁:=ext (planeMap (C y))
   let V:=ext (planeValue S+planeMap (C y))
   let P₁:=ext (planeMap (p+q*C y))
   have Ve:V=v+Y₁:=by simp only[V,v,Y₁,map_add]
   have Pe:P₁=P+Q*Y₁:=by simp only[P₁,P,Q,Y₁,map_add,map_mul]
   have Lin:Q*V+P₁=M*J:=by
    have c:=(uuy Q P 0 v Y₁).1
    rw[Ve,Pe,c]
    exact line
   have p1:P₁=0\/1-low<= ord x P₁:=by
    rw[lc,sub_zero,ix]
    apply uqD _ _ 1
    have c:=(uAGg i hi p q r p2 q2 r2).1
    exact c.imp (by intro z;rw[z,map_zero]) (by intro h;rw[ord_algebraMap];exact_mod_cast h)
   obtain ⟨ac,bc⟩:=u4x S i (cap i)
   have ac':rationalDerivative (a*V)=0\/0<= ord x (rationalDerivative (a*V)):=by
    unfold a V
    rw[<-map_mul,uh8,ix]
    exact uqD _ _ 0 (ac.imp_right ((by positivity:(0:ℤ)<=↑(2*D.k i-4:ℕ)).trans ·))
   have bc':rationalDerivative (b*V)=0\/2*(1-low)<= ord x (rationalDerivative (b*V)):=by
    unfold b V
    rw[lc,<-map_mul,uh8,ix]
    have two:(2:ℤ)<=↑(2*D.k i-2:ℕ):=by omega
    exact uqD _ _ 2 (bc.imp_right (two.trans ·))
   obtain ⟨_,contact⟩:=uAH0 S p q r qn bn p2 q2 r2 i hi (cap i) x ix
   refine rows 1 me (Or.inr ⟨rfl,Or.inl lc⟩) Lin p1 ac' bc' ?_
   intro n o
   rw[lc,sub_zero]
   exact ⟨(contact n o).2.1,(contact n o).1⟩
  ·have lc:low=1:=by
    unfold low ucY
    apply if_pos
    exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ix.symm⟩
   exact off me lc (Or.inr ⟨rfl,Or.inr lc⟩)
 ·have me:=usX x loc
  have lc:low=0:=by
   unfold low ucY
   apply if_neg
   intro hx
   obtain ⟨i,_,eq⟩:=Finset.mem_map.mp hx
   exact loc ⟨i,eq.symm⟩
  exact off me lc (Or.inl ⟨rfl,lc⟩)
end ProximityPrize.SubmissionBinaryLower.ubQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.uxW
open ucP
open Polynomial ubl ubY ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2300000
attribute [local irreducible] Ndom
set_option maxRecDepth 4900
local notation "K" =>BinaryIRSProfile.Field
local notation "L" =>AlgebraicClosure K
local notation "E" =>FractionRing K[X]
local notation "G" =>FractionRing L[X]
local notation "I" =>BinaryIRSProfile.Index
local notation "jK" =>(algebraMap K L)
local notation "ext" =>(extend jK)
theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=>pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
noncomputable def support (u:G):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
theorem ujZ (u:E) (un:u≠0) (s:Finset L) (h:support (ext u)⊆s):
  (∑ x∈s,ord x (ext u))=spatialDegree u:=by
 rw[ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
 exact uec jK u un
theorem Mn:planeMap Ndom≠0:=nz _ (fun z =>by
 have h:=udu
 rw[z,natDegree_zero] at h
 omega)
structure Data where
 a:E
 Q:E
 o:E
 k:E
 u:E
 R:E
 T:E
 lam:E
 an:a≠0
 qn:Q≠0
 onz:o≠0
 kn:k≠0
 un:u≠0
 rn:R≠0
 tn:T≠0
 ln:lam≠0
 lo: ∀x:L,ord x (ext lam)=0
 ld:spatialDegree lam=0
 rel:u=o*R^2+Q*T^2
 key:Q*u=k+lam*a^2*R^4
 od:rationalDerivative o=0
namespace Data
variable (d:Data)
noncomputable def P:E:=d.k*d.T
noncomputable def V:E:=d.k*d.u
noncomputable def den:E:=d.P^2+d.o*d.R^2*d.V
noncomputable def num:E:=d.o^2*d.V^4+d.lam*d.a^2*d.P^6
noncomputable def aux:E:=d.k*d.o^2*d.V^2+d.lam*d.a^2*d.P^2*d.den
theorem pn:d.P≠0:=mul_ne_zero d.kn d.tn
theorem vn:d.V≠0:=mul_ne_zero d.kn d.un
theorem pivot:d.V^2+d.lam*d.a^2*d.R^4*d.P^2=d.k*d.den:=by
 unfold den P V
 have e:=congrArg (·*d.u) d.rel
 have h:d.u^2=d.o*d.R^2*d.u+(d.k+d.lam*d.a^2*d.R^4)*d.T^2:=by
  rw[<- d.key];linear_combination e
 linear_combination d.k^2*h + (d.k^2*d.lam*d.a^2*d.R^4*d.T^2)*CharTwo.two_eq_zero (R:=E)
theorem cancel:d.num=d.aux*d.den:=by
 have h:=d.pivot
 unfold aux num
 rw[add_mul,show d.k*d.o^2*d.V^2*d.den=d.o^2*d.V^2*(d.k*d.den) by ring,<-h]
 unfold den
 rw[show d.lam*d.a^2*d.P^2*(d.P^2+d.o*d.R^2*d.V)*(d.P^2+d.o*d.R^2*d.V)=
    d.lam*d.a^2*d.P^2*(d.P^2+d.o*d.R^2*d.V)^2 by ring,add_pow_char _ _ 2]
 linear_combination -(d.o^2*d.V^2*d.lam*d.a^2*d.R^4*d.P^2)*CharTwo.two_eq_zero (R:=E)
end Data
theorem FkT {a q o k u r t i l:ℤ}
  (lo:l=0\/l=1) (one:i=0\/i=1) (sub:i<=l)
  (ha:0<=a) (hq:0<=q) (ho:0<=o) (hk:-2*l<=k)
  (ek:k%2=0) (ev:(k+u)%2=0)
  (ht:-3*l<=k+t) (hv:i<=2*(k+u)+8*l+a)
  (fj:2*max 0 (-(a+2*r))<=a-a%2+2*l)
  (v0:-4*l<=k+u+max 0 (-(a+2*r)))
  (oq:min u (q+2*t)<=o+2*r)
  (qu:min k (2*a+4*r)<=q+u)
  (keep:a<=2*o+2) (eo:o%2=0):
  2*i-16*l-(k+u)<=k+2*o+2*(k+u)/\2*i-16*l-(k+u)<=2*a+4*(k+t)/\
  2*i-16*l-(k+u)<=2*a+2*(k+t)+o+2*r+(k+u):=by
 constructor
 ·by_cases x:-4*l<=k+u
  ·omega
  have h:a+2*r<0:=by omega
  by_cases g:k<=2*a+4*r<;>by_cases s:u<=q+2*t<;>omega
 constructor<;>omega
theorem uBh7 {a q o k u r t i l:ℤ}
  (lo:l=0\/l=1) (one:i=0\/i=1) (sub:i<=l)
  (ha:0<=a) (hq:0<=q) (ho:0<=o) (hk:4-3*l<=k)
  (ek:k%2=0) (ev:(k+u)%2=0)
  (ht:4-3*l<=k+t) (hv:i<=2*(k+u)+8*l+a)
  (fj:2*max 0 (-(a+2*r))<=a-a%2+2*l)
  (v0:4<=k+u+max 0 (-(a+2*r)))
  (oq:min u (q+2*t)<=o+2*r)
  (qu:min k (2*a+4*r)<=q+u)
  (keep:a<=2*o+2) (eo:o%2=0):
  2*i-16*l+16-(k+u)<=k+2*o+2*(k+u)/\2*i-16*l+16-(k+u)<=2*a+4*(k+t)/\
  2*i-16*l+16-(k+u)<=2*a+2*(k+t)+o+2*r+(k+u):=by
 constructor
 ·by_cases x:4<=k+u
  ·omega
  have h:a+2*r<0:=by omega
  by_cases g:k<=2*a+4*r<;>by_cases s:u<=q+2*t<;>omega
 constructor<;>omega
theorem uCNP {y a o v p r w i l:ℤ}
  (lo:l=0\/l=1) (one:i=0\/i=1) (sub:i<=l)
  (ha:0<=a) (ho:0<=o) (eo:o%2=0) (ev:v%2=0)
  (ht:-3*l<=p) (hv:i<=2*v+8*l+a)
  (fj:2*max 0 (-(a+2*r))<=a-a%2+2*l)
  (v0:-4*l<=v+max 0 (-(a+2*r)))
  (reg:i=1->a=1->v= -4->0<=r)
  (rel:o+2*v=a+3*p)
  (deg:w=2*a+3*r+p-v)
  (ww:min 0 (a+v-p)<=2*w) (dy:2*y=w+o) (we:w%2=0):
  (y%2=0->3*i-2*(a-i)-2*(p+3*l)-2*(2*v+8*l+a-i)-6*(l-i)<=r)/\
  2*i-(a-i)-(p+3*l)-(2*v+8*l+a-i)-4*(l-i)<=y-y%2:=by
 have nonneg:0<=y:=by
  clear*-lo sub ha ho hv ww rel dy one
  obtain h|h:=le_total 0 (a+v-p)
  ·rw[min_eq_left h] at ww;omega
  rw[min_eq_right h] at ww
  have hl:l<=1:=by omega
  have hi:0<= i:=by omega
  have b: -4<=12*y:=by linarith only [rel,ww,dy,ha,ho,hv,hi,hl]
  omega
 have rr: -a-l<= r:=by clear*-fj ha lo;omega
 rcases one with rfl|rfl
 ·clear*-nonneg rr hv ht ha lo
  constructor<;>omega
 have eq:l=1:=by omega
 subst l
 by_cases tight:a=1/\v= -4
 ·obtain ⟨rfl,rfl⟩:=tight
  have hh:=reg rfl rfl rfl
  clear*-hh ht ho rel deg dy nonneg we
  constructor<;>omega
 have strong:5<=2*(p+3)+2*(2*v+8+a-1)+a:=by
  clear*-ha ev ht hv rel ho eo tight
  by_cases big:6<=a
  ·omega
  have par:(a+p)%2=0:=by omega
  clear rel eo ho o
  by_cases p3:p= -3
  ·subst p
   interval_cases a<;>omega
  omega
 clear*-strong nonneg rr ha fj
 constructor<;>omega
theorem uAjZ {a o v p r w i l:ℤ}
  (lo:l=0\/l=1) (one:i=0\/i=1) (sub:i<=l)
  (ha:0<=a) (ho:0<=o) (eo:o%2=0) (ev:v%2=0)
  (ht:-3*l<=p) (hv:i<=2*v+8*l+a)
  (fj:2*max 0 (-(a+2*r))<=a-a%2+2*l)
  (v0:-4*l<=v+max 0 (-(a+2*r)))
  (reg:i=1->a=1->v= -4->0<=r)
  (rel:o+2*v=a+3*p)
  (deg:w=2*a+3*r+p-v)
  (ww:min 0 (a+v-p)<=2*w):
  (w%2=0->2*i-2*(l-i)-a-2*(p+3*l)<=r)/\
  4*i-(a-i)-2*(p+3*l)-(2*v+8*l+a-i)<=2*(w-w%2):=by
 rcases one with rfl|rfl
 ·constructor<;>omega
 have eq:l=1:=by omega
 subst l
 by_cases small:a=1
 ·subst a
  by_cases tight:v= -4
  ·have h:=reg rfl rfl tight
   constructor<;>omega
  constructor<;>omega
 constructor<;>omega
theorem wg3 {z:E} (h:z≠0):ext z≠0:=(_root_.map_ne_zero ext).mpr h
theorem oa (x:L) {a b c:G} (cn:c≠0) (eq:c=a+b):
 min (ord x a) (ord x b) <= ord x c:=by
 rw[eq] at cn ⊢
 exact uhn x cn (.inr le_rfl) (.inr le_rfl)
theorem wgE (x:L) {z:E} (hn:z≠0) (hd:rationalDerivative z=0):
 ord x (ext z)%2=0:=by
 apply ucs.flat_order (wg3 hn)
 rw[uh8,hd,map_zero]
namespace Data
variable (d:Data)
noncomputable def atX (x:L) (v:E):ℤ:=ord x (ext v)
structure Site (d:Data) (x:L) (i l:ℤ):Prop where
 lo:l=0\/l=1
 one:i=0\/i=1
 sub:i<=l
 ha:0<=atX x d.a
 hq:0<=atX x d.Q
 ho:0<=atX x d.o
 keep71:atX x d.a<=2*atX x d.o+2
 ek:atX x d.k%2=0
 ev:atX x d.V%2=0
 hk:-2*l<=atX x d.k
 ht:-3*l<=atX x d.P
 hv:i<=2*atX x d.V+8*l+atX x d.a
 fj:2*max 0 (-(atX x d.a+2*atX x d.R))<=atX x d.a-atX x d.a%2+2*l
 v0:-4*l<=atX x d.V+max 0 (-(atX x d.a+2*atX x d.R))
 reg:i=1->atX x d.a=1->atX x d.V= -4->0<=atX x d.R
 qord:atX x d.a-atX x d.a%2<=2*atX x d.Q
 neg:i=1->atX x d.a+2*atX x d.R< -1->atX x d.a+2*atX x d.R-2<=atX x d.V
theorem atV (x:L):atX x d.V=atX x d.k+atX x d.u:=by
 unfold V atX;rw[map_mul,ord_mul x (wg3 d.kn) (wg3 d.un)]
theorem atP (x:L):atX x d.P=atX x d.k+atX x d.T:=by
 unfold P atX;rw[map_mul,ord_mul x (wg3 d.kn) (wg3 d.tn)]
theorem bound (x:L) {i l:ℤ} (s:Site d x i l) (dn:d.den≠0) (hn:d.aux≠0)
  (j:ℤ) (credit:j=0\/j=1/\4-3*l<=atX x d.k/\4-3*l<=atX x d.P/\
    4<=atX x d.V+max 0 (-(atX x d.a+2*atX x d.R))):
  2*i-16*l+16*j-atX x d.V<=atX x d.aux:=by
 have an:=wg3 d.an;have kn:=wg3 d.kn;have un:=wg3 d.un
 have qn:=wg3 d.qn;have rn:=wg3 d.rn;have tn:=wg3 d.tn
 have ln:=wg3 d.ln;have onz:=wg3 d.onz;have pn:=wg3 d.pn;have vn:=wg3 d.vn
 have dr:=wg3 dn
 have o1:=oa x (mul_ne_zero onz (pow_ne_zero 2 rn)) (a:=ext d.u) (b:=ext d.Q*(ext d.T)^2) (by
  rw[d.rel,map_add,map_mul,map_mul,map_pow,map_pow,add_assoc,CharTwo.add_self_eq_zero,add_zero])
 have o2:=oa x (mul_ne_zero qn un) (a:=ext d.k) (b:=ext d.lam*(ext d.a)^2*(ext d.R)^4) (by
  rw[<-map_mul,d.key,map_add,map_mul,map_mul,map_pow,map_pow])
 rw[ord_mul x onz (pow_ne_zero _ rn),ord_pow x rn,ord_mul x qn (pow_ne_zero _ tn),ord_pow x tn] at o1
 rw[ord_mul x qn un,ord_mul x (mul_ne_zero ln (pow_ne_zero _ an)) (pow_ne_zero _ rn),
    ord_pow x rn,ord_mul x ln (pow_ne_zero _ an),ord_pow x an,d.lo] at o2
 norm_num only [Nat.cast_ofNat,zero_add] at o1 o2
 have h:2*i-16*l+16*j-((atX x d.k)+(atX x d.u))<=(atX x d.k)+2*(atX x d.o)+2*((atX x d.k)+(atX x d.u))/\2*i-16*l+16*j-((atX x d.k)+(atX x d.u))<=2*(atX x d.a)+4*((atX x d.k)+(atX x d.T))/\
  2*i-16*l+16*j-((atX x d.k)+(atX x d.u))<=2*(atX x d.a)+2*((atX x d.k)+(atX x d.T))+(atX x d.o)+2*(atX x d.R)+((atX x d.k)+(atX x d.u)):=by
  rcases credit with h0|⟨h1,hk,hp,hv⟩
  ·rw[h0,mul_zero,add_zero]
   exact FkT (u:=atX x d.u) (t:=atX x d.T) s.lo s.one s.sub s.ha s.hq s.ho s.hk s.ek
      (by rw[<-d.atV];exact s.ev) (by rw[<-d.atP];exact s.ht)
      (by rw[<-d.atV];exact s.hv) s.fj (by rw[<-d.atV];exact s.v0) o1 o2 s.keep71 (wgE x d.onz d.od)
  rw[h1,mul_one]
  exact uBh7 (u:=atX x d.u) (t:=atX x d.T) s.lo s.one s.sub s.ha s.hq s.ho hk s.ek
      (by rw[<-d.atV];exact s.ev) (by rw[<-d.atP];exact hp)
      (by rw[<-d.atV];exact s.hv) s.fj (by rw[<-d.atV];exact hv) o1 o2 s.keep71 (wgE x d.onz d.od)
 have hD:=oa x dr (a:=(ext d.P)^2) (b:=ext d.o*(ext d.R)^2*ext d.V)
  (by unfold den;rw[map_add,map_pow,map_mul,map_mul,map_pow])
 rw[ord_pow x pn,ord_mul x (mul_ne_zero onz (pow_ne_zero _ rn)) vn,
  ord_mul x onz (pow_ne_zero _ rn),ord_pow x rn] at hD
 have hA:=oa x (wg3 hn) (a:=ext d.k*(ext d.o)^2*(ext d.V)^2)
    (b:=ext d.lam*(ext d.a)^2*(ext d.P)^2*ext d.den)
    (by unfold aux;simp only[map_add,map_pow,map_mul])
 rw[ord_mul x (mul_ne_zero kn (pow_ne_zero _ onz)) (pow_ne_zero _ vn),
    ord_mul x kn (pow_ne_zero _ onz),ord_pow x onz,ord_pow x vn,
    ord_mul x (mul_ne_zero (mul_ne_zero ln (pow_ne_zero _ an)) (pow_ne_zero _ pn)) dr,
    ord_mul x (mul_ne_zero ln (pow_ne_zero _ an)) (pow_ne_zero _ pn),
    ord_mul x ln (pow_ne_zero _ an),ord_pow x an,ord_pow x pn,d.lo] at hA
 have pp:=d.atP x
 have vv:=d.atV x
 clear*-h hD hA pp vv
 unfold atX at *
 norm_num at hD hA
 omega
end Data
namespace Data
variable (d:Data)
theorem sqeq (a b:E) (h:a^2+b^2=0):a=b:=by
 have f:(a+b)^2=0:=by rw[add_pow_char _ _ 2,h]
 have e:=eq_zero_of_pow_eq_zero f
 calc
  a=a+(b+b):=by rw[CharTwo.add_self_eq_zero,add_zero]
  _=b:=by rw[<-add_assoc,e,zero_add]
theorem spec (dn:d.den≠0) (nn:d.num=0) {g:E} (gl:g^2=d.lam):
    d.o*d.V^2=g*d.a*d.P^3/\
    (d.lam*d.a^2*d.R^3*d.P/d.V)^2=d.Q*d.o+g*d.a*d.V/d.P:=by
 have r:d.o*d.V^2=g*d.a*d.P^3:=by
  apply sqeq
  unfold num at nn
  rw[mul_pow,mul_pow,mul_pow,gl,<-pow_mul,<-pow_mul];exact nn
 refine ⟨r,?_⟩
 have cp:d.V^2*d.den=d.k*d.P^4:=by
  apply mul_right_cancel₀ dn
  calc
   _=d.V^2*d.den^2:=by ring
   _=d.P^4*(d.V^2+d.lam*d.a^2*d.R^4*d.P^2):=by
    unfold den
    rw[add_pow_char _ _ 2,<-gl]
    linear_combination (d.o*d.V^2+g*d.a*d.P^3)*d.R^4*r
   _=d.k*d.P^4*d.den:=by rw[d.pivot];ring
 have eq:d.k*d.P^2=d.V^2+g*d.a*d.R^2*d.P*d.V:=by
  apply mul_right_cancel₀ (pow_ne_zero 2 d.pn)
  unfold den at cp
  linear_combination -cp + (d.R^2*d.V)*r
 let yy:=g*d.a*d.R^2
 have id:d.Q*d.V=d.k*(d.k+yy^2):=by
  unfold V yy
  rw[mul_pow,mul_pow,gl,<-pow_mul,<-d.key];ring
 have e1:d.Q*d.o*d.V^3=g*d.a*d.P^3*(d.k*(d.k+yy^2)):=by
  rw[<-id,<-r];ring
 have e2:(d.k*d.P^2)*(d.k*d.P^2+(yy*d.P)^2)=d.V^4+(yy*d.P)^3*d.V:=by
  rw[eq];change (d.V^2+yy*d.P*d.V)*(d.V^2+yy*d.P*d.V+(yy*d.P)^2)=_
  linear_combination (yy*d.P*d.V^3+yy^2*d.P^2*d.V^2)*CharTwo.two_eq_zero (R:=E)
 have e3:d.Q*d.o*d.V^3*d.P=g*d.a*(d.V^4+(yy*d.P)^3*d.V):=by
  rw[<-e2,e1];ring
 rw[div_pow]
 have hh:=d.vn
 have hh2:=d.pn
 field_simp
 unfold yy at e3
 rw[<-gl]
 apply mul_right_cancel₀ d.vn
 linear_combination -e3 - (g*d.a*d.V^4)*CharTwo.two_eq_zero (R:=E)
end Data
namespace Data
variable (d:Data)
noncomputable def root:E:=d.lam*d.a^2*d.R^3*d.P/d.V
theorem nzroot:d.root≠0:=div_ne_zero (mul_ne_zero (mul_ne_zero
 (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.rn)) d.pn) d.vn
theorem qLA (x:L) {i l:ℤ} (s:Site d x i l)
   (dn:d.den≠0) (nn:d.num=0) {g:E} (gl:g^2=d.lam):
  atX x d.a%2<=atX x d.P+4*l/\
  (atX x d.root%2=0->2*i-2*(l-i)-atX x d.a-2*(atX x d.P+3*l)<=atX x d.R)/\
  4*i-(atX x d.a-i)-2*(atX x d.P+3*l)-(2*atX x d.V+8*l+atX x d.a-i)<=
      2*(atX x d.root-atX x d.root%2):=by
 obtain ⟨r,eq⟩:=d.spec dn nn gl
 have gn:g≠0:=fun e=>d.ln (by rw[<-gl,e];simp)
 have gx:=wg3 gn;have ax:=wg3 d.an;have vx:=wg3 d.vn;have px:=wg3 d.pn
 have ox:=wg3 d.onz;have rx:=wg3 d.rn;have lx:=wg3 d.ln
 have go:ord x (ext g)=0:=by
  have gg:=d.lo x
  rw[<-gl,map_pow,ord_pow x gx] at gg;omega
 have rel:=congrArg (fun u=>ord x (ext u)) r
 rw[map_mul,map_pow,map_mul,map_mul,map_pow,ord_mul x ox (pow_ne_zero _ vx),ord_pow x vx,
  ord_mul x (mul_ne_zero gx ax) (pow_ne_zero _ px),ord_mul x gx ax,ord_pow x px,go] at rel
 norm_num at rel
 have ww:=oa x (pow_ne_zero 2 (wg3 d.nzroot)) (a:=ext d.Q*ext d.o)
    (b:=ext g*ext d.a*ext d.V/ext d.P)
    (by rw[<-map_pow];unfold root;rw[eq,map_add,map_mul,map_div₀,map_mul,map_mul])
 rw[ord_pow x (wg3 d.nzroot),ord_mul x (wg3 d.qn) ox,
     ord_div x (mul_ne_zero (mul_ne_zero gx ax) vx) px,
     ord_mul x (mul_ne_zero gx ax) vx,ord_mul x gx ax,go] at ww
 have h:atX x d.root=2*atX x d.a+3*atX x d.R+atX x d.P-atX x d.V:=by
  unfold atX root
  rw[map_div₀,map_mul,map_mul,map_mul,map_pow,map_pow,
     ord_div x (mul_ne_zero (mul_ne_zero (mul_ne_zero lx (pow_ne_zero _ ax)) (pow_ne_zero _ rx)) px) vx,
     ord_mul x (mul_ne_zero (mul_ne_zero lx (pow_ne_zero _ ax)) (pow_ne_zero _ rx)) px,
     ord_mul x (mul_ne_zero lx (pow_ne_zero _ ax)) (pow_ne_zero _ rx),
     ord_mul x lx (pow_ne_zero _ ax),ord_pow x ax,ord_pow x rx,d.lo]
  norm_num
 constructor
 ·have hp:=s.ht
  have eo:=wgE x d.onz d.od
  have lo:=s.lo
  clear*-rel hp eo lo
  unfold atX at *
  omega
 apply uAjZ s.lo s.one s.sub s.ha s.ho (wgE x d.onz d.od) s.ev s.ht s.hv s.fj s.v0 s.reg rel h
 have hq:=s.hq;have ho:=s.ho
 clear*-ww hq ho
 unfold atX at *
 omega
theorem uDIJ (x:L) {i l:ℤ} (s:Site d x i l)
   (dn:d.den≠0) (nn:d.num=0) {g:E} (gl:g^2=d.lam)
   (z:rationalDerivative d.root=0) {y₀:E} (yn:y₀≠0) (ys:d.root*d.o=y₀^2):
  (atX x y₀%2=0->3*i-2*(atX x d.a-i)-2*(atX x d.P+3*l)-
    2*(2*atX x d.V+8*l+atX x d.a-i)-6*(l-i)<=atX x d.R)/\
  2*i-(atX x d.a-i)-(atX x d.P+3*l)-(2*atX x d.V+8*l+atX x d.a-i)-4*(l-i)<=
   atX x y₀-atX x y₀%2:=by
 obtain ⟨r,eq⟩:=d.spec dn nn gl
 have gn:g≠0:=fun e=>d.ln (by rw[<-gl,e];simp)
 have gx:=wg3 gn;have ax:=wg3 d.an;have vx:=wg3 d.vn;have px:=wg3 d.pn
 have ox:=wg3 d.onz;have rx:=wg3 d.rn;have lx:=wg3 d.ln
 have go:ord x (ext g)=0:=by
  have gg:=d.lo x
  rw[<-gl,map_pow,ord_pow x gx] at gg;omega
 have rel:=congrArg (fun u=>ord x (ext u)) r
 rw[map_mul,map_pow,map_mul,map_mul,map_pow,ord_mul x ox (pow_ne_zero _ vx),ord_pow x vx,
  ord_mul x (mul_ne_zero gx ax) (pow_ne_zero _ px),ord_mul x gx ax,ord_pow x px,go] at rel
 norm_num at rel
 have ww:=oa x (pow_ne_zero 2 (wg3 d.nzroot)) (a:=ext d.Q*ext d.o)
    (b:=ext g*ext d.a*ext d.V/ext d.P)
    (by rw[<-map_pow];unfold root;rw[eq,map_add,map_mul,map_div₀,map_mul,map_mul])
 rw[ord_pow x (wg3 d.nzroot),ord_mul x (wg3 d.qn) ox,
     ord_div x (mul_ne_zero (mul_ne_zero gx ax) vx) px,
     ord_mul x (mul_ne_zero gx ax) vx,ord_mul x gx ax,go] at ww
 have h:atX x d.root=2*atX x d.a+3*atX x d.R+atX x d.P-atX x d.V:=by
  unfold atX root
  rw[map_div₀,map_mul,map_mul,map_mul,map_pow,map_pow,
     ord_div x (mul_ne_zero (mul_ne_zero (mul_ne_zero lx (pow_ne_zero _ ax)) (pow_ne_zero _ rx)) px) vx,
     ord_mul x (mul_ne_zero (mul_ne_zero lx (pow_ne_zero _ ax)) (pow_ne_zero _ rx)) px,
     ord_mul x (mul_ne_zero lx (pow_ne_zero _ ax)) (pow_ne_zero _ rx),
     ord_mul x lx (pow_ne_zero _ ax),ord_pow x ax,ord_pow x rx,d.lo]
  norm_num
 have dy:2*atX x y₀=atX x d.root+atX x d.o:=by
  unfold atX
  rw[<-ord_mul x (wg3 d.nzroot) ox,<-map_mul,ys,map_pow,ord_pow x (wg3 yn)]
  norm_num
 apply uCNP s.lo s.one s.sub s.ha s.ho (wgE x d.onz d.od) s.ev s.ht s.hv s.fj s.v0 s.reg rel h _ dy (wgE x d.nzroot z)
 have hq:=s.hq;have ho:=s.ho
 clear*-ww hq ho
 unfold atX at *
 omega
theorem simple (x:L) {i l:ℤ} (s:Site d x i l)
   (dn:d.den≠0) (nn:d.num=0) {g:E} (gl:g^2=d.lam) (z:rationalDerivative d.root=0):
   2*i-2*(l-i)-atX x d.a-2*(atX x d.P+3*l)<=atX x d.R:=
 (d.qLA x s dn nn gl).2.1 (wgE x d.nzroot z)
end Data
end ProximityPrize.SubmissionBinaryLower.ubQ.uxW
end
