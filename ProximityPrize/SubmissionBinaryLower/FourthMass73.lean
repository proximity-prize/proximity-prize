import ProximityPrize.SubmissionBinaryLower.GroupOfFourthDrop47
set_option Elab.async false
set_option linter.all false
section ProofsFourthMass73
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
open Polynomial ubl
open scoped BigOperators Classical
set_option maxHeartbeats 3700000
set_option maxRecDepth 4400
namespace Site
variable {d h e n l u a r A B y s v:ℤ}
def kPB (n a e A B:ℤ):Prop:=
 (4*A≠n+4*B->a+e=min (4*A) (n+4*B))/\min (4*A) (n+4*B)<=a+e
def u3k75 (B u e n a v:ℤ):Prop:=
 v=0\/(v=1/\1<=B/\3+u<=e/\2*a+2*u<=e/\n=1/\1<=a)
theorem u3k75.to_u3k {B u e n a v:ℤ} (h:u3k75 B u e n a v):u3k B u e n a v:=
 h
theorem first75 (p:Site d h e n l u a r A B y s)
 (tr:u3k75 B u e n a v) (pc:kPB n a e A B)
 (w:ℤ) (wn:0<=w) (lo:A+B-1<=w):d+2*u+2*v<=2*w:=by
 obtain ⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,pole,out,odd,ev,op,_,_⟩:=p
 obtain ⟨pc,pp⟩:=pc
 by_cases dd:0<d
 ·have c:=co dd;specialize pole dd;specialize odd dd;specialize ev dd
  have rr:0<u->r=0:=fun h=>off h dd
  clear co off out
  rcases tr with hv|⟨hv,hb,he,hvb,hn,ha⟩ <;> omega
 ·have de:d=0:=by omega
  by_cases uu:u=1
  ·have ht:=out uu de
   rcases tr with hv|⟨hv,hb,he,hvb,hn,ha⟩ <;> omega
  ·rcases tr with hv|⟨hv,hb,he,hvb,hn,ha⟩ <;> omega
theorem clip73 (p:Site d h e n l u a r A B y s)
 (tr:u3k B u e n a v)
 :
 5*(d+2*u)+2*v<=4*A+4/\(e=0->5*(d+2*u)<=4*A+2*n):=by
 obtain ⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,pole,out,odd,ev,op,sn,mk⟩:=p
 by_cases dd:0<d
 ·have c:=co dd
  specialize pole dd
  specialize odd dd
  specialize ev dd
  have rr:0<u->r=0:=fun h=>off h dd
  clear co off out
  rcases (show n=0\/n=1 by omega) with rfl|rfl <;>
   rcases (show r=0\/r=1 by omega) with rfl|rfl <;>
   rcases tr with hv|⟨hv,he,hn,hn',ha⟩<;>omega
 ·have de:d=0:=by omega
  by_cases uu:u=1
  ·have ht:=out uu de
   rcases tr with hv|⟨hv,he,hn,hn',ha⟩<;>omega
  rcases tr with hv|⟨hv,he,hn,hn',ha⟩<;>omega
theorem dom73 (p:Site d h e n l u a r A B y s)
 :
 d+2*u<=A:=by
 obtain ⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,pole,out,odd,ev,op,sn,mk⟩:=p
 by_cases dd:0<d
 ·have c:=co dd
  specialize pole dd
  specialize odd dd
  specialize ev dd
  have rr:0<u->r=0:=fun h=>off h dd
  clear co off out
  rcases (show n=0\/n=1 by omega) with rfl|rfl <;>
   rcases (show r=0\/r=1 by omega) with rfl|rfl <;>
   omega
 ·have de:d=0:=by omega
  by_cases uu:u=1
  ·have ht:=out uu de
   omega
  omega
theorem rem73 (p:Site d h e n l u a r A B y s)
 (tr:u3k B u e n a v)
 :
 5*(d+2*u)+12*v<=4*A+4*e+2*s+2*l:=by
 obtain ⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,pole,out,odd,ev,op,sn,mk⟩:=p
 by_cases dd:0<d
 ·have c:=co dd
  specialize pole dd
  specialize odd dd
  specialize ev dd
  have rr:0<u->r=0:=fun h=>off h dd
  clear co off out
  rcases (show n=0\/n=1 by omega) with rfl|rfl <;>
   rcases (show r=0\/r=1 by omega) with rfl|rfl <;>
   rcases tr with hv|⟨hv,he,hn,hn',ha⟩<;>omega
 ·have de:d=0:=by omega
  by_cases uu:u=1
  ·have ht:=out uu de
   rcases tr with hv|⟨hv,he,hn,hn',ha⟩<;>omega
  rcases tr with hv|⟨hv,he,hn,hn',ha⟩<;>omega
theorem adv73 (p:Site d h e n l u a r A B y s)
 (tr:u3k75 B u e n a v)
 (pc:kPB n a e A B) (pair:(A+B)%2=0)
:
 9*(d+2*u)+16*v<=8*A+4*e+2*s+2*l:=by
 obtain ⟨pc,pp⟩:=pc
 have ⟨hp,hq⟩:=p.clip73 tr.to_u3k
 have dc:=p.dom73
 have hc:=p.rem73 tr.to_u3k
 obtain ⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,pole,out,odd,ev,op,sn,mk⟩:=p
 have ou:2*a<=e+2+3*n:=by omega
 have ab:(A+2<=B/\a+e=4*A)\/(A=B/\4*A<=a+e)\/(B+2<=A/\a+e=n+4*B):=by
  clear * - nd pc pp pair
  omega
 clear pc pp co off out odd ev pole df eq hk rp op dis
 have n0:0<=d+2*u:=by omega
 have evd:(d+2*u)%2=0:=by omega
 clear d0 d2
 rcases ab with ⟨ab,q⟩|⟨ab,q⟩|⟨ab,q⟩ <;>
  rcases tr with hv|⟨hv,he,hn,hvb,hn',hv'⟩ <;>
   omega
theorem uD1z (p:Site d h e n l u a r A B y s)
 (tr:u3k75 B u e n a v)
 (pc:kPB n a e A B) (pair:(A+B)%2=0)
 (ne:A=2->B≠0):
 12*(d+2*u)+24*v<=10*A+8*e+2*s+2*l:=by
 obtain ⟨pc,pp⟩:=pc
 have ⟨hp,hq⟩:=p.clip73 tr.to_u3k
 have dc:=p.dom73
 have hc:=p.rem73 tr.to_u3k
 have ha:=p.adv73 tr ⟨pc,pp⟩ pair
 obtain ⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,pole,out,odd,ev,op,sn,mk⟩:=p
 have ou:2*a<=e+2+3*n:=by omega
 have ab:(A+2<=B/\a+e=4*A)\/(A=B/\4*A<=a+e)\/(B+2<=A/\a+e=n+4*B):=by
  clear * - nd pc pp pair
  omega
 clear pc pp co off out odd ev pole df eq hk rp op dis
 have n0:0<=d+2*u:=by omega
 have evd:(d+2*u)%2=0:=by omega
 clear d0 d2
 rcases ab with ⟨ab,q⟩|⟨ab,q⟩|⟨ab,q⟩ <;>
  rcases tr with hv|⟨hv,he,hn,hvb,hn',hv'⟩ <;>
   omega
theorem pole74 (p:Site d h e n l u a r A B y s) :
 3*(d+2*u)+2*l+2*a-2<=4*A/\
 (d+2*u<=2*u\/7*(d+2*u)+2*l<=4*A+6+10*u\/5*(d+2*u)+e+3*n<=4*A+a+2*l+4+4*u):=by
 obtain ⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,pole,out,odd,ev,op,sn,mk⟩:=p
 refine ⟨by omega,?_⟩
 by_cases dd:0<d
 ·have c:=co dd
  specialize pole dd
  have rr:0<u->r=0:=fun h=>off h dd
  by_cases ha:a<2*(d-r)
  ·have py:=pole ha
   right;right;omega
  ·right;left;omega
 ·left;omega
theorem uCRw (p:Site d h e n l u a r A B y s)
 (tr:u3k75 B u e n a v)
 (pc:kPB n a e A B) (pair:(A+B)%2=0)
 (ne:A≠B+2*(a+e)+2)
 (ne4:B+2*(a+e)≠A+4) (ne6:B+2*(a+e)≠A+6):
 7*(d+2*u)+12*v<=6*A+2*e+2*s+2*l:=by
 obtain ⟨pc,pp⟩:=pc
 have ⟨hp,hq⟩:=p.clip73 tr.to_u3k
 have dc:=p.dom73
 have hc:=p.rem73 tr.to_u3k
 have ha:=p.adv73 tr ⟨pc,pp⟩ pair
 have hpl:=p.pole74.1
 obtain ⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,pole,out,odd,ev,op,sn,mk⟩:=p
 have ou:2*a<=e+2+3*n:=by omega
 have ab:(A+2<=B/\a+e=4*A)\/(A=B/\4*A<=a+e)\/(B+2<=A/\a+e=n+4*B):=by
  clear * - nd pc pp pair
  omega
 clear pc pp co off out odd ev pole df eq hk rp op
 have n0:0<=d+2*u:=by omega
 have evd:(d+2*u)%2=0:=by omega
 clear d0 d2
 have ak:n=0\/1<=l\/a=0\/1<=s:=by
  rcases (show n=0\/n=1 by omega) with hn0|hn1
  ·exact .inl hn0
  ·rcases (show l=0\/1<=l by omega) with hl0|hl1
   ·rcases (show a=0\/1<=a by omega) with ha0|ha1
    ·exact .inr (.inr (.inl ha0))
    ·exact .inr (.inr (.inr (mk hn1 hl0 ha1)))
   ·exact .inr (.inl hl1)
 clear mk
 by_cases hA:18<=A
 ·rcases ab with ⟨ab,q⟩|⟨ab,q⟩|⟨ab,q⟩ <;>
   rcases tr with hv|⟨hv,he,hn,hvb,hn',hv'⟩ <;>
   rcases ak with hmk|hmk|hmk|hmk <;>
   linarith
 ·have hAl:A<=17:=by omega
  clear hA
  rcases ab with ⟨ab,q⟩|⟨ab,q⟩|⟨ab,q⟩ <;>
   rcases tr with hv|⟨hv,he,hn,hvb,hn',hv'⟩ <;>
   rcases ak with hmk|hmk|hmk|hmk <;>
   (interval_cases A <;> omega)
theorem wk74 {w z:ℤ} (p:Site d h e n l u a r A B y s)
 (tr:u3k75 B u e n a v)
 (pc:kPB n a e A B) (pair:(A+B)%2=0)
 (wn:0<=w) (wlow:A+B-2<=w) (w4:(A-B)%4=0->A+B<=w)
 (zn:0<=z) (zle:A<=B+2*(a+e)->3*A<=z) (zsym:2*A+B+2*(a+e)-4<=z)
 (av:A<=B+2*(a+e)->(B+2*(a+e)-A)%8=0->2*A+B+2*(a+e)<=z)
 (aq:A<=B+2*(a+e)->(B+2*(a+e)-A)%8=2->2*A+B+2*(a+e)-2<=z)
 (aw:B+2*(a+e)<A->(A-(B+2*(a+e)))%8=0->2*A+B+2*(a+e)<=z):
 856*(d+2*u)+1950*v<=635*A+148*e+142*s+335*l+109*w+50*z:=by
 obtain ⟨pc,pp⟩:=pc
 have ⟨hp,hq⟩:=p.clip73 tr.to_u3k
 have dc:=p.dom73
 have hc:=p.rem73 tr.to_u3k
 have ha:=p.adv73 tr ⟨pc,pp⟩ pair
 obtain ⟨hpl1,am⟩:=p.pole74
 obtain ⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,pole,out,odd,ev,op,sn,mk⟩:=p
 have ou:2*a<=e+2+3*n:=by omega
 have ab:(A+2<=B/\a+e=4*A)\/(A=B/\4*A<=a+e)\/(B+2<=A/\a+e=n+4*B):=by
  clear * - nd pc pp pair
  omega
 have ak:u<=0\/d+2*u<=2*u\/a≠1:=by
  by_cases hu:0<u
  ·by_cases hd:0<d
   ·exact .inr (.inr (ev hd (off hu hd)))
   ·exact .inr (.inl (by omega))
  ·exact .inl (by omega)
 clear pc pp co off out odd ev pole df eq hk rp op
 have n0:0<=d+2*u:=by omega
 have evd:(d+2*u)%2=0:=by omega
 clear d0 d2
 have al:n=0\/1<=l\/a=0\/1<=s:=by
  rcases (show n=0\/n=1 by omega) with hn0|hn1
  ·exact .inl hn0
  ·rcases (show l=0\/1<=l by omega) with hl0|hl1
   ·rcases (show a=0\/1<=a by omega) with ha0|ak
    ·exact .inr (.inr (.inl ha0))
    ·exact .inr (.inr (.inr (mk hn1 hl0 ak)))
   ·exact .inr (.inl hl1)
 clear mk
 by_cases hA:14<=A
 ·clear am hq w4 av aq aw ak
  rcases ab with ⟨ab,q⟩|⟨ab,q⟩|⟨ab,q⟩ <;>
   rcases tr with hv|⟨hv,he,hn,hvb,hn',hv'⟩ <;>
   rcases al with hmk|hmk|hmk|hmk <;>
   (by_cases hg:A<=B+2*(a+e)
    ·have hz:=zle hg;clear zle;linarith
    ·clear zle;linarith)
 ·have hAl:A<=13:=by omega
  clear hA
  have ao:1<=e\/5*(d+2*u)<=4*A+2*n:=by
   rcases (show e=0\/1<=e by omega) with he0|he1
   ·exact .inr (hq he0)
   ·exact .inl he1
  clear hq
  have aA:
    (A<=B+2*(a+e)/\(B+2*(a+e)-A)%8=0/\2*A+B+2*(a+e)<=z)\/
    (A<=B+2*(a+e)/\(B+2*(a+e)-A)%8=2/\2*A+B+2*(a+e)-2<=z)\/
    (A<=B+2*(a+e)/\(B+2*(a+e)-A)%8≠0/\(B+2*(a+e)-A)%8≠2)\/
    (B+2*(a+e)<A/\(A-(B+2*(a+e)))%8=0/\2*A+B+2*(a+e)<=z)\/
    (B+2*(a+e)<A/\(A-(B+2*(a+e)))%8≠0):=by
   by_cases hg:A<=B+2*(a+e)
   ·by_cases r0:(B+2*(a+e)-A)%8=0
    ·exact .inl ⟨hg,r0,av hg r0⟩
    ·by_cases r2:(B+2*(a+e)-A)%8=2
     ·exact .inr (.inl ⟨hg,r2,aq hg r2⟩)
     ·exact .inr (.inr (.inl ⟨hg,r0,r2⟩))
   ·have hg':B+2*(a+e)<A:=by omega
    by_cases r0:(A-(B+2*(a+e)))%8=0
    ·exact .inr (.inr (.inr (.inl ⟨hg',r0,aw hg' r0⟩)))
    ·exact .inr (.inr (.inr (.inr ⟨hg',r0⟩)))
  clear av aq aw
  rcases ab with ⟨ab,q⟩|⟨ab,q⟩|⟨ab,q⟩ <;>
   rcases tr with hv|⟨hv,he,hn,hvb,hn',hv'⟩ <;>
   (by_cases h4:(A-B)%4=0
    ·have hw:=w4 h4;clear w4
     rcases aA with ⟨hg,r0,hm⟩|⟨hg,r2,hm⟩|⟨hg,r0,r2⟩|⟨hg,r0,hm⟩|⟨hg,r0⟩
     ·have hz:=zle hg;clear zle;interval_cases A <;> first|omega|(rcases al with hmk|hmk|hmk|hmk <;> rcases ao with he1|he0 <;> rcases am with hpl|hpl|hpl <;> first|omega|(rcases ak with ak|ak|ak <;> omega))
     ·have hz:=zle hg;clear zle;interval_cases A <;> first|omega|(rcases al with hmk|hmk|hmk|hmk <;> rcases ao with he1|he0 <;> rcases am with hpl|hpl|hpl <;> first|omega|(rcases ak with ak|ak|ak <;> omega))
     ·have hz:=zle hg;clear zle;interval_cases A <;> first|omega|(rcases al with hmk|hmk|hmk|hmk <;> rcases ao with he1|he0 <;> rcases am with hpl|hpl|hpl <;> first|omega|(rcases ak with ak|ak|ak <;> omega))
     ·clear zle;interval_cases A <;> first|omega|(rcases al with hmk|hmk|hmk|hmk <;> rcases ao with he1|he0 <;> rcases am with hpl|hpl|hpl <;> first|omega|(rcases ak with ak|ak|ak <;> omega))
     ·clear zle;interval_cases A <;> first|omega|(rcases al with hmk|hmk|hmk|hmk <;> rcases ao with he1|he0 <;> rcases am with hpl|hpl|hpl <;> first|omega|(rcases ak with ak|ak|ak <;> omega))
    ·clear w4
     rcases aA with ⟨hg,r0,hm⟩|⟨hg,r2,hm⟩|⟨hg,r0,r2⟩|⟨hg,r0,hm⟩|⟨hg,r0⟩
     ·have hz:=zle hg;clear zle;interval_cases A <;> first|omega|(rcases al with hmk|hmk|hmk|hmk <;> rcases ao with he1|he0 <;> rcases am with hpl|hpl|hpl <;> first|omega|(rcases ak with ak|ak|ak <;> omega))
     ·have hz:=zle hg;clear zle;interval_cases A <;> first|omega|(rcases al with hmk|hmk|hmk|hmk <;> rcases ao with he1|he0 <;> rcases am with hpl|hpl|hpl <;> first|omega|(rcases ak with ak|ak|ak <;> omega))
     ·have hz:=zle hg;clear zle;interval_cases A <;> first|omega|(rcases al with hmk|hmk|hmk|hmk <;> rcases ao with he1|he0 <;> rcases am with hpl|hpl|hpl <;> first|omega|(rcases ak with ak|ak|ak <;> omega))
     ·clear zle;interval_cases A <;> first|omega|(rcases al with hmk|hmk|hmk|hmk <;> rcases ao with he1|he0 <;> rcases am with hpl|hpl|hpl <;> first|omega|(rcases ak with ak|ak|ak <;> omega))
     ·clear zle;interval_cases A <;> first|omega|(rcases al with hmk|hmk|hmk|hmk <;> rcases ao with he1|he0 <;> rcases am with hpl|hpl|hpl <;> first|omega|(rcases ak with ak|ak|ak <;> omega)))
end Site
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
open Polynomial ubl ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 3700000
set_option maxRecDepth 4800
namespace Jet73
variable {F:Type*} [Field F] [CharP F 2]
local notation (priority:=high) "X" => Polynomial.X
def kPC (t l s v:ℤ):Prop:=
 s+2*v<=279038/\
 952193*t+1268493*l+86172*s<=311933000000+1095331*v/\
 925454*t+1209496*l+32911*s<=293877000000+1143167*v/\
 942799*t+1240555*l+63086*s<=304028000000+1113749*v
theorem gate {t l v D u T e A s:ℤ}
 (cap:Caps t l v D u T e)
 (top:2*T<=t+l)
 (upper:4*A+3*T<=2*D+4*(l+u)+4*t)
 (mark:kPC t l s v) (hn:0<=s)
 (dom:D+2*u<=A)
 (rem:5*(D+2*u)+12*v<=4*A+4*e+2*s+2*l):
 t+e<D+2*u+2*v/\
 10*A+8*e+2*s+2*l<12*(D+2*u)+24*v/\
 6*A+2*e+2*s+2*l<7*(D+2*u)+12*v/\
 (9*(D+2*u)+16*v<=8*A+4*e+2*s+2*l →
  ∀w z:ℤ,2*w<=t+e->2*z<=2*A+5*(t+e) →
  635*A+148*e+142*s+335*l+109*w+50*z<856*(D+2*u)+1950*v):=by
 obtain ⟨h0,h1,h2,h3⟩:=mark
 obtain ⟨_,_,_,_,_,_,_,_,_,_⟩:=cap
 refine ⟨?_,?_,?_,?_⟩
 ·linarith
 ·linarith
 ·linarith
 ·intro ha w z hw hz
  linarith
end Jet73
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end ProofsFourthMass73
section ProofsFourthDivided73
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
open Polynomial ubl
open scoped BigOperators Classical
set_option maxHeartbeats 3700000
set_option maxRecDepth 4800
namespace Jet73
variable {F:Type*} [Field F] [CharP F 2]
local notation (priority:=high) "X" => Polynomial.X
omit [CharP F 2] in
theorem zoq (p q:F[X]):
 hasseDeriv 2 (p*q)=hasseDeriv 0 p*hasseDeriv 2 q+hasseDeriv 1 p*hasseDeriv 1 q+hasseDeriv 2 p*hasseDeriv 0 q:=by
 rw[hasseDeriv_mul,show Finset.antidiagonal 2={(0,2),(1,1),(2,0)} by decide]
 simp only [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
  Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton]
 <;> ring
omit [CharP F 2] in
theorem zos (p q:F[X]):
 hasseDeriv 3 (p*q)=hasseDeriv 0 p*hasseDeriv 3 q+hasseDeriv 1 p*hasseDeriv 2 q+hasseDeriv 2 p*hasseDeriv 1 q+hasseDeriv 3 p*hasseDeriv 0 q:=by
 rw[hasseDeriv_mul,show Finset.antidiagonal 3={(0,3),(1,2),(2,1),(3,0)} by decide]
 simp only [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
  Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton]
 <;> ring
omit [CharP F 2] in
theorem zor (p q:F[X]):
 hasseDeriv 4 (p*q)=hasseDeriv 0 p*hasseDeriv 4 q+hasseDeriv 1 p*hasseDeriv 3 q+hasseDeriv 2 p*hasseDeriv 2 q+hasseDeriv 3 p*hasseDeriv 1 q+hasseDeriv 4 p*hasseDeriv 0 q:=by
 rw[hasseDeriv_mul,show Finset.antidiagonal 4={(0,4),(1,3),(2,2),(3,1),(4,0)} by decide]
 simp only [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
  Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton]
 <;> ring
noncomputable def knot (k A G:F[X]):F[X]:=
 A*hasseD 4 A G+(hasseDeriv 2 A+k*A)*hasseD 2 A G
theorem sq (p:F[X]):(p^2).derivative=0:=by
 rw[pow_two,derivative_mul,mul_comm (derivative p) p]
 exact CharTwo.add_self_eq_zero _
omit [CharP F 2] in
theorem hlin (x:F) (n:ℕ) (p:F[X]):
 hasseDeriv (n+1) ((X-C x)*p)=(X-C x)*hasseDeriv (n+1) p+hasseDeriv n p:=by
 rw[hasseDeriv_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b=>hasseDeriv a (X-C x)*hasseDeriv b p) (n+1)]
 rw[Finset.sum_range_succ',Finset.sum_range_succ']
 have z:(∑ j∈Finset.range n,hasseDeriv (j+1+1) (X-C x)*hasseDeriv (n+1-(j+1+1)) p)=0:=by
  apply Finset.sum_eq_zero
  intro i _
  rw[hasseDeriv_eq_zero_of_lt_natDegree _ _ (by rw[natDegree_X_sub_C];omega),zero_mul]
 rw[z,zero_add,hasseDeriv_zero,LinearMap.id_apply,hasseDeriv_one,derivative_X_sub_C,one_mul,Nat.add_sub_cancel,Nat.sub_zero,add_comm]
theorem h3 {A G:F[X]} (flat:(A*G).derivative=0):
 A*hasseD 3 A G+A.derivative*hasseD 2 A G=0:=by
 have h:hasseDeriv 3 (A*G)=0:=by
  have p:=DFunLike.congr_fun (hasseDeriv_comp (R:=F) 2 1) (A*G)
  change hasseDeriv 2 (hasseDeriv 1 (A*G))=3 • hasseDeriv 3 (A*G) at p
  rw[hasseDeriv_one,flat,map_zero,show (3:ℕ)=2+1 by rfl,add_smul,one_smul,two_smul,CharTwo.add_self_eq_zero,zero_add] at p
  exact p.symm
 rw[zos,hasseDeriv_zero,LinearMap.id_apply,LinearMap.id_apply,hasseDeriv_one] at h
 rw[derivative_mul] at flat
 unfold hasseD
 linear_combination A*h - hasseDeriv 2 A*flat +
  (G*hasseDeriv 2 A*A.derivative)*CharTwo.two_eq_zero (R:=F[X])
theorem scale (x:F) (k A G:F[X]) (flat:(A*G).derivative=0):
 knot k ((X-C x)*A) ((X-C x)*G)=(X-C x)^3*knot k A G:=by
 have s:=h3 flat
 have q (n:ℕ):hasseD (n+1) ((X-C x)*A) ((X-C x)*G)=
   (X-C x)^2*hasseD (n+1) A G+(X-C x)*hasseD n A G:=by
  unfold hasseD
  rw[hlin,hlin];ring
 have h:hasseD 1 A G=0:=by
  rw[hasseD,hasseDeriv_one,mul_comm G,← derivative_mul,flat]
 unfold knot
 rw[q 3,q 1,h,mul_zero,add_zero,hlin,hasseDeriv_one]
 linear_combination (X-C x)^2*s
end Jet73
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
open Polynomial ubl ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 3700000
set_option maxRecDepth 4800
namespace Jet73
variable {F:Type*} [Field F] [CharP F 2]
local notation (priority:=high) "X" => Polynomial.X
theorem prep {M A B P:F[X]}
 (lin:∀n,M.coeff n≠0-> ∃r:ℕ,n=2^r)
 (one:M.coeff 1≠0)
 (eq:P=A^4+M*B^4) (bn:B≠0):
 4*B.natDegree<=P.natDegree/\
 (∀j:ℕ,2*(hasseD j A B).natDegree<=P.natDegree)/\
 ∃ c:F,hasseDeriv 2 P=C c*P.derivative:=by
 have z1 (u:F[X]):hasseDeriv 1 (u^4)=0:=
  unl 2 1 (by decide) u
 have z2 (u:F[X]):hasseDeriv 2 (u^4)=0:=
  unl 2 2 (by decide) u
 have dp:P.derivative=C (M.coeff 1)*B^4:=by
  rw[eq,map_add,derivative_mul,← hasseDeriv_one,z1,z1,
   u7Q M lin 1 (by decide),mul_zero,add_zero,zero_add]
 have db:=Polynomial.natDegree_derivative_le P
 rw[dp,natDegree_mul (C_ne_zero.mpr one) (pow_ne_zero 4 bn),natDegree_C,natDegree_pow,zero_add] at db
 refine ⟨by omega,?_,M.coeff 2/M.coeff 1,?_⟩
 ·intro j
  have hp:A^4=M*B^4+P:=by
   rw[eq,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
  have h:=uAg8 M A B P 0 j lin hp
  norm_num at h;omega
 ·have p2:hasseDeriv 2 P=C (M.coeff 2)*B^4:=by
   rw[eq,map_add,zoq,z2,z1,z2,hasseDeriv_zero,LinearMap.id_apply,
    u7Q M lin 2 (by decide),LinearMap.id_apply]
   ring
  rw[p2,dp,← mul_assoc,← map_mul,div_mul_cancel₀ _ one]
theorem zot (c:F) (A B P:F[X]) (hp:hasseDeriv 2 P=C c*P.derivative):
 knot (C c^2) A (B*P^2)=
 A*hasseD 4 A B*P^2+hasseDeriv 2 A*hasseD 2 A B*P^2 +
 A*hasseD 2 A B*P.derivative^2+(C c^2)*A*hasseD 2 A B*P^2:=by
 have p2:hasseDeriv 2 (P^2)=P.derivative^2:=by
  simpa only [hasseDeriv_one] using uw0 1 P
 have p4:hasseDeriv 4 (P^2)=C c^2*P.derivative^2:=by
  rw[show 4=2*2 by decide,uw0,hp,mul_pow]
 unfold knot hasseD
 rw[zor B (P^2),zoq B (P^2),p4,p2,
  uAFm 1 P,uAFm 0 P,hasseDeriv_zero]
 simp only [LinearMap.id_apply]
 linear_combination (A^2*B*C c^2*P.derivative^2)*CharTwo.two_eq_zero (R:=F[X])
theorem kPG (c:F) (A B P:F[X]) (hp:hasseDeriv 2 P=C c*P.derivative)
 (ds:∀j:ℕ,2*(hasseD j A B).natDegree<=P.natDegree):
 2*(knot (C c^2) A (B*P^2)).natDegree<=2*A.natDegree+5*P.natDegree:=by
 rw[zot c A B P hp]
 have m (p q:F[X]) (j:ℕ) (u:p.natDegree<=A.natDegree) (v:q.natDegree<=P.natDegree):
   2*(p*hasseD j A B*q^2).natDegree<=2*A.natDegree+5*P.natDegree:=by
  have h:=natDegree_mul_le (p:=p*hasseD j A B) (q:=q^2)
  rw[natDegree_pow] at h
  have:=natDegree_mul_le (p:=p) (q:=hasseD j A B)
  specialize ds j;omega
 have w (p q:F[X]) (u:2*p.natDegree<=2*A.natDegree+5*P.natDegree)
  (v:2*q.natDegree<=2*A.natDegree+5*P.natDegree):
  2*(p+q).natDegree<=2*A.natDegree+5*P.natDegree:=by
  have:=natDegree_add_le p q;omega
 refine w _ _ (w _ _ (w _ _ (m A P 4 le_rfl le_rfl)
  (m _ P 2 (natDegree_hasseDeriv_le _ _) le_rfl))
  (m A _ 2 le_rfl ((Polynomial.natDegree_derivative_le P).trans (Nat.sub_le _ _)))) (m _ P 2 ?_ le_rfl)
 refine natDegree_mul_le.trans ?_
 rw[natDegree_pow,natDegree_C];omega
end Jet73
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
open Polynomial ubl ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 3700000
set_option maxRecDepth 4800
namespace Jet73
variable {F:Type*} [Field F] [CharP F 2]
local notation (priority:=high) "X" => Polynomial.X
omit [CharP F 2] in
theorem divord (x:F) {A:F[X]} (n:ℕ) (h:(n:ℤ)<=mult x A):
 (X-C x)^n∣A:=by
 exact (pow_dvd_pow _ (show n<=A.rootMultiplicity x by unfold mult at h;omega)).trans
  (pow_rootMultiplicity_dvd _ _)
omit [CharP F 2] in
theorem orddiv (x:F) {A:F[X]} (an:A≠0) (n:ℕ) (h:(X-C x)^n∣A):
 (n:ℤ)<=mult x A:=by
 obtain ⟨u,rfl⟩:=h
 have un:=right_ne_zero_of_mul an
 rw[mult_mul _ (pow_ne_zero n (X_sub_C_ne_zero _)) un]
 simp only[mult,rootMultiplicity_X_sub_C_pow];omega
omit [CharP F 2] in
theorem hdiv (x:F) (A:F[X]) (n k:ℕ) (h:(n:ℤ)+k<=mult x A):
 (X-C x)^n ∣ hasseDeriv k A:=by
 obtain ⟨p,hp⟩:=divord x (A:=A) (n+k) (by omega)
 rw[hp]
 simpa using u0x x p (n+k) k
theorem pair (x:F) {A B:F[X]} (an:A≠0) (bn:B≠0) (h:hasseD 1 A B=0):
 (mult x A+mult x B)%2=0:=by
 have f:(A*B).derivative=0:=by
  rw[derivative_mul,mul_comm A.derivative];simpa only[hasseD,hasseDeriv_one] using h
 have hw:hasseD 1 (A*B) 1=0:=by simp[hasseD,hasseDeriv_one,f]
 have hv:=u7w x (A*B) 1 (mul_ne_zero an bn) (by simp) 0 (by simp) hw
 rw[←mult_mul x an bn];unfold mult;norm_num at hv;omega
theorem scale_pow (x:F) (k A G:F[X]) (r:ℕ) (flat:(A*G).derivative=0):
 knot k ((X-C x)^r*A) ((X-C x)^r*G)=(X-C x)^(3*r)*knot k A G:=by
 induction r with
 | zero=>simp
 | succ r ih=>
  have eq:(((X-C x)^r*A)*((X-C x)^r*G)).derivative=0:=by
   rw[show (X-C x)^r*A*((X-C x)^r*G)=((X-C x)^r)^2*(A*G) by ring,derivative_mul,sq,flat]
   ring
  rw[pow_succ',mul_assoc,mul_assoc,scale x k _ _ eq,ih,← mul_assoc,← pow_add]
  ring_nf
theorem shrink (x:F) {A G:F[X]} (h:(A*G).derivative=0) (k:F[X]) {r:ℕ}
 (da:(r:ℤ)<=mult x A) (dg:(r:ℤ)<=mult x G):
 ∃a g:F[X],A=(X-C x)^r*a/\G=(X-C x)^r*g/\
  knot k A G=(X-C x)^(3*r)*knot k a g:=by
 obtain ⟨a,h1⟩:=divord x r da
 obtain ⟨g,h2⟩:=divord x r dg
 refine ⟨a,g,h1,h2,?_⟩
 rw[h1,h2]
 apply scale_pow
 rw[show A*G=((X-C x)^r)^2*(a*g) by rw[h1,h2];ring,derivative_mul,sq,zero_mul,zero_add] at h
 exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 (pow_ne_zero r (X_sub_C_ne_zero x)))
theorem knot_ne (x:F) {A G:F[X]} (an:A≠0) (gn:G≠0) (h:(A*G).derivative=0)
 (k:F[X]) (off:mult x A=mult x G+2):knot k A G≠0:=by
 obtain ⟨a,g,ha,hg,he⟩:=shrink x h k (r:=G.rootMultiplicity x)
  (by change mult x G<=_;omega) le_rfl
 have na:a≠0:=by intro z;simp[ha,z] at an
 have ng:g≠0:=by intro z;apply gn;rw[hg,z,mul_zero]
 have nc:=pow_ne_zero (G.rootMultiplicity x) (X_sub_C_ne_zero x)
 have va:=congrArg (mult x) ha
 have vg:=congrArg (mult x) hg
 rw[mult_mul _ nc na] at va
 rw[mult_mul _ nc ng] at vg
 have u:g.eval x≠0:=by
  intro z
  obtain ⟨l,hl⟩:=dvd_iff_isRoot.mpr (show IsRoot g x from z)
  have w:=orddiv x ng 1 (by rw[pow_one];exact ⟨l,hl⟩)
  simp only[mult,rootMultiplicity_X_sub_C_pow] at vg w;omega
 have deg:a.rootMultiplicity x=2:=by
  simp only[mult,rootMultiplicity_X_sub_C_pow] at va off;omega
 obtain ⟨b,hb⟩:=pow_rootMultiplicity_dvd a x
 rw[deg] at hb
 have nb:b≠0:=by intro z;simp[hb,z] at na
 have un:b.eval x≠0:=by
  intro z
  have w:=orddiv x nb 1 (by rw[pow_one];exact dvd_iff_isRoot.mpr z)
  have aa:=congrArg (mult x) hb
  rw[mult_mul _ (pow_ne_zero 2 (X_sub_C_ne_zero x)) nb] at aa
  simp only[mult,rootMultiplicity_X_sub_C_pow] at aa w;omega
 have z:a.eval x=0:=by simp[hb]
 have z2:(hasseDeriv 2 a).eval x=b.eval x:=by
  rw[hb,zoq,show hasseDeriv 2 ((X-C x)^2)=(1:F[X]) by
   have u:=uw0 1 (X-C x);rw[mul_one,hasseDeriv_one,derivative_X_sub_C,one_pow] at u;exact u]
  simp[hasseDeriv_zero,hasseDeriv_one,sq]
 rw[he]
 apply mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _))
 intro heq
 have:=congrArg (eval x) heq
 simp[knot,hasseD,z,z2,un,u] at this
theorem knot_order (x:F) {A G:F[X]} (an:A≠0) (gn:G≠0) (h:(A*G).derivative=0)
 (k:F[X]) (hn:knot k A G≠0):
 3*mult x A<=mult x (knot k A G)\/mult x G<mult x A/\
 2*mult x A+mult x G-4<=mult x (knot k A G):=by
 by_cases le:mult x A<=mult x G
 ·left
  obtain ⟨a,g,_,_,he⟩:=shrink x h k (r:=A.rootMultiplicity x) le_rfl le
  have r:=orddiv x hn (3*A.rootMultiplicity x) ⟨_,he⟩
  simpa only[Nat.cast_mul,Nat.cast_ofNat,mult] using r
 right;refine ⟨by omega,?_⟩
 let n:=G.rootMultiplicity x
 obtain ⟨a,g,ha,hg,he⟩:=shrink x h k (r:=n)
  (by change mult x G<=_;omega) le_rfl
 have na:a≠0:=by intro z;simp[ha,z] at an
 have va:=congrArg (mult x) ha
 rw[mult_mul _ (pow_ne_zero n (X_sub_C_ne_zero _)) na] at va
 have nz:knot k a g≠0:=by intro hz;apply hn;rw[he,hz,mul_zero]
 rw[he,mult_mul _ (pow_ne_zero _ (X_sub_C_ne_zero _)) nz]
 let r:=a.rootMultiplicity x
 let p:=X-C x
 have ax:p^r∣a:=pow_rootMultiplicity_dvd _ _
 have ak:p^(r-2)∣hasseDeriv 2 a:=by
  obtain ⟨t,ht⟩:=ax
  rw[ht];exact u0x x t r 2
 have al:p^(r-4)∣hasseDeriv 4 a:=by
  obtain ⟨t,ht⟩:=ax
  rw[ht];exact u0x x t r 4
 have t2:p^(r-2)∣a:=(pow_dvd_pow _ (by omega:r-2<=r)).trans ax
 have t4:p^(r-4)∣a:=(pow_dvd_pow _ (by omega:r-4<=r)).trans ax
 have vk:p^(2*r-4)∣knot k a g:=by
  unfold knot hasseD
  apply dvd_add
  ·refine (pow_dvd_pow _ (show 2*r-4<=r+(r-4) by omega)).trans ?_
   rw[pow_add];exact mul_dvd_mul ax (dvd_add (dvd_mul_of_dvd_right al _) (dvd_mul_of_dvd_left t4 _))
  ·refine (pow_dvd_pow _ (show 2*r-4<=r-2+(r-2) by omega)).trans ?_
   rw[pow_add];exact mul_dvd_mul (dvd_add ak (dvd_mul_of_dvd_right t2 _))
    (dvd_add (dvd_mul_of_dvd_right ak _) (dvd_mul_of_dvd_left t2 _))
 have ov:=orddiv x nz (2*r-4) vk
 simp only[mult,rootMultiplicity_X_sub_C_pow,Nat.cast_mul,Nat.cast_ofNat] at va ov ⊢
 unfold n at va ⊢;unfold r at ov;omega
theorem knot_sym (x:F) {A G:F[X]} (an:A≠0) (gn:G≠0) (h:(A*G).derivative=0)
 (k:F[X]) (hn:knot k A G≠0):
 2*mult x A+mult x G-4<=mult x (knot k A G):=by
 by_cases le:mult x A<=mult x G
 case neg =>
  rcases knot_order x an gn h k hn with h3|⟨_,hs⟩
  ·omega
  ·exact hs
 let n:=A.rootMultiplicity x
 obtain ⟨a,g,ha,hg,he⟩:=shrink x h k (r:=n) le_rfl (by change mult x A<=_;omega)
 have ng:g≠0:=by intro z;apply gn;rw[hg,z,mul_zero]
 have vg:=congrArg (mult x) hg
 rw[mult_mul _ (pow_ne_zero n (X_sub_C_ne_zero _)) ng] at vg
 have nz:knot k a g≠0:=by intro hz;apply hn;rw[he,hz,mul_zero]
 rw[he,mult_mul _ (pow_ne_zero _ (X_sub_C_ne_zero _)) nz]
 let r:=g.rootMultiplicity x
 let p:=X-C x
 have gx:p^r∣g:=pow_rootMultiplicity_dvd _ _
 have al:p^(r-2)∣hasseDeriv 2 g:=by
  obtain ⟨t,ht⟩:=gx;rw[ht];exact u0x x t r 2
 have ak:p^(r-4)∣hasseDeriv 4 g:=by
  obtain ⟨t,ht⟩:=gx;rw[ht];exact u0x x t r 4
 have g2:p^(r-2)∣g:=(pow_dvd_pow _ (by omega:r-2<=r)).trans gx
 have g4:p^(r-4)∣g:=(pow_dvd_pow _ (by omega:r-4<=r)).trans gx
 have vk:p^(r-4)∣knot k a g:=by
  unfold knot hasseD
  apply dvd_add
  ·exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left g4 _) (dvd_mul_of_dvd_right ak _)) _
  ·exact (pow_dvd_pow _ (by omega:r-4<=r-2)).trans
    (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left g2 _) (dvd_mul_of_dvd_right al _)) _)
 have ov:=orddiv x nz (r-4) vk
 simp only[mult,rootMultiplicity_X_sub_C_pow,Nat.cast_mul,Nat.cast_ofNat] at vg ov ⊢
 unfold n at vg ⊢;unfold r at ov;omega
private theorem ai (x:F) (a b k:F[X]):
 knot k a ((X-C x)^4*b)=(X-C x)^4*knot k a b+a^2*b:=by
 have h1:hasseDeriv 1 ((X-C x)^4)=0:=unl 2 1 (by decide) _
 have h2:hasseDeriv 2 ((X-C x)^4)=0:=unl 2 2 (by decide) _
 have h3':hasseDeriv 3 ((X-C x)^4)=0:=unl 2 3 (by decide) _
 have h4:hasseDeriv 4 ((X-C x)^4)=1:=by
  have ht:=uyv 2 1 (X-C x)
  change hasseDeriv 4 ((X-C x)^4)=(hasseDeriv 1 (X-C x))^4 at ht
  rw[ht,hasseDeriv_one,derivative_X_sub_C,one_pow]
 unfold knot hasseD
 rw[zor,zoq,h1,h2,h3',h4,hasseDeriv_zero,LinearMap.id_apply,LinearMap.id_apply]
 ring
theorem kPF (x:F) {A G:F[X]} (an:A≠0) (gn:G≠0) (h:(A*G).derivative=0)
 (k:F[X]) (off:mult x G=mult x A+4\/mult x G=mult x A+6):knot k A G≠0:=by
 obtain ⟨a,g,ha,hg,he⟩:=shrink x h k (r:=A.rootMultiplicity x)
  le_rfl (by change mult x A<=_;omega)
 have na:a≠0:=by intro z;apply an;rw[ha,z,mul_zero]
 have ng:g≠0:=by intro z;apply gn;rw[hg,z,mul_zero]
 have nc:=pow_ne_zero (A.rootMultiplicity x) (X_sub_C_ne_zero x)
 have va:=congrArg (mult x) ha
 have vg:=congrArg (mult x) hg
 rw[mult_mul _ nc na] at va
 rw[mult_mul _ nc ng] at vg
 have ncval:mult x ((X-C x)^A.rootMultiplicity x)=mult x A:=by
  simp only[mult,rootMultiplicity_X_sub_C_pow]
 have aa:mult x a=0:=by omega
 have gg:4<=mult x g/\mult x g<=6:=by omega
 obtain ⟨b,hb⟩:=divord x (A:=g) 4 (by omega)
 have nb:b≠0:=by intro z;apply ng;rw[hb,z,mul_zero]
 have vb:=congrArg (mult x) hb
 rw[mult_mul _ (pow_ne_zero 4 (X_sub_C_ne_zero x)) nb] at vb
 have v4:mult x ((X-C x)^4)=4:=by simp only[mult,rootMultiplicity_X_sub_C_pow,Nat.cast_ofNat]
 rw[he,hb,ai]
 apply mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero x))
 intro bad
 have dvd:(X-C x)^4∣a^2*b:=by
  exact ⟨-knot k a b,by rw[mul_neg];exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans bad)⟩
 have ub:=orddiv x (mul_ne_zero (pow_ne_zero 2 na) nb) 4 dvd
 rw[mult_mul _ (pow_ne_zero 2 na) nb,mult_pow _ na,aa,mul_zero,zero_add] at ub
 omega
private theorem a7 (x:F) (q:ℕ) (u:F[X]) (k:ℕ) (hk:1<=k) (hk4:k<=4):
 (X-C x)^(8*q)∣hasseDeriv k ((X-C x)^(8*q)*u):=by
 let p:=X-C x
 have h0 (i:ℕ) (hi:1<=i) (hi4:i<=4):hasseDeriv i (p^(8*q))=0:=by
  rw[show 8*q=q*8 by ring,pow_mul,show (8:ℕ)=2^3 by decide]
  exact unl 3 i (by omega) (p^q)
 rcases (show k=1\/k=2\/k=3\/k=4 by omega) with rfl|rfl|rfl|rfl
 ·rw[hasseDeriv_one,derivative_mul,show (p^(8*q)).derivative=0 from by rw[←hasseDeriv_one];exact h0 1 (by decide) (by decide),zero_mul,zero_add]
  exact dvd_mul_right _ _
 ·rw[zoq,h0 1 (by decide) (by decide),h0 2 (by decide) (by decide)]
  simp only[hasseDeriv_zero,LinearMap.id_apply,zero_mul,add_zero,zero_add]
  exact dvd_mul_right _ _
 ·rw[zos,h0 1 (by decide) (by decide),h0 2 (by decide) (by decide),h0 3 (by decide) (by decide)]
  simp only[hasseDeriv_zero,LinearMap.id_apply,zero_mul,add_zero,zero_add]
  exact dvd_mul_right _ _
 ·rw[zor,h0 1 (by decide) (by decide),h0 2 (by decide) (by decide),h0 3 (by decide) (by decide),h0 4 (by decide) (by decide)]
  simp only[hasseDeriv_zero,LinearMap.id_apply,zero_mul,add_zero,zero_add]
  exact dvd_mul_right _ _
private theorem a8 (x:F) (q:ℕ) (u:F[X]):
 (X-C x)^(8*q)∣hasseDeriv 2 ((X-C x)^(8*q+2)*u)/\
 (X-C x)^(8*q)∣hasseDeriv 4 ((X-C x)^(8*q+2)*u):=by
 let p:=X-C x
 have eq:p^(8*q+2)*u=p^(8*q)*(p^2*u):=by rw[pow_add];ring
 rw[eq]
 exact ⟨a7 x q (p^2*u) 2 (by decide) (by decide),a7 x q (p^2*u) 4 (by decide) (by decide)⟩
theorem kPr (x:F) {A G:F[X]} (an:A≠0) (gn:G≠0) (h:(A*G).derivative=0)
 (k:F[X]) (hn:knot k A G≠0) (ak:mult x A<=mult x G) (m8:(mult x G-mult x A)%8=0):
 2*mult x A+mult x G<=mult x (knot k A G):=by
 let n:=A.rootMultiplicity x
 obtain ⟨a,g,ha,hg,he⟩:=shrink x h k (r:=n) le_rfl (by change mult x A<=_;omega)
 have ng:g≠0:=by intro z;apply gn;rw[hg,z,mul_zero]
 have vg:=congrArg (mult x) hg
 rw[mult_mul _ (pow_ne_zero n (X_sub_C_ne_zero _)) ng] at vg
 have nz:knot k a g≠0:=by intro hz;apply hn;rw[he,hz,mul_zero]
 rw[he,mult_mul _ (pow_ne_zero _ (X_sub_C_ne_zero _)) nz]
 let r:=g.rootMultiplicity x
 have al:∃q:ℕ,r=8*q:=⟨r/8,by simp only[mult,rootMultiplicity_X_sub_C_pow] at vg ak m8;unfold n r at *;omega⟩
 obtain ⟨q,hq⟩:=al
 obtain ⟨u,hu⟩:=pow_rootMultiplicity_dvd g x
 have hu':g=(X-C x)^(8*q)*u:=by rw[←hq];exact hu
 have g0:(X-C x)^(8*q)∣g:=⟨u,hu'⟩
 have g2:(X-C x)^(8*q)∣hasseDeriv 2 g:=by rw[hu'];exact a7 x q u 2 (by decide) (by decide)
 have g4:(X-C x)^(8*q)∣hasseDeriv 4 g:=by rw[hu'];exact a7 x q u 4 (by decide) (by decide)
 have vk:(X-C x)^(8*q)∣knot k a g:=by
  unfold knot hasseD
  exact dvd_add (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left g0 _) (dvd_mul_of_dvd_right g4 _)) _)
   (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left g0 _) (dvd_mul_of_dvd_right g2 _)) _)
 have ov:=orddiv x nz (8*q) vk
 simp only[mult,rootMultiplicity_X_sub_C_pow,Nat.cast_mul,Nat.cast_ofNat] at vg ov ⊢
 unfold n at vg ⊢;unfold r at hq;omega
theorem kPs (x:F) {A G:F[X]} (an:A≠0) (gn:G≠0) (h:(A*G).derivative=0)
 (k:F[X]) (hn:knot k A G≠0) (ak:mult x A<=mult x G) (m8:(mult x G-mult x A)%8=2):
 2*mult x A+mult x G-2<=mult x (knot k A G):=by
 let n:=A.rootMultiplicity x
 obtain ⟨a,g,ha,hg,he⟩:=shrink x h k (r:=n) le_rfl (by change mult x A<=_;omega)
 have ng:g≠0:=by intro z;apply gn;rw[hg,z,mul_zero]
 have vg:=congrArg (mult x) hg
 rw[mult_mul _ (pow_ne_zero n (X_sub_C_ne_zero _)) ng] at vg
 have nz:knot k a g≠0:=by intro hz;apply hn;rw[he,hz,mul_zero]
 rw[he,mult_mul _ (pow_ne_zero _ (X_sub_C_ne_zero _)) nz]
 let r:=g.rootMultiplicity x
 have al:∃q:ℕ,r=8*q+2:=⟨r/8,by simp only[mult,rootMultiplicity_X_sub_C_pow] at vg ak m8;unfold n r at *;omega⟩
 obtain ⟨q,hq⟩:=al
 obtain ⟨u,hu⟩:=pow_rootMultiplicity_dvd g x
 have hu':g=(X-C x)^(8*q+2)*u:=by rw[←hq];exact hu
 have g0:(X-C x)^(8*q)∣g:=(pow_dvd_pow _ (by omega:8*q<=8*q+2)).trans ⟨u,hu'⟩
 obtain ⟨g2,g4⟩:=a8 x q u
 rw[←hu'] at g2 g4
 have vk:(X-C x)^(8*q)∣knot k a g:=by
  unfold knot hasseD
  exact dvd_add (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left g0 _) (dvd_mul_of_dvd_right g4 _)) _)
   (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left g0 _) (dvd_mul_of_dvd_right g2 _)) _)
 have ov:=orddiv x nz (8*q) vk
 simp only[mult,rootMultiplicity_X_sub_C_pow,Nat.cast_mul,Nat.cast_ofNat] at vg ov ⊢
 unfold n at vg ⊢;unfold r at hq;omega
theorem kPA (x:F) {A G:F[X]} (an:A≠0) (gn:G≠0) (h:(A*G).derivative=0)
 (k:F[X]) (hn:knot k A G≠0) (al:mult x G<mult x A) (m8:(mult x A-mult x G)%8=0):
 2*mult x A+mult x G<=mult x (knot k A G):=by
 let n:=G.rootMultiplicity x
 obtain ⟨a,g,ha,hg,he⟩:=shrink x h k (r:=n) (by change mult x G<=_;omega) le_rfl
 have na:a≠0:=by intro z;apply an;rw[ha,z,mul_zero]
 have va:=congrArg (mult x) ha
 rw[mult_mul _ (pow_ne_zero n (X_sub_C_ne_zero _)) na] at va
 have nz:knot k a g≠0:=by intro hz;apply hn;rw[he,hz,mul_zero]
 rw[he,mult_mul _ (pow_ne_zero _ (X_sub_C_ne_zero _)) nz]
 let r:=a.rootMultiplicity x
 have ak:∃q:ℕ,r=8*q:=⟨r/8,by simp only[mult,rootMultiplicity_X_sub_C_pow] at va al m8;unfold n r at *;omega⟩
 obtain ⟨q,hq⟩:=ak
 obtain ⟨u,hu⟩:=pow_rootMultiplicity_dvd a x
 have hu':a=(X-C x)^(8*q)*u:=by rw[←hq];exact hu
 have a0:(X-C x)^(8*q)∣a:=⟨u,hu'⟩
 have a2:(X-C x)^(8*q)∣hasseDeriv 2 a:=by rw[hu'];exact a7 x q u 2 (by decide) (by decide)
 have a4:(X-C x)^(8*q)∣hasseDeriv 4 a:=by rw[hu'];exact a7 x q u 4 (by decide) (by decide)
 have d2:(X-C x)^(8*q)∣hasseD 2 a g:=by unfold hasseD;exact dvd_add (dvd_mul_of_dvd_right a2 _) (dvd_mul_of_dvd_left a0 _)
 have d4:(X-C x)^(8*q)∣hasseD 4 a g:=by unfold hasseD;exact dvd_add (dvd_mul_of_dvd_right a4 _) (dvd_mul_of_dvd_left a0 _)
 have vk:(X-C x)^(2*(8*q))∣knot k a g:=by
  rw[show 2*(8*q)=8*q+8*q by ring,pow_add]
  unfold knot
  exact dvd_add (mul_dvd_mul a0 d4) (mul_dvd_mul (dvd_add a2 (dvd_mul_of_dvd_right a0 _)) d2)
 have ov:=orddiv x nz (2*(8*q)) vk
 simp only[mult,rootMultiplicity_X_sub_C_pow,Nat.cast_mul,Nat.cast_ofNat] at va ov ⊢
 unfold n at va ⊢;unfold r at hq;omega
end Jet73
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
open Polynomial ubl ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 3700000
set_option maxRecDepth 4800
namespace Jet73
variable {F:Type*} [Field F] [CharP F 2]
local notation (priority:=high) "X" => Polynomial.X
theorem flat_prod {A B:F[X]} (P:F[X]) (h:hasseD 1 A B=0):
 (A*(B*P^2)).derivative=0:=by
 rw[←mul_assoc,derivative_mul,sq,derivative_mul,mul_comm A.derivative]
 rw[hasseD,hasseDeriv_one] at h
 rw[h];ring
theorem w_order (x:F) (A B:F[X]) (n:ℕ) (hn:hasseD n A B≠0):
 mult x A+mult x B-(n:ℤ)<=mult x (hasseD n A B):=by
 let a:=A.rootMultiplicity x
 let b:=B.rootMultiplicity x
 let p:=X-C x
 have piece (RR TT:F[X]) :
  p^(TT.rootMultiplicity x+(RR.rootMultiplicity x-n))∣TT*hasseDeriv n RR:=by
  rw[pow_add]
  refine mul_dvd_mul (pow_rootMultiplicity_dvd _ _) ?_
  obtain ⟨u,h⟩:=pow_rootMultiplicity_dvd RR x
  have eq:=congrArg (hasseDeriv n) h
  rw[eq]
  exact u0x x u (RR.rootMultiplicity x) n
 have k:p^(a+b-n)∣hasseD n A B:=by
  unfold hasseD
  apply dvd_add
  ·exact (pow_dvd_pow _ (by unfold a b;omega)).trans (piece A B)
  ·exact (pow_dvd_pow _ (by unfold a b;omega)).trans (piece B A)
 have:=orddiv x hn (a+b-n) k
 unfold a b at this;unfold mult at *;omega
private theorem aj (p a b:F[X]) (pn:p≠0) (flat:hasseD 1 (p*a) (p*b)=0):
 hasseD 2 (p*a) (p*b)=p^2*hasseD 2 a b:=by
 have d:((p*a)*(p*b)).derivative=0:=by
  rw[derivative_mul,mul_comm (derivative (p*a))]
  simpa only[hasseD,hasseDeriv_one] using flat
 rw[show p*a*(p*b)=p^2*(a*b) by ring,derivative_mul,sq,zero_mul,zero_add] at d
 have dh:=(mul_eq_zero.mp d).resolve_left (pow_ne_zero 2 pn)
 rw[derivative_mul] at dh
 unfold hasseD
 rw[zoq,zoq,hasseDeriv_zero,LinearMap.id_apply,LinearMap.id_apply,LinearMap.id_apply,hasseDeriv_one]
 linear_combination (p*p.derivative)*dh+(p*a*b*hasseDeriv 2 p)*CharTwo.two_eq_zero (R:=F[X])
private theorem a9 (x:F) {A B:F[X]} (flat:hasseD 1 A B=0) (hn:hasseD 2 A B≠0)
 (le:mult x A<=mult x B) (m4:(mult x A-mult x B)%4=0):
 mult x A+mult x B<=mult x (hasseD 2 A B):=by
 let n:=A.rootMultiplicity x
 let r:=(B.rootMultiplicity x-n)/4
 have h:mult x B=(n:ℤ)+4*r:=by unfold mult at *;unfold r n;omega
 obtain ⟨a,ha⟩:=divord x (A:=A) n le_rfl
 obtain ⟨b,hb⟩:=divord x (A:=B) (n+r*4) (by omega)
 rw[pow_add,pow_mul,mul_assoc] at hb
 have dv:(X-C x)^(2*n+r*4)∣hasseD 2 A B:=by
  rw[ha,hb] at flat ⊢
  rw[aj _ _ _ (pow_ne_zero _ (X_sub_C_ne_zero x)) flat,pow_add,
   show 2*n=n*2 by omega,pow_mul,pow_mul]
  apply mul_dvd_mul (dvd_refl _)
  let u:=(X-C x)^r
  have z1:hasseDeriv 1 (u^4)=0:=unl 2 1 (by decide) u
  have z2:hasseDeriv 2 (u^4)=0:=unl 2 2 (by decide) u
  change u^4∣hasseD 2 a (u^4*b)
  unfold hasseD
  rw[zoq,z1,z2,zero_mul,zero_mul,add_zero,add_zero,hasseDeriv_zero,LinearMap.id_apply]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
 have bound:=orddiv x hn (2*n+r*4) dv
 change (n:ℤ)+mult x B<=_
 omega
theorem kPE (x:F) {A B:F[X]} (_an:A≠0) (_bn:B≠0)
 (flat:hasseD 1 A B=0) (hn:hasseD 2 A B≠0)
 (m4:(mult x A-mult x B)%4=0):
 mult x A+mult x B<=mult x (hasseD 2 A B):=by
 obtain le|le:=le_total (mult x A) (mult x B)
 ·exact a9 x flat hn le m4
 have rev (n:ℕ):hasseD n A B=hasseD n B A:=by unfold hasseD;rw[add_comm]
 rw[rev] at flat hn ⊢
 rw[add_comm]
 exact a9 x flat hn le (by omega)
theorem w_zero (x:F) {A B:F[X]} (an:A≠0) (bn:B≠0)
 (h:hasseD 2 A B=0) (va:mult x A=2) (vb:mult x B=0):False:=by
 have hu:B.eval x≠0:=by
  intro hz
  exact bn (rootMultiplicity_eq_zero_iff.mp (show B.rootMultiplicity x=0 by unfold mult at vb;omega) hz)
 have u:A.rootMultiplicity x=2:=by unfold mult at va;omega
 have j:=u7w x A B an hu 1 (by rw[u];decide) h
 rw[u] at j;contradiction
end Jet73
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
open Polynomial ubl ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
set_option maxHeartbeats 3700000
set_option maxRecDepth 4800
namespace Jet73
variable {F:Type*} [Field F] [CharP F 2]
local notation (priority:=high) "X" => Polynomial.X
attribute [local irreducible] Ndom
omit [CharP F 2] in
theorem kPD (i:BinaryIRSProfile.Field →+* F) (R:BinaryIRSProfile.Field[X])
 (h:YSi R/\R.coeff 1≠0):
 (∀n,(R.map i).coeff n≠0-> ∃r:ℕ,n=2^r)/\(R.map i).coeff 1≠0:=by
 constructor
 ·intro n hn
  exact h.1 n (by intro z;apply hn;rw[coeff_map,z,map_zero])
 ·rw[coeff_map];exact (map_ne_zero_iff i i.injective).mpr h.2
end Jet73
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end ProofsFourthDivided73
