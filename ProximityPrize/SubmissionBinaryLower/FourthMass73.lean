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

def uADE (n a e A B : ℤ) : Prop :=
  (4*A≠n+4*B → a+e=min (4*A) (n+4*B)) ∧ min (4*A) (n+4*B)≤a+e
theorem clip73  (p:Site d h e n l u a r A B y s)
 (tr:u3k B u e n a v)
 :
 5*(d+2*u)+2*v≤4*A+4 ∧ (e=0 → 5*(d+2*u)≤4*A+2*n):=by
 obtain ⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,pole,out,odd,ev,op,sn,mk⟩:=p
 by_cases dd:0<d
 ·have c:=co dd
  specialize pole dd
  specialize odd dd
  specialize ev dd
  have rr:0<u → r=0:=fun h=>off h dd
  clear co off out
  rcases (show n=0∨n=1 by omega) with rfl|rfl <;>
   rcases (show r=0∨r=1 by omega) with rfl|rfl <;>
   rcases tr with hv|⟨hv,he,hn,hn',ha⟩<;>omega
 ·have de:d=0:=by omega
  by_cases uu:u=1
  ·have ht:=out uu de
   rcases tr with hv|⟨hv,he,hn,hn',ha⟩<;>omega
  rcases tr with hv|⟨hv,he,hn,hn',ha⟩<;>omega
theorem dom73  (p:Site d h e n l u a r A B y s)
 :
 d+2*u≤A:=by
 obtain ⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,pole,out,odd,ev,op,sn,mk⟩:=p
 by_cases dd:0<d
 ·have c:=co dd
  specialize pole dd
  specialize odd dd
  specialize ev dd
  have rr:0<u → r=0:=fun h=>off h dd
  clear co off out
  rcases (show n=0∨n=1 by omega) with rfl|rfl <;>
   rcases (show r=0∨r=1 by omega) with rfl|rfl <;>
   omega
 ·have de:d=0:=by omega
  by_cases uu:u=1
  ·have ht:=out uu de
   omega
  omega
theorem rem73  (p:Site d h e n l u a r A B y s)
 (tr:u3k B u e n a v)
 :
 5*(d+2*u)+12*v≤4*A+4*e+2*s+2*l:=by
 obtain ⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,pole,out,odd,ev,op,sn,mk⟩:=p
 by_cases dd:0<d
 ·have c:=co dd
  specialize pole dd
  specialize odd dd
  specialize ev dd
  have rr:0<u → r=0:=fun h=>off h dd
  clear co off out
  rcases (show n=0∨n=1 by omega) with rfl|rfl <;>
   rcases (show r=0∨r=1 by omega) with rfl|rfl <;>
   rcases tr with hv|⟨hv,he,hn,hn',ha⟩<;>omega
 ·have de:d=0:=by omega
  by_cases uu:u=1
  ·have ht:=out uu de
   rcases tr with hv|⟨hv,he,hn,hn',ha⟩<;>omega
  rcases tr with hv|⟨hv,he,hn,hn',ha⟩<;>omega
theorem adv73 (p:Site d h e n l u a r A B y s)
 (tr:u3k B u e n a v)
 (pc:uADE n a e A B) (pair:(A+B)%2=0)
:
 9*(d+2*u)+16*v≤8*A+4*e+2*s+2*l:=by
 obtain ⟨pc,pp⟩:=pc
 have ⟨hp,hq⟩:=p.clip73 tr
 have dc:=p.dom73
 have hc:=p.rem73 tr
 obtain ⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,pole,out,odd,ev,op,sn,mk⟩:=p
 have ou:2*a≤e+2+3*n:=by omega
 have ab:(A+2≤B∧a+e=4*A) ∨ (A=B∧4*A≤a+e) ∨ (B+2≤A∧a+e=n+4*B):=by
  clear * - nd pc pp pair
  omega
 clear pc pp co off out odd ev pole df eq hk rp op dis
 have n0:0≤d+2*u:=by omega
 have evd:(d+2*u)%2=0:=by omega
 clear d0 d2
 rcases ab with ⟨ab,q⟩|⟨ab,q⟩|⟨ab,q⟩ <;>
  rcases tr with hv|⟨hv,he,hn,hn',hv'⟩ <;>
   omega
theorem uD1z  (p:Site d h e n l u a r A B y s)
 (tr:u3k B u e n a v)
 (pc:uADE n a e A B) (pair:(A+B)%2=0)
 (ne:A=2 → B≠0):
 12*(d+2*u)+24*v≤10*A+8*e+2*s+2*l:=by
 obtain ⟨pc,pp⟩:=pc
 have ⟨hp,hq⟩:=p.clip73 tr
 have dc:=p.dom73
 have hc:=p.rem73 tr
 have ha:=p.adv73 tr ⟨pc,pp⟩ pair
 obtain ⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,pole,out,odd,ev,op,sn,mk⟩:=p
 have ou:2*a≤e+2+3*n:=by omega
 have ab:(A+2≤B∧a+e=4*A) ∨ (A=B∧4*A≤a+e) ∨ (B+2≤A∧a+e=n+4*B):=by
  clear * - nd pc pp pair
  omega
 clear pc pp co off out odd ev pole df eq hk rp op dis
 have n0:0≤d+2*u:=by omega
 have evd:(d+2*u)%2=0:=by omega
 clear d0 d2
 rcases ab with ⟨ab,q⟩|⟨ab,q⟩|⟨ab,q⟩ <;>
  rcases tr with hv|⟨hv,he,hn,hn',hv'⟩ <;>
   omega
theorem pole74 (p:Site d h e n l u a r A B y s) :
 3*(d+2*u)+2*l+2*a-2≤4*A ∧
 (d+2*u≤2*u ∨ 7*(d+2*u)+2*l≤4*A+6+10*u ∨ 5*(d+2*u)+e+3*n≤4*A+a+2*l+4+4*u):=by
 obtain ⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,pole,out,odd,ev,op,sn,mk⟩:=p
 refine ⟨by omega,?_⟩
 by_cases dd:0<d
 ·have c:=co dd
  specialize pole dd
  have rr:0<u → r=0:=fun h=>off h dd
  by_cases ha:a<2*(d-r)
  ·have py:=pole ha
   right;right;omega
  ·right;left;omega
 ·left;omega
theorem uCRw  (p:Site d h e n l u a r A B y s)
 (tr:u3k B u e n a v)
 (pc:uADE n a e A B) (pair:(A+B)%2=0)
 (ne:A≠B+2*(a+e)+2)
 (ne4:B+2*(a+e)≠A+4) (ne6:B+2*(a+e)≠A+6):
 12*(d+2*u)+18*v≤10*A+4*e+4*s+4*l:=by
 obtain ⟨pc,pp⟩:=pc
 have ⟨hp,hq⟩:=p.clip73 tr
 have dc:=p.dom73
 have hc:=p.rem73 tr
 have ha:=p.adv73 tr ⟨pc,pp⟩ pair
 have hpl:=p.pole74.1
 obtain ⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,pole,out,odd,ev,op,sn,mk⟩:=p
 have ou:2*a≤e+2+3*n:=by omega
 have ab:(A+2≤B∧a+e=4*A) ∨ (A=B∧4*A≤a+e) ∨ (B+2≤A∧a+e=n+4*B):=by
  clear * - nd pc pp pair
  omega
 clear pc pp co off out odd ev pole df eq hk rp op
 have n0:0≤d+2*u:=by omega
 have evd:(d+2*u)%2=0:=by omega
 clear d0 d2
 have hmark:n=0 ∨ 1≤l ∨ a=0 ∨ 1≤s:=by
  rcases (show n=0 ∨ n=1 by omega) with hn0|hn1
  ·exact .inl hn0
  ·rcases (show l=0 ∨ 1≤l by omega) with hl0|hl1
   ·rcases (show a=0 ∨ 1≤a by omega) with ha0|ha1
    ·exact .inr (.inr (.inl ha0))
    ·exact .inr (.inr (.inr (mk hn1 hl0 ha1)))
   ·exact .inr (.inl hl1)
 clear mk
 by_cases hA:18≤A
 ·rcases ab with ⟨ab,q⟩|⟨ab,q⟩|⟨ab,q⟩ <;>
   rcases tr with hv|⟨hv,he,hn,hn',hv'⟩ <;>
   rcases hmark with hmk|hmk|hmk|hmk <;>
   linarith
 ·have hAl:A≤17:=by omega
  clear hA
  rcases ab with ⟨ab,q⟩|⟨ab,q⟩|⟨ab,q⟩ <;>
   rcases tr with hv|⟨hv,he,hn,hn',hv'⟩ <;>
   rcases hmark with hmk|hmk|hmk|hmk <;>
   (interval_cases A <;> omega)
theorem first75 {w:ℤ} (p:Site d h e n l u a r A B y s)
 (tr:u3k B u e n a v) (pc:uADE n a e A B) (wn:0≤w) (lo:A+B-1≤w):
 2*(d+2*u)+5*v≤e+s+l+3*w:=by
 have dd:=p.dom73
 have rr:=p.rem73 tr
 have nd:=p.node
 have ev:=p.d2
 have l0:=p.low
 have e0:=p.e0
 have s0:=p.s0
 have b0:=p.B0
 have ou:=p.off
 have dis:=p.disj
 have hh:=p.first w wn lo
 have clip:=(p.clip73 tr).2
 clear p
 rcases tr with hv|⟨hv,he,hn,hn',hv'⟩
 ·by_cases hz:e=0
  ·specialize clip hz;omega
  omega
 ·obtain ⟨pc,pp⟩:=pc
  have ap:1≤A:=by by_contra! ab; specialize pc (by omega);omega
  omega
theorem knot75  (p:Site d h e n l u a r A B y s)
 (tr:u3k B u e n a v)
 (pc:uADE n a e A B) (pair:(A+B)%2=0)
 (ne:A≠B+2*(a+e)+2)
 (ne4:B+2*(a+e)≠A+4) (ne6:B+2*(a+e)≠A+6):
 12*(d+2*u)+20*v≤10*A+4*e+4*s+6*l:=by
 have old:=p.uCRw tr pc pair ne ne4 ne6
 have pos:=p.low
 rcases (show v=0 ∨ v=1 by rcases tr with h|h<;>omega) with h0 | h1
 ·omega
 clear old pos
 obtain ⟨pc,pp⟩:=pc
 have ⟨hp,hq⟩:=p.clip73 tr
 have dc:=p.dom73
 have hc:=p.rem73 tr
 have ha:=p.adv73 tr ⟨pc,pp⟩ pair
 obtain ⟨hpl,hpl2⟩:=p.pole74
 obtain ⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,pole,out,odd,ev,op,sn,mk⟩:=p
 have ou:2*a≤e+2+3*n:=by omega
 have ab:(A+2≤B∧a+e=4*A) ∨ (A=B∧4*A≤a+e) ∨ (B+2≤A∧a+e=n+4*B):=by
  clear * - nd pc pp pair
  omega
 clear pc pp co off out odd ev pole df eq hk rp op
 have n0:0≤d+2*u:=by omega
 have evd:(d+2*u)%2=0:=by omega
 clear d0 d2
 have hmark:n=0 ∨ 1≤l ∨ a=0 ∨ 1≤s:=by
  rcases (show n=0 ∨ n=1 by omega) with hn0|hn1
  ·exact .inl hn0
  ·rcases (show l=0 ∨ 1≤l by omega) with hl0|hl1
   ·rcases (show a=0 ∨ 1≤a by omega) with ha0|ha1
    ·exact .inr (.inr (.inl ha0))
    ·exact .inr (.inr (.inr (mk hn1 hl0 ha1)))
   ·exact .inr (.inl hl1)
 clear mk
 obtain ⟨hv,he,hn,hn',hv'⟩:= tr.resolve_left (by omega)
 by_cases hA:22≤A
 ·rcases ab with ⟨ab,q⟩|⟨ab,q⟩|⟨ab,q⟩ <;>
   rcases hmark with hmk|hmk|hmk|hmk <;>
   linarith
 ·have hAl:A≤21:=by omega
  clear hA
  rcases ab with ⟨ab,q⟩|⟨ab,q⟩|⟨ab,q⟩ <;>
   rcases hmark with hmk|hmk|hmk|hmk <;>
   (interval_cases A <;> first | omega | rcases hpl2 with h|h|h <;> omega)
set_option maxHeartbeats 24000000 in
theorem off76 (p:Site d h e n l u a r A B y s)
 (tr:u3k B u e n a v)
 (pc:uADE n a e A B) (pair:(A+B)%2=0)
 (extra:v=1 → 2*a+2*u≤e)
 (ne:A≠B+2*(a+e)+2) (ne4:B+2*(a+e)≠A+4) (ne6:B+2*(a+e)≠A+6)
 (n4:A≠B+2*(a+e)+4) (n12:A≠B+2*(a+e)+12):
 20*(d+2*u)+33*v≤16*A+6*e+7*s+(h+l):=by
 have aid:u=0 ∨ a≠1 ∨ d+2*u≤2:=by
  by_cases hh:0<u ∧ 0<d
  ·exact .inr (.inl (p.even hh.2 (p.offR hh.1 hh.2)))
  have:=p.node;have:=p.disj;have:=p.off;have:=p.low;omega
 obtain ⟨pc,pp⟩:=pc
 have ⟨hp,hq⟩:=p.clip73 tr
 have dc:=p.dom73
 have hc:=p.rem73 tr
 have ha:=p.adv73 tr ⟨pc,pp⟩ pair
 obtain ⟨hpl1,hpl2⟩:=p.pole74
 obtain ⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,pole,out,odd,ev,op,sn,mk⟩:=p
 have ou:2*a≤e+2+3*n:=by omega
 have ab:(A+2≤B∧a+e=4*A) ∨ (A=B∧4*A≤a+e) ∨ (B+2≤A∧a+e=n+4*B):=by
  clear * - nd pc pp pair
  omega
 have rare:d+2*u=2 → n=1 → a=0 → A=2 → e≤1 → 2≤h:=by
  intro j n1 a0 A2 e1
  by_cases dd:0<d
  ·have r0:r=0:=by have:=co dd;have:=odd dd;omega
   have:=pole dd (by omega)
   omega
  have:=out (by omega) (by omega) a0
  omega
 clear pc pp co off out odd ev pole df eq rp
 have n0:0≤d+2*u:=by omega
 have evd:(d+2*u)%2=0:=by omega
 clear d0 d2
 have hmark:n=0 ∨ 1≤l ∨ a=0 ∨ 1≤s:=by
  rcases (show n=0 ∨ n=1 by omega) with hn0|hn1
  ·exact .inl hn0
  ·rcases (show l=0 ∨ 1≤l by omega) with hl0|hl1
   ·rcases (show a=0 ∨ 1≤a by omega) with ha0|ha1
    ·exact .inr (.inr (.inl ha0))
    ·exact .inr (.inr (.inr (mk hn1 hl0 ha1)))
   ·exact .inr (.inl hl1)
 clear mk
 by_contra! bad
 rcases tr with hv|⟨hv,he,hn,hn',hv'⟩
 ·have heq:1≤e ∨ 5*(d+2*u)≤4*A+2*n:=by
   rcases (show e=0 ∨ 1≤e by omega) with he0|he1
   ·exact .inr (hq he0)
   ·exact .inl he1
  clear * - hv bad evd hk e0 nd l0 u0 ap Bn op sn hmark ab pair ne n12 hp heq rare An n0
  have ee:e≤2:=by clear * - hv hp sn hk n0 bad;omega
  grind -ring
 ·specialize extra hv
  have hm:1≤l ∨ 1≤s:=by clear * - hmark hn' hv' hn;omega
  clear * - hv he hn hn' hv' extra bad evd hk hm pair n4 ne6 aid hpl2 sn l0 dc u0 ab dis hp n0
  have ee:e≤6:=by clear * - hv hp sn hk n0 bad;omega
  grind -ring
set_option maxHeartbeats 22000000 in
theorem wk74 {w z:ℤ} (p:Site d h e n l u a r A B y s)
 (tr:u3k B u e n a v)
 (pc:uADE n a e A B) (pair:(A+B)%2=0)
 (wn:0≤w) (wlow:A+B-2≤w) (w4:(A-B)%4=0 → A+B≤w)
 (zn:0≤z) (zle:A≤B+2*(a+e) → 3*A≤z) (zsym:2*A+B+2*(a+e)-4≤z):
 34*(d+2*u)+104*v≤8*e+17*s+14*l+17*w+7*z+9*(h+l):=by
 obtain ⟨pc,pp⟩:=pc
 have ⟨hp,hq⟩:=p.clip73 tr
 have dc:=p.dom73
 have hc:=p.rem73 tr
 have ha:=p.adv73 tr ⟨pc,pp⟩ pair
 obtain ⟨hpl1,hpl2⟩:=p.pole74
 obtain ⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,pole,out,odd,ev,op,sn,mk⟩:=p
 have ou:2*a≤e+2+3*n:=by omega
 have ab:(A+2≤B∧a+e=4*A) ∨ (A=B∧4*A≤a+e) ∨ (B+2≤A∧a+e=n+4*B):=by
  clear * - nd pc pp pair
  omega
 have rare:d+2*u=2 → n=1 → a=0 → A=2 → e≤1 → 2≤h:=by
  intro j n1 a0 A2 e1
  by_cases dd:0<d
  ·have r0:r=0:=by have:=co dd;have:=odd dd;omega
   have:=pole dd (by omega)
   omega
  have:=out (by omega) (by omega) a0
  omega
 clear pc pp co off out odd ev pole df eq rp
 have n0:0≤d+2*u:=by omega
 have evd:(d+2*u)%2=0:=by omega
 clear d0 d2
 have hmark:n=0 ∨ 1≤l ∨ a=0 ∨ 1≤s:=by
  rcases (show n=0 ∨ n=1 by omega) with hn0|hn1
  ·exact .inl hn0
  ·rcases (show l=0 ∨ 1≤l by omega) with hl0|hl1
   ·rcases (show a=0 ∨ 1≤a by omega) with ha0|ha1
    ·exact .inr (.inr (.inl ha0))
    ·exact .inr (.inr (.inr (mk hn1 hl0 ha1)))
   ·exact .inr (.inl hl1)
 clear mk
 by_cases hA:12≤A
 ·clear hpl2 hq w4 rare
  rcases ab with ⟨ab,q⟩|⟨ab,q⟩|⟨ab,q⟩ <;>
   rcases tr with hv|⟨hv,he,hn,hn',hv'⟩ <;>
   rcases hmark with hmk|hmk|hmk|hmk <;>
   (by_cases hg:A≤B+2*(a+e)
    ·have hz:=zle hg; clear zle; linarith
    ·clear zle; linarith)
 ·have hAl:A≤11:=by omega
  clear hA
  have heq:1≤e ∨ 5*(d+2*u)≤4*A+2*n:=by
   rcases (show e=0 ∨ 1≤e by omega) with he0|he1
   ·exact .inr (hq he0)
   ·exact .inl he1
  clear hq
  rcases ab with ⟨ab,q⟩|⟨ab,q⟩|⟨ab,q⟩ <;>
   rcases tr with hv|⟨hv,he,hn,hn',hv'⟩ <;>
   (by_cases h4:(A-B)%4=0
    ·have hw:=w4 h4; clear w4
     by_cases hg:A≤B+2*(a+e)
     ·have hz:=zle hg; clear zle
      interval_cases A <;> first | omega | (rcases hmark with hmk|hmk|hmk|hmk <;> rcases heq with he1|he0 <;> rcases hpl2 with hpl|hpl|hpl <;> omega)
     ·clear zle
      interval_cases A <;> first | omega | (rcases hmark with hmk|hmk|hmk|hmk <;> rcases heq with he1|he0 <;> rcases hpl2 with hpl|hpl|hpl <;> omega)
    ·clear w4
     by_cases hg:A≤B+2*(a+e)
     ·have hz:=zle hg; clear zle
      interval_cases A <;> first | omega | (rcases hmark with hmk|hmk|hmk|hmk <;> rcases heq with he1|he0 <;> rcases hpl2 with hpl|hpl|hpl <;> omega)
     ·clear zle
      interval_cases A <;> first | omega | (rcases hmark with hmk|hmk|hmk|hmk <;> rcases heq with he1|he0 <;> rcases hpl2 with hpl|hpl|hpl <;> omega))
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
local notation (priority := high) "X" => Polynomial.X
def Band (t l s v:ℤ):Prop:=
 s+2*v≤282503 ∧
 952193*t+1268492*l+86174*s≤312724000000+1095331*v ∧
 925483*t+1209020*l+33050*s≤294634000000+1142406*v ∧
 945591*t+1241726*l+71386*s≤307394101404+1098262*v

theorem gate {t l v D u T e A s:ℤ}
 (cap:Caps t l v D u T e)
 (top:2*T≤t+l)
 (upper:4*A+3*T≤2*D+4*(l+u)+4*t)
 (mark:Band t l s v) (hn:0≤s)
 (dom:D+2*u≤A)
 (rem:5*(D+2*u)+12*v≤4*A+4*e+2*s+2*l):
 2*e+2*s+2*l+3*(t+e)<4*(D+2*u)+10*v ∧
 10*A+8*e+2*s+2*l<12*(D+2*u)+24*v ∧
 (∀b:ℤ,2*b+T≤2*t+2*l → 16*A+6*e+7*s+b<20*(D+2*u)+33*v) ∧
 (t+e<2097152 ∧
  ∀w z b:ℤ,4*w+2097152≤4*A+t+e → 4*z+2097152≤8*A+9*(t+e) →
  2*b+T≤2*t+2*l →
  8*e+17*s+14*l+17*w+7*z+9*b<34*(D+2*u)+104*v):=by
 obtain ⟨h0,h1,h2,h3⟩:=mark
 obtain ⟨_,_,_,_,_,_,_,_,_,_⟩:=cap
 refine ⟨?_,?_,?_,?_⟩
 ·linarith
 ·linarith
 ·intro b hb; linarith
 ·refine ⟨by linarith,?_⟩
  intro w z b hw hz hb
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
local notation (priority := high) "X" => Polynomial.X
omit [CharP F 2] in
theorem mul2 (p q:F[X]):
 hasseDeriv 2 (p*q)=hasseDeriv 0 p*hasseDeriv 2 q+hasseDeriv 1 p*hasseDeriv 1 q+hasseDeriv 2 p*hasseDeriv 0 q:=by
 rw[hasseDeriv_mul,show Finset.antidiagonal 2={(0,2),(1,1),(2,0)} by decide]
 simp only [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
  Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton]
 <;> ring
omit [CharP F 2] in
theorem mul3 (p q:F[X]):
 hasseDeriv 3 (p*q)=hasseDeriv 0 p*hasseDeriv 3 q+hasseDeriv 1 p*hasseDeriv 2 q+hasseDeriv 2 p*hasseDeriv 1 q+hasseDeriv 3 p*hasseDeriv 0 q:=by
 rw[hasseDeriv_mul,show Finset.antidiagonal 3={(0,3),(1,2),(2,1),(3,0)} by decide]
 simp only [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
  Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton]
 <;> ring
omit [CharP F 2] in
theorem mul4 (p q:F[X]):
 hasseDeriv 4 (p*q)=hasseDeriv 0 p*hasseDeriv 4 q+hasseDeriv 1 p*hasseDeriv 3 q+hasseDeriv 2 p*hasseDeriv 2 q+hasseDeriv 3 p*hasseDeriv 1 q+hasseDeriv 4 p*hasseDeriv 0 q:=by
 rw[hasseDeriv_mul,show Finset.antidiagonal 4={(0,4),(1,3),(2,2),(3,1),(4,0)} by decide]
 simp only [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
  Nat.reduceEqDiff,and_false,or_self,not_false_eq_true,Finset.sum_singleton]
 <;> ring
/-- Numerator for the fourth divided derivative of G/A, adjusted for
the second divided derivative of the locator.  The scaling exponent
three is important when A and G have common zeros. -/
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
 A*hasseD 3 A G + A.derivative*hasseD 2 A G=0:=by
 have h:hasseDeriv 3 (A*G)=0:=by
  have p:=DFunLike.congr_fun (hasseDeriv_comp (R:=F) 2 1) (A*G)
  change hasseDeriv 2 (hasseDeriv 1 (A*G))=3 • hasseDeriv 3 (A*G) at p
  rw[hasseDeriv_one,flat,map_zero,show (3:ℕ)=2+1 by rfl,add_smul,one_smul,two_smul,CharTwo.add_self_eq_zero,zero_add] at p
  exact p.symm
 rw[mul3,hasseDeriv_zero,LinearMap.id_apply,LinearMap.id_apply,hasseDeriv_one] at h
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
local notation (priority := high) "X" => Polynomial.X
theorem prep {M A B P:F[X]}
 (lin:∀n,M.coeff n≠0 → ∃r:ℕ,n=2^r)
 (one:M.coeff 1≠0)
 (eq:P=A^4+M*B^4) (bn:B≠0):
 4*B.natDegree≤P.natDegree ∧
 (∀j:ℕ,2*(hasseD j A B).natDegree≤P.natDegree) ∧
 (∀j:ℕ,4*(hasseD j A B).natDegree≤4*B.natDegree+P.natDegree) ∧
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
 refine ⟨by omega,?_,?_,M.coeff 2/M.coeff 1,?_⟩
 ·intro j
  have hp:A^4=M*B^4+P:=by
   rw[eq,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
  have h:=uAg8 M A B P 0 j lin hp
  norm_num at h;omega
 ·intro j
  have hp:A^4=M*B^4+P:=by
   rw[eq,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
  have h:=uAg8 M A B P 0 j lin hp
  norm_num at h;omega
 ·have p2:hasseDeriv 2 P=C (M.coeff 2)*B^4:=by
   rw[eq,map_add,mul2,z2,z1,z2,hasseDeriv_zero,LinearMap.id_apply,
    u7Q M lin 2 (by decide),LinearMap.id_apply]
   ring
  rw[p2,dp,← mul_assoc,← map_mul,div_mul_cancel₀ _ one]

theorem uCBx (c:F) (A B P:F[X]) (hp:hasseDeriv 2 P=C c*P.derivative):
 knot (C c^2) A (B*P^2)=
 A*hasseD 4 A B*P^2 + hasseDeriv 2 A*hasseD 2 A B*P^2 +
 A*hasseD 2 A B*P.derivative^2 + (C c^2)*A*hasseD 2 A B*P^2:=by
 have p2:hasseDeriv 2 (P^2)=P.derivative^2:=by
  simpa only [hasseDeriv_one] using uw0 1 P
 have p4:hasseDeriv 4 (P^2)=C c^2*P.derivative^2:=by
  rw[show 4=2*2 by decide,uw0,hp,mul_pow]
 unfold knot hasseD
 rw[mul4 B (P^2),mul2 B (P^2),p4,p2,
  uAFm 1 P,uAFm 0 P,hasseDeriv_zero]
 simp only [LinearMap.id_apply]
 linear_combination (A^2*B*C c^2*P.derivative^2)*CharTwo.two_eq_zero (R:=F[X])

theorem uBkv (c:F) (A B P:F[X]) (hp:hasseDeriv 2 P=C c*P.derivative)
 (ds:∀j:ℕ,4*(hasseD j A B).natDegree≤4*B.natDegree+P.natDegree):
 4*(knot (C c^2) A (B*P^2)).natDegree≤4*A.natDegree+4*B.natDegree+9*P.natDegree:=by
 rw[uCBx c A B P hp]
 have m (p q:F[X]) (j:ℕ) (u:p.natDegree≤A.natDegree) (v:q.natDegree≤P.natDegree):
   4*(p*hasseD j A B*q^2).natDegree≤4*A.natDegree+4*B.natDegree+9*P.natDegree:=by
  have h:=natDegree_mul_le (p:=p*hasseD j A B) (q:=q^2)
  rw[natDegree_pow] at h
  have:=natDegree_mul_le (p:=p) (q:=hasseD j A B)
  specialize ds j;omega
 have w (p q:F[X]) (u:4*p.natDegree≤4*A.natDegree+4*B.natDegree+9*P.natDegree)
  (v:4*q.natDegree≤4*A.natDegree+4*B.natDegree+9*P.natDegree):
  4*(p+q).natDegree≤4*A.natDegree+4*B.natDegree+9*P.natDegree:=by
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
local notation (priority := high) "X" => Polynomial.X
omit [CharP F 2] in
theorem divord (x:F) {A:F[X]} (n:ℕ) (h:(n:ℤ)≤mult x A):
 (X-C x)^n∣A:=by
 exact (pow_dvd_pow _ (show n≤A.rootMultiplicity x by unfold mult at h;omega)).trans
  (pow_rootMultiplicity_dvd _ _)

omit [CharP F 2] in
theorem orddiv (x:F) {A:F[X]} (an:A≠0) (n:ℕ) (h:(X-C x)^n∣A):
 (n:ℤ)≤mult x A:=by
 obtain ⟨u,rfl⟩:=h
 have un:=right_ne_zero_of_mul an
 rw[mult_mul _ (pow_ne_zero n (X_sub_C_ne_zero _)) un]
 simp only[mult,rootMultiplicity_X_sub_C_pow];omega

omit [CharP F 2] in
theorem hdiv (x:F) (A:F[X]) (n k:ℕ) (h:(n:ℤ)+k≤mult x A):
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
 (da:(r:ℤ)≤mult x A) (dg:(r:ℤ)≤mult x G):
 ∃a g:F[X], A=(X-C x)^r*a ∧ G=(X-C x)^r*g ∧
    knot k A G=(X-C x)^(3*r)*knot k a g:=by
 obtain ⟨a,h1⟩:=divord x r da
 obtain ⟨g,h2⟩:=divord x r dg
 refine ⟨a,g,h1,h2,?_⟩
 rw[h1,h2]
 apply scale_pow
 rw[show A*G=((X-C x)^r)^2*(a*g) by rw[h1,h2];ring,derivative_mul,sq,zero_mul,zero_add] at h
 exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 (pow_ne_zero r (X_sub_C_ne_zero x)))
private theorem push8 (x:F) (a g k:F[X]):
 knot k ((X-C x)^8*a) g=(X-C x)^16*knot k a g:=by
 have u1:hasseDeriv 1 ((X-C x)^8)=0:=unl 3 1 (by decide) _
 have u2:hasseDeriv 2 ((X-C x)^8)=0:=unl 3 2 (by decide) _
 have u3:hasseDeriv 3 ((X-C x)^8)=0:=unl 3 3 (by decide) _
 have u4:hasseDeriv 4 ((X-C x)^8)=0:=unl 3 4 (by decide) _
 unfold knot hasseD
 rw[mul4,mul2,u1,u2,u3,u4,hasseDeriv_zero,LinearMap.id_apply,LinearMap.id_apply]
 ring

private theorem push4 (x:F) (a g k:F[X]):
 knot k ((X-C x)^4*a) g=(X-C x)^4*((X-C x)^4*knot k a g+a^2*g):=by
 have u1:hasseDeriv 1 ((X-C x)^4)=0:=unl 2 1 (by decide) _
 have u2:hasseDeriv 2 ((X-C x)^4)=0:=unl 2 2 (by decide) _
 have u3:hasseDeriv 3 ((X-C x)^4)=0:=unl 2 3 (by decide) _
 have u4:hasseDeriv 4 ((X-C x)^4)=1:=by
  have ht:=uyv 2 1 (X-C x)
  change hasseDeriv 4 ((X-C x)^4)=(hasseDeriv 1 (X-C x))^4 at ht
  rw[ht,hasseDeriv_one,derivative_X_sub_C,one_pow]
 unfold knot hasseD
 rw[mul4,mul2,u1,u2,u3,u4,hasseDeriv_zero,LinearMap.id_apply,LinearMap.id_apply]
 ring

theorem knot76 (x:F) {A G:F[X]} (an:A≠0) (gn:G≠0) (h:(A*G).derivative=0)
 (k:F[X]) (off:mult x A=mult x G+4 ∨ mult x A=mult x G+12) : knot k A G≠0:=by
 obtain ⟨a,g,ha,hg,he⟩:=shrink x h k (r:=G.rootMultiplicity x)
  (by change mult x G≤_;omega) le_rfl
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
 have deg:a.rootMultiplicity x=4 ∨ a.rootMultiplicity x=12:=by
  simp only[mult,rootMultiplicity_X_sub_C_pow] at va off;omega
 obtain ⟨b,hb⟩:=pow_rootMultiplicity_dvd a x
 have nb:b≠0:=by intro z;apply na;rw[hb,z,mul_zero]
 have un:b.eval x≠0:=by
  intro z
  have w:=orddiv x nb 1 (by rw[pow_one];exact dvd_iff_isRoot.mpr z)
  have aa:=congrArg (mult x) hb
  rw[mult_mul _ (pow_ne_zero _ (X_sub_C_ne_zero _)) nb] at aa
  simp only[mult,rootMultiplicity_X_sub_C_pow] at aa w;omega
 have four:knot k ((X-C x)^4*b) g≠0:=by
  rw[push4]
  apply mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _))
  intro zero
  have:=congrArg (eval x) zero
  simp[un,u] at this
 rw[he]
 apply mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _))
 rcases deg with dd|dd
 ·rw[dd] at hb
  rwa[hb]
 ·rw[dd,show (12:ℕ)=8+4 by decide,pow_add,mul_assoc] at hb
  rw[hb,push8]
  exact mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) four

theorem knot_ne (x:F) {A G:F[X]} (an:A≠0) (gn:G≠0) (h:(A*G).derivative=0)
 (k:F[X]) (off:mult x A=mult x G+2) : knot k A G≠0:=by
 obtain ⟨a,g,ha,hg,he⟩:=shrink x h k (r:=G.rootMultiplicity x)
  (by change mult x G≤_;omega) le_rfl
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
  rw[hb,mul2,show hasseDeriv 2 ((X-C x)^2)=(1:F[X]) by
   have u:=uw0 1 (X-C x);rw[mul_one,hasseDeriv_one,derivative_X_sub_C,one_pow] at u;exact u]
  simp[hasseDeriv_zero,hasseDeriv_one,sq]
 rw[he]
 apply mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _))
 intro heq
 have:=congrArg (eval x) heq
 simp[knot,hasseD,z,z2,un,u] at this
theorem knot_order (x:F) {A G:F[X]} (an:A≠0) (gn:G≠0) (h:(A*G).derivative=0)
 (k:F[X]) (hn:knot k A G≠0):
 3*mult x A≤mult x (knot k A G) ∨ mult x G<mult x A ∧
 2*mult x A+mult x G-4≤mult x (knot k A G):=by
 by_cases le:mult x A≤mult x G
 ·left
  obtain ⟨a,g,_,_,he⟩:=shrink x h k (r:=A.rootMultiplicity x) le_rfl le
  have r:=orddiv x hn (3*A.rootMultiplicity x) ⟨_,he⟩
  simpa only[Nat.cast_mul,Nat.cast_ofNat,mult] using r
 right;refine ⟨by omega,?_⟩
 let n:=G.rootMultiplicity x
 obtain ⟨a,g,ha,hg,he⟩:=shrink x h k (r:=n)
  (by change mult x G≤_;omega) le_rfl
 have na:a≠0:=by intro z;simp[ha,z] at an
 have va:=congrArg (mult x) ha
 rw[mult_mul _ (pow_ne_zero n (X_sub_C_ne_zero _)) na] at va
 have nz:knot k a g≠0:=by intro hz;apply hn;rw[he,hz,mul_zero]
 rw[he,mult_mul _ (pow_ne_zero _ (X_sub_C_ne_zero _)) nz]
 let r:=a.rootMultiplicity x
 let p:=X-C x
 have ax:p^r∣a:=pow_rootMultiplicity_dvd _ _
 have ax2:p^(r-2)∣hasseDeriv 2 a:=by
  obtain ⟨t,ht⟩:=ax
  rw[ht];exact u0x x t r 2
 have ax4:p^(r-4)∣hasseDeriv 4 a:=by
  obtain ⟨t,ht⟩:=ax
  rw[ht];exact u0x x t r 4
 have t2:p^(r-2)∣a:=(pow_dvd_pow _ (by omega:r-2≤r)).trans ax
 have t4:p^(r-4)∣a:=(pow_dvd_pow _ (by omega:r-4≤r)).trans ax
 have vk:p^(2*r-4)∣knot k a g:=by
  unfold knot hasseD
  apply dvd_add
  ·refine (pow_dvd_pow _ (show 2*r-4≤r+(r-4) by omega)).trans ?_
   rw[pow_add];exact mul_dvd_mul ax (dvd_add (dvd_mul_of_dvd_right ax4 _) (dvd_mul_of_dvd_left t4 _))
  ·refine (pow_dvd_pow _ (show 2*r-4≤r-2+(r-2) by omega)).trans ?_
   rw[pow_add];exact mul_dvd_mul (dvd_add ax2 (dvd_mul_of_dvd_right t2 _))
    (dvd_add (dvd_mul_of_dvd_right ax2 _) (dvd_mul_of_dvd_left t2 _))
 have ov:=orddiv x nz (2*r-4) vk
 simp only[mult,rootMultiplicity_X_sub_C_pow,Nat.cast_mul,Nat.cast_ofNat] at va ov ⊢
 unfold n at va ⊢;unfold r at ov;omega
theorem knot_sym (x:F) {A G:F[X]} (an:A≠0) (gn:G≠0) (h:(A*G).derivative=0)
 (k:F[X]) (hn:knot k A G≠0):
 2*mult x A+mult x G-4≤mult x (knot k A G):=by
 by_cases le:mult x A≤mult x G
 case neg =>
  rcases knot_order x an gn h k hn with h3 | ⟨_,hs⟩
  ·omega
  ·exact hs
 let n:=A.rootMultiplicity x
 obtain ⟨a,g,ha,hg,he⟩:=shrink x h k (r:=n) le_rfl (by change mult x A≤_;omega)
 have ng:g≠0:=by intro z;apply gn;rw[hg,z,mul_zero]
 have vg:=congrArg (mult x) hg
 rw[mult_mul _ (pow_ne_zero n (X_sub_C_ne_zero _)) ng] at vg
 have nz:knot k a g≠0:=by intro hz;apply hn;rw[he,hz,mul_zero]
 rw[he,mult_mul _ (pow_ne_zero _ (X_sub_C_ne_zero _)) nz]
 let r:=g.rootMultiplicity x
 let p:=X-C x
 have gx:p^r∣g:=pow_rootMultiplicity_dvd _ _
 have gx2:p^(r-2)∣hasseDeriv 2 g:=by
  obtain ⟨t,ht⟩:=gx;rw[ht];exact u0x x t r 2
 have gx4:p^(r-4)∣hasseDeriv 4 g:=by
  obtain ⟨t,ht⟩:=gx;rw[ht];exact u0x x t r 4
 have g2:p^(r-2)∣g:=(pow_dvd_pow _ (by omega:r-2≤r)).trans gx
 have g4:p^(r-4)∣g:=(pow_dvd_pow _ (by omega:r-4≤r)).trans gx
 have vk:p^(r-4)∣knot k a g:=by
  unfold knot hasseD
  apply dvd_add
  ·exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left g4 _) (dvd_mul_of_dvd_right gx4 _)) _
  ·exact (pow_dvd_pow _ (by omega:r-4≤r-2)).trans
    (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left g2 _) (dvd_mul_of_dvd_right gx2 _)) _)
 have ov:=orddiv x nz (r-4) vk
 simp only[mult,rootMultiplicity_X_sub_C_pow,Nat.cast_mul,Nat.cast_ofNat] at vg ov ⊢
 unfold n at vg ⊢;unfold r at ov;omega
private theorem uCRv (x:F) (a b k:F[X]):
 knot k a ((X-C x)^4*b)=(X-C x)^4*knot k a b+a^2*b:=by
 have h1:hasseDeriv 1 ((X-C x)^4)=0:=unl 2 1 (by decide) _
 have h2:hasseDeriv 2 ((X-C x)^4)=0:=unl 2 2 (by decide) _
 have h3':hasseDeriv 3 ((X-C x)^4)=0:=unl 2 3 (by decide) _
 have h4:hasseDeriv 4 ((X-C x)^4)=1:=by
  have ht:=uyv 2 1 (X-C x)
  change hasseDeriv 4 ((X-C x)^4)=(hasseDeriv 1 (X-C x))^4 at ht
  rw[ht,hasseDeriv_one,derivative_X_sub_C,one_pow]
 unfold knot hasseD
 rw[mul4,mul2,h1,h2,h3',h4,hasseDeriv_zero,LinearMap.id_apply,LinearMap.id_apply]
 ring
theorem uA2n (x:F) {A G:F[X]} (an:A≠0) (gn:G≠0) (h:(A*G).derivative=0)
 (k:F[X]) (off:mult x G=mult x A+4 ∨ mult x G=mult x A+6) : knot k A G≠0:=by
 obtain ⟨a,g,ha,hg,he⟩:=shrink x h k (r:=A.rootMultiplicity x)
  le_rfl (by change mult x A≤_;omega)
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
 have gg:4≤mult x g ∧ mult x g≤6:=by omega
 obtain ⟨b,hb⟩:=divord x (A:=g) 4 (by omega)
 have nb:b≠0:=by intro z;apply ng;rw[hb,z,mul_zero]
 have vb:=congrArg (mult x) hb
 rw[mult_mul _ (pow_ne_zero 4 (X_sub_C_ne_zero x)) nb] at vb
 have v4:mult x ((X-C x)^4)=4:=by simp only[mult,rootMultiplicity_X_sub_C_pow,Nat.cast_ofNat]
 rw[he,hb,uCRv]
 apply mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero x))
 intro bad
 have dvd:(X-C x)^4∣a^2*b:=by
  exact ⟨-knot k a b,by rw[mul_neg];exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans bad)⟩
 have ub:=orddiv x (mul_ne_zero (pow_ne_zero 2 na) nb) 4 dvd
 rw[mult_mul _ (pow_ne_zero 2 na) nb,mult_pow _ na,aa,mul_zero,zero_add] at ub
 omega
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
local notation (priority := high) "X" => Polynomial.X
theorem flat_prod {A B:F[X]} (P:F[X]) (h:hasseD 1 A B=0):
 (A*(B*P^2)).derivative=0:=by
 rw[←mul_assoc,derivative_mul,sq,derivative_mul,mul_comm A.derivative]
 rw[hasseD,hasseDeriv_one] at h
 rw[h];ring

theorem w_order (x:F) (A B:F[X]) (n:ℕ) (hn:hasseD n A B≠0):
 mult x A+mult x B-(n:ℤ)≤mult x (hasseD n A B):=by
 let a:=A.rootMultiplicity x
 let b:=B.rootMultiplicity x
 let p:=X-C x
 have piece (RR TT:F[X]) :
  p^(TT.rootMultiplicity x + (RR.rootMultiplicity x-n))∣TT*hasseDeriv n RR:=by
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


private theorem uBgV (p a b:F[X]) (pn:p≠0) (flat:hasseD 1 (p*a) (p*b)=0):
 hasseD 2 (p*a) (p*b)=p^2*hasseD 2 a b:=by
 have d:((p*a)*(p*b)).derivative=0:=by
  rw[derivative_mul,mul_comm (derivative (p*a))]
  simpa only[hasseD,hasseDeriv_one] using flat
 rw[show p*a*(p*b)=p^2*(a*b) by ring,derivative_mul,sq,zero_mul,zero_add] at d
 have dh:=(mul_eq_zero.mp d).resolve_left (pow_ne_zero 2 pn)
 rw[derivative_mul] at dh
 unfold hasseD
 rw[mul2,mul2,hasseDeriv_zero,LinearMap.id_apply,LinearMap.id_apply,LinearMap.id_apply,hasseDeriv_one]
 linear_combination (p*p.derivative)*dh + (p*a*b*hasseDeriv 2 p)*CharTwo.two_eq_zero (R:=F[X])

private theorem w_le74 (x:F) {A B:F[X]} (flat:hasseD 1 A B=0) (hn:hasseD 2 A B≠0)
 (le:mult x A≤mult x B) (m4:(mult x A-mult x B)%4=0):
 mult x A+mult x B≤mult x (hasseD 2 A B):=by
 let n:=A.rootMultiplicity x
 let r:=(B.rootMultiplicity x-n)/4
 have h:mult x B=(n:ℤ)+4*r:=by unfold mult at *;unfold r n;omega
 obtain ⟨a,ha⟩:=divord x (A:=A) n le_rfl
 obtain ⟨b,hb⟩:=divord x (A:=B) (n+r*4) (by omega)
 rw[pow_add,pow_mul,mul_assoc] at hb
 have dv:(X-C x)^(2*n+r*4)∣hasseD 2 A B:=by
  rw[ha,hb] at flat ⊢
  rw[uBgV _ _ _ (pow_ne_zero _ (X_sub_C_ne_zero x)) flat,pow_add,
     show 2*n=n*2 by omega,pow_mul,pow_mul]
  apply mul_dvd_mul (dvd_refl _)
  let u:=(X-C x)^r
  have z1:hasseDeriv 1 (u^4)=0:=unl 2 1 (by decide) u
  have z2:hasseDeriv 2 (u^4)=0:=unl 2 2 (by decide) u
  change u^4∣hasseD 2 a (u^4*b)
  unfold hasseD
  rw[mul2,z1,z2,zero_mul,zero_mul,add_zero,add_zero,hasseDeriv_zero,LinearMap.id_apply]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
 have bound:=orddiv x hn (2*n+r*4) dv
 change (n:ℤ)+mult x B≤_
 omega

theorem w_mod4 (x:F) {A B:F[X]} (_an:A≠0) (_bn:B≠0)
 (flat:hasseD 1 A B=0) (hn:hasseD 2 A B≠0)
 (m4:(mult x A-mult x B)%4=0):
 mult x A+mult x B≤mult x (hasseD 2 A B):=by
 obtain le|le:=le_total (mult x A) (mult x B)
 ·exact w_le74 x flat hn le m4
 have rev (n:ℕ):hasseD n A B=hasseD n B A:=by unfold hasseD;rw[add_comm]
 rw[rev] at flat hn ⊢
 rw[add_comm]
 exact w_le74 x flat hn le (by omega)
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
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom
omit [CharP F 2] in
theorem moveLin (i:BinaryIRSProfile.Field →+* F) (R:BinaryIRSProfile.Field[X])
 (h:IsLinearized R ∧ R.coeff 1≠0):
 (∀n,(R.map i).coeff n≠0 → ∃r:ℕ,n=2^r) ∧ (R.map i).coeff 1≠0:=by
 constructor
 ·intro n hn
  exact h.1 n (by intro z;apply hn;rw[coeff_map,z,map_zero])
 ·rw[coeff_map];exact (map_ne_zero_iff i i.injective).mpr h.2
end Jet73
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end ProofsFourthDivided73
