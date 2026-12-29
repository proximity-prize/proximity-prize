import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85AlignCore85
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
set_option Elab.async false
set_option linter.all false
noncomputable section
open ProximityPrize.SubmissionBinaryLower.uvB
namespace ProximityPrize.SubmissionBinaryLower.uAoY
noncomputable section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower.uAoY
open ProximityPrize.SubmissionBinaryLower.uAoY
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1 → q1
open ProximityPrize.SubmissionBinaryLower.FQ renaming f2 → q2
open ProximityPrize.SubmissionBinaryLower.FQ renaming f3 → q3
open ProximityPrize.SubmissionBinaryLower.FQ renaming f4 → q4
open ProximityPrize.SubmissionBinaryLower.FQ renaming f5 → q5
open ProximityPrize.SubmissionBinaryLower.FQ renaming f6 → q6
open ProximityPrize.SubmissionBinaryLower.FQ renaming f8 → q8
open ProximityPrize.SubmissionBinaryLower.FQ renaming f9 → q9

section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCgP:Rules53 .p 128 ⟨30000003000,17654439558,-27686573758,6678901266,15995940347,-22674825613,-5658032266,0,1346192221,5000,476659045,706405376,-7752431604,100,323664057,532872265,809860763⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have t:=h.q.hL
  have x:=h.q.hX
  have y:=h.q.hv.1
  have d:=h.q.hr
  have u1:=h.q.hv.2
  have u2:=h.limit
  have u4:=h.q.he.1
  have u6:=h.pay.pole.1
  have u9:=hz.hw
  have v1:=h.q.hi
  have v2:=h.pay.pos
  have v5:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  refine LB fun J=>?_
  rcases cost with ⟨m,s,k0,z0⟩|⟨m,s,k0,z0,c1⟩|⟨m,s⟩|⟨m,s,k0⟩|⟨m,s⟩|⟨m,s,k0⟩|⟨m,s,k0⟩|⟨m,s⟩
  ·linarith only[J,n,y,h.q.hs,h.bi,h.cz,v2,u6,re,ue,ezr,erz,m,s,k0,z0]
  ·linarith only[J,n,y,h.q.hs,h.bi,v2,u6,re,ue,ezr,erz,m,s,k0,z0,c1]
  ·rcases h.fix with j|⟨j,e0,h0⟩
   ·rcases h.ucJ with ⟨l,f0⟩|⟨l,f0⟩|⟨l,f0,m0,g0⟩|⟨l,f0,m0,g0⟩|⟨l,f0,m0,g0⟩|⟨l,f0,m0,g0⟩|⟨l,f0,m0,g0⟩
    ·exact q1 Afw 1 j l
    ·linarith only[J,n,t,x,y,u1,d,h.bi,h.cz,u2,ut,rb,ez,m,s,j,f0]
    ·rcases h.ucM with o|o|o|o|⟨o,j0⟩|o|o|o;exact q1 Afw 1 j o;exact q3 AfA 0 f0 o;linarith only[J,n,t,x,y,d,h.bi,h.cz,ut,ez,erz,m,s,j,m0,g0,o];linarith only[J,n,t,x,u4,y,d,h.bi,h.cz,u2,ut,ez,erz,m,s,j,o];linarith only[J,n,t,x,u4,y,u1,d,h.bi,h.cz,u2,ut,erz,m,s,j,j0];linarith only[J,n,t,x,u4,y,u1,d,h.bi,h.cz,ut,erz,m,s,j,m0,o];linarith only[J,n,t,x,u4,y,u1,d,h.bi,h.cz,u2,ut,erz,m,s,j,o];linarith only[J,n,t,x,u4,y,u1,d,h.bi,h.cz,u2,ut,erz,m,s,j,o]
    ·rcases h.ucM with o|o|o|o|⟨o,j0⟩|o|o|o;exact q1 Afw 1 j o;exact q3 AfA 0 f0 o;linarith only[J,n,t,x,v1,y,d,h.bi,h.cz,u6,un,ezr,erz,m,s,g0,o];linarith only[J,n,t,x,u4,y,d,h.bi,h.cz,u2,ut,ez,erz,m,s,j,o];linarith only[J,n,t,x,u4,y,u1,h.bi,h.cz,u2,u6,un,ezr,erz,m,s,o];linarith only[J,n,t,x,u4,y,u1,h.bi,h.cz,u6,un,ezr,erz,m,s,g0,o];linarith only[J,n,t,x,u4,y,u1,h.bi,h.cz,u2,u6,un,ezr,erz,m,s,o];linarith only[J,n,t,x,u4,y,u1,d,h.bi,h.cz,u2,ut,erz,m,s,j,o]
    ·linarith only[J,n,t,x,y,u1,d,h.bi,h.cz,ut,ez,erz,m,s,j,m0,g0]
    ·rcases h.vCases with o|⟨o,j0,q0,p0,x0,w0⟩
     ·rcases h.noGPay with c0|⟨c0,n0⟩|c0;exact q8 AfK 21 u4 y u1 h.b0 h.so az u9 m c0;exact q1 Afw 1 j c0;rcases h.ufO l f0 with ⟨d0,alignedPay⟩|⟨⟨d0,s0⟩,alignedPay⟩|⟨d0,alignedPay⟩|⟨d0,alignedPay⟩|⟨d0,alignedPay⟩;rcases alignedPay with i0|i0;linarith only[J,n,t,x,d,h.bi,h.cz,re,ut,erz,m,s,j,g0,o,d0,i0];linarith only[J,n,t,x,u4,y,u1,d,h.bi,h.cz,u2,ut,erz,m,s,j,i0];rcases alignedPay with i0|⟨i0,v0⟩;linarith only[J,n,t,x,d,h.bi,h.cz,re,ut,erz,m,s,j,o,d0,s0,i0];linarith only[J,n,t,x,d,h.bi,h.cz,u2,ut,ez,erz,m,s,j,o,i0,v0];linarith only[J,n,t,x,d,h.bi,h.cz,ut,ez,erz,u9,m,s,j,g0,o,d0];rcases alignedPay with i0|i0;linarith only[J,n,t,x,d,h.bi,h.cz,re,ut,erz,m,s,j,g0,o,d0,i0];linarith only[J,n,t,x,d,h.bi,h.cz,u2,ut,ez,erz,u9,m,s,j,o,i0];rcases alignedPay with i0|i0;linarith only[J,n,t,x,d,h.bi,h.cz,re,ut,erz,m,s,j,g0,o,d0,i0];linarith only[J,n,t,x,d,h.bi,h.cz,u2,ut,ez,erz,u9,m,s,j,o,i0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o
      linarith only[J,n,t,x,v1,h.bi,h.cz,u6,rb,m,s,g0,o,j0,w0,ve,vr]
    ·rcases h.ufO l f0 with ⟨o,alignedPay⟩|⟨⟨o,j0⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with c0|c0;linarith only[J,n,t,x,d,h.bi,h.cz,re,ut,ezr,erz,m,s,j,g0,o,c0];linarith only[J,n,t,x,u4,y,d,h.bi,h.cz,u2,ut,ez,erz,m,s,j,c0];rcases alignedPay with c0|⟨c0,n0⟩;linarith only[J,n,t,x,d,h.bi,h.cz,u6,re,un,ezr,erz,m,s,g0,j0,c0];linarith only[J,n,t,x,y,u1,d,h.bi,h.cz,u2,ut,erz,m,s,j,c0,n0];linarith only[J,n,t,x,y,u1,d,h.bi,h.cz,ut,erz,u9,m,s,j,g0,o];rcases alignedPay with c0|c0;linarith only[J,n,t,x,d,h.bi,h.cz,u6,re,un,ezr,erz,m,s,g0,o,c0];linarith only[J,n,t,x,y,u1,d,h.bi,h.cz,u2,ut,erz,u9,m,s,j,c0];rcases alignedPay with c0|c0;linarith only[J,n,t,x,d,h.bi,h.cz,u6,re,un,ezr,erz,m,s,g0,o,c0];linarith only[J,n,t,x,u4,y,u1,d,h.bi,h.cz,u2,ut,erz,m,s,j,c0]
   ·rcases h.cash67 with l|⟨l,f0⟩;exact q1 Afw 0 j l;linarith only[J,n,t,x,u4,y,u1,d,h.bi,h.cz,v5,av,ezr,erz,m,s,f0]
  ·linarith only[J,n,t,x,u4,y,d,h.bi,v5,av,rb,ez,ezr,erz,m,s,k0]
  ·rcases h.noGPay with j|⟨j,e0⟩|j;linarith only[u4,y,u1,h.b0,h.so,az,u9,m,j];rcases h.cash67 with l|⟨l,f0⟩;exact q1 Afw 0 j l;linarith only[J,n,t,x,y,d,h.q.ha,h.bi,h.cz,v5,ez,ezr,erz,u9,m,s,f0];rcases h.ucJ with ⟨l,f0⟩|⟨l,f0⟩|⟨l,f0,m0,g0⟩|⟨l,f0,m0,g0⟩|⟨l,f0,m0,g0⟩|⟨l,f0,m0,g0⟩|⟨l,f0,m0,g0⟩;linarith only[J,n,t,x,u4,y,h.bi,h.cz,av,ez,ezr,erz,az,m,s,j,f0];linarith only[J,n,t,x,y,u1,h.bi,h.cz,u2,u6,un,ez,ezr,m,s,j,f0];linarith only[J,n,t,x,u4,y,u1,d,h.bi,h.cz,u2,ut,erz,m,s,l,g0];linarith only[J,n,t,x,y,u1,h.bi,h.cz,u2,u6,un,ez,ezr,erz,m,s,g0];linarith only[J,n,t,x,y,u1,d,h.bi,h.cz,ut,ez,erz,m,s,l,m0,g0];linarith only[J,n,t,x,v1,h.bi,h.cz,u2,u6,un,uv,ez,ezr,m,s,j,g0];linarith only[J,n,t,x,h.q.he.2,y,h.bi,h.cz,u2,u6,un,ez,ezr,erz,m,s,g0]
  ·linarith only[J,n,t,h.q.he.2,v1,h.bi,h.cz,v2,ut,uk,ez,kz,kwz,m,s,k0]
  ·linarith only[J,n,t,x,h.q.he.2,v1,h.bi,v2,ut,uk,ez,kz,kwz,m,s,k0]
  ·obtain j|j:=h.byR74 31;linarith only[y,ez,kwz,m,j];linarith only[J,n,t,x,v1,h.bi,h.so,h.cz,v2,ut,uv,uk,ez,kz,s,j]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.he.2
  have t:=h.q.hX
  have x:=h.pay.pos
  have y:=h.q.hi
  have d:=h.pay.pole.1
  have u4:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  refine LB fun J=>?_
  rcases ucN cost hp with ⟨m,s⟩|⟨m,s,k0⟩|⟨m,s,k0⟩|⟨m,s⟩;rcases hf with j|j;linarith only[J,h.q.hL,t,n,y,h.q.hv.2,h.bi,h.so,h.cz,x,d,uv,uk,cm,hg,s,j];linarith only[J,h.q.hL,t,n,y,u4,h.q.ha,h.bi,h.so,h.cz,x,d,av,cm,hg,m,s,j];rcases hf with j|j;linarith only[J,h.q.hL,t,n,h.q.hv.2,h.bi,h.so,h.cz,x,um,ut,uv,cm,hg,s,k0,j];linarith only[J,h.q.hL,t,n,y,u4,h.q.ha,h.bi,h.so,h.cz,x,d,av,cm,hg,s,k0,j];rcases hf with j|j;linarith only[J,t,n,h.q.hv.2,h.bi,h.so,h.cz,x,um,ut,uv,cm,hg,m,s,k0,j];rcases h.vCases with l|⟨l,f0,m0,g0,a1,u0⟩;rcases h.bucket hg with o|⟨o,j0⟩|⟨o,j0⟩|⟨o,j0⟩;rcases h.uCases with c0|⟨c0,n0,y0,b1,m1⟩;obtain d0|d0:=step53 k 64;obtain i0|i0:=step53 b 0;linarith only[J,h.q.hc,t,y,h.cz,x,d,ef,her,m,s,k0,l,o,c0,d0,i0];linarith only[J,h.q.hc,t,n,h.bi,h.cz,x,d,her,hw,m,s,k0,l,o,c0,i0];linarith only[J,h.q.hc,t,n,y,h.bi,h.cz,x,d,her,m,s,k0,l,o,c0,d0];obtain d0|d0:=h.byR74 64;linarith only[n,hg,hw,j,y0,d0];linarith only[J,h.q.hc,t,n,y,h.bi,h.cz,x,um,ef,m,s,k0,l,o,n0,d0];linarith only[J,t,n,y,u4,h.q.ha,h.bi,h.so,h.cz,x,d,av,m,s,k0,j,o,j0];linarith only[J,t,n,y,u4,h.q.ha,h.bi,h.so,h.cz,x,d,av,m,s,k0,j,o,j0];linarith only[J,t,n,y,u4,h.q.ha,h.bi,h.so,h.cz,x,d,av,m,s,k0,j,o,j0];obtain o|o:=step53 r 129;linarith only[hg,m,j,f0,g0,o];rcases h.bucket hg with c0|⟨c0,n0⟩|⟨c0,n0⟩|⟨c0,n0⟩;obtain d0|d0:=h.byR74 64;linarith only[n,o,d0];linarith only[J,h.q.hc,t,n,y,h.bi,h.so,h.cz,x,d,m,s,k0,l,u0,c0,d0];linarith only[J,t,n,y,h.bi,h.so,h.cz,x,d,m,s,k0,j,l,f0,u0,c0,n0];linarith only[J,t,n,y,h.bi,h.so,h.cz,x,d,m,s,k0,j,l,f0,u0,c0,n0];linarith only[J,t,n,y,h.bi,h.so,h.cz,x,d,m,s,k0,j,l,f0,u0,c0,n0];linarith only[J,h.q.hL,t,n,y,h.bi,h.cz,d,h.pay.floor,uv,av,cm,ie,gr,her,hw,m,s]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.he.2
  have n:=h.pay.pos
  have s:=h.q.hc
  have x:=h.pay.pole.1
  have u0:=h.q.hv.1
  have u2:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun J=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with j|j;linarith only[J,s,m,u0,h.q.ha,h.bi,h.so,h.cz,n,x,av,hg,hk,hs,hL,hX,wax0,wax1,j];linarith only[J,s,m,u2,h.bi,h.so,h.cz,n,um,ut,uv,hg,hk,hL,hX,wax0,wax1,j]
   ·rcases nu with j|j;linarith only[J,s,m,u0,h.q.ha,h.bi,h.so,h.cz,n,x,av,hg,hk,hs,wax0,wax1,wax2,wax3,j];linarith only[J,s,m,u2,h.bi,h.so,h.cz,n,um,ut,uv,hg,hk,wax0,wax1,wax2,wax3,j]
   ·rcases nu with j|j;linarith only[J,s,m,u0,h.q.ha,h.bi,h.so,h.cz,n,x,av,hg,hk,hs,wax0,wax1,wax2,wax3,j];linarith only[J,s,m,u2,h.bi,h.so,h.cz,n,um,ut,uv,hg,hk,wax0,wax1,wax2,wax3,j]
   ·rcases h.vCases with j|⟨j,e0,h0,l0,t0,g1⟩
    ·obtain l|l:=step53 k 0;rcases h.uCases with o|⟨o,j0,q0,p0,x0⟩;obtain d|d:=step53 b 0;obtain d0|d0:=step53 i 0;linarith only[J,s,u0,h.so,h.cz,n,x,un,ue,hk,g0x0,wax0,wax1,wax2,l,d,d0];linarith only[J,s,m,h.so,h.cz,n,x,re,hs,g0x0,wax0,wax1,wax2,j,o,d,d0];linarith only[J,s,m,h.bi,h.so,h.cz,n,x,re,hk,g0x0,wax0,wax1,wax2,j,o,d];rcases h.cash67 with d|⟨d,n0⟩;exact q1 Afw 0 j0 d;linarith only[J,s,m,u2,h.bi,h.cz,n,uk,hk,g0x0,wax0,wax1,wax2,j,o,q0,p0,n0];linarith only[J,s,m,h.q.hi,h.bi,h.cz,n,x,ue,hk,g0x0,wax0,wax1,wax2,j,l]
    ·have vr:=hv j
     obtain l|l:=h.byR74 0;exact q2 Afy 1 m vr l;linarith only[J,s,m,h.q.hi,h.bi,h.so,h.cz,n,x,hs,g0x0,wax0,wax1,wax2,j,g1,l]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j;linarith only[J,m,u0,h.q.ha,h.bi,h.so,h.cz,n,x,av,cm,hk,hs,hX,lmu,xmu,g0x0,y,j];linarith only[J,m,h.bi,h.so,h.cz,n,ut,uv,ue,cm,ie,hk,rv,lmu,xmu,g0x0,y,j]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have n:=h.q.he.2
  have t:=h.q.hv.1
  have d:=h.pay.pos
  have u1:=h.q.hi
  have u2:=h.q.hL
  have u3:=h.q.hX
  have u6:=h.q.hv.2
  have u7:=h.q.hc
  have u8:=h.pay.pole.1
  have u9:=high.w2
  have v1:=h.q.ha
  have v6:=h.q.hp
  have v7:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun J=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact q8 AfK 22 t u6 v1 h.b0 h.so hg hw m wax0
   ·exact q8 AfK 23 t u6 v1 h.b0 h.so hg hw m wax0
   ·rcases h.uCases with j|⟨j,s,x,l0,t0⟩;obtain l|l:=step53 r 127;linarith only[t,u6,v1,h.b0,h.so,hg,m,wax0,l];obtain o|o:=ubS v6 (by decide) 63;linarith only[n,l,o];linarith only[t,u6,h.b0,h.so,ie,hw,wax0,o];linarith only[t,u6,h.b0,h.so,hg,hw,m,wax0,x]
   ·linarith only[J,u7,u2,u3,n,u1,t,h.b0,h.so,h.cz,d,ut,av,hg,la,m,wax0,wax1]
   ·rcases h.uCases with j|⟨j,s,x,l0,t0⟩;obtain l|l:=step53 r 102;obtain o|o:=ubS v6 (by decide) 50;linarith only[n,t,u6,v1,h.b0,h.so,hg,m,wax0,o];linarith only[t,v1,h.b0,h.so,hg,ie,m,wax0,l,o];rcases h.vCases with o|⟨o,j0,q0,p0,x0,w0⟩;linarith only[J,u7,n,u1,h.bi,h.so,h.cz,d,u8,g0x0,wax0,wax1,wax2,wax3,j,l,o];linarith only[J,u7,n,u1,h.bi,h.so,h.cz,d,u8,hg,m,wax0,wax1,wax2,wax3,j,o,j0];linarith only[J,u7,n,u1,t,h.bi,h.so,h.cz,d,um,hg,m,wax0,wax1,wax2,wax3,s,x]
   ·rcases h.uCases with j|⟨j,s,x,l0,t0⟩;obtain l|l:=ubS v6 (by decide) 44;linarith only[J,u7,u2,n,t,v1,h.b0,h.cz,d,u8,hg,la,m,wax0,wax1,wax2,j,l];linarith only[J,u7,u2,n,u1,h.bi,h.cz,d,u8,uv,hg,la,m,wax0,wax1,wax2,j,l];linarith only[J,u7,u2,n,u1,t,h.bi,h.so,h.cz,d,um,hg,m,wax0,wax1,wax2,s,x]
   ·linarith only[J,u7,u3,n,v1,h.bi,h.cz,u8,v7,av,ie,lm,m,u9,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨j,s⟩|⟨j,s,x,l0⟩|⟨j,s,x,l0⟩|⟨j,s,x,l0,t0⟩|⟨j,s,x,l0,t0⟩;rcases h.cash67 with l|⟨l,f0⟩;exact q1 Afw 0 j l;rcases h.vCases with o|⟨o,j0,q0,p0,x0,w0⟩;obtain c0|c0:=h.byT74 110;linarith only[J,u7,u2,u3,n,u6,h.bi,h.cz,av,lm,m,u9,g0x0,wax0,wax1,f0,o,c0];linarith only[J,u7,u2,u3,n,t,u6,h.bi,h.cz,v7,av,lm,m,u9,g0x0,wax0,wax1,c0];exact q1 Afw 0 j x0;obtain l|l:=step53 p 1013;linarith only[J,u7,u2,u3,n,t,u6,h.bi,h.cz,ut,m,g0x0,wax0,wax1,j,s,l0,l];linarith only[J,u7,u2,u3,n,t,v1,h.bi,h.cz,ut,m,u9,g0x0,wax0,wax1,j,x,l];rcases h.vCases with l|⟨l,f0,m0,g0,a1,u0⟩;linarith only[J,u7,u2,u3,n,v1,h.bi,h.cz,ut,lm,m,g0x0,wax0,wax1,j,s,l0,l];exact q6 AfG 0 n u1 u9 x l f0;linarith only[J,u7,u2,u3,t,u6,h.bi,h.cz,ut,ie,lm,m,g0x0,wax0,wax1,j,s,l0];linarith only[J,u7,u2,u3,n,t,h.bi,h.cz,ut,ie,lm,m,g0x0,wax0,wax1,j,s,l0]
    ·linarith only[J,u7,u2,u3,n,v1,h.bi,h.cz,u8,v7,av,ie,lm,m,u9,g0x0,wax1,ge8]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 g0x0 with j|⟨j,s⟩|j;linarith only[J,u2,u3,n,u1,t,h.b0,h.so,h.cz,d,ut,av,la,m,g0x0,g0x1,y,j];linarith only[J,u3,n,u1,t,h.b0,h.so,h.cz,d,ut,av,la,m,g0x0,g0x1,y,j,s];rcases h.ubv high with ⟨l,f0⟩|⟨l,f0,m0,g0⟩|⟨l,f0,m0,g0⟩|⟨l,f0,m0,g0,a1⟩|⟨l,f0,m0,g0,a1⟩;rcases h.cash67 with o|⟨o,j0⟩;exact q1 Afw 0 l o;linarith only[J,u2,u3,n,h.bi,h.cz,v7,uv,av,ie,lm,m,u9,g0x0,g0x1,y,j,j0];linarith only[J,u2,u3,n,t,u6,h.bi,h.cz,ut,m,u9,g0x0,g0x1,y,j,l,m0,g0];linarith only[J,u2,u3,n,h.bi,h.cz,ut,ie,lm,m,u9,high.w5,g0x0,g0x1,y,j,l,g0];linarith only[J,u2,u3,t,u6,h.bi,h.cz,ut,ie,lm,m,g0x0,g0x1,y,j,l,f0,g0];linarith only[J,u2,u3,t,u6,h.bi,h.cz,ut,ie,lm,m,g0x0,g0x1,y,j,l,f0,g0]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 g0x0 with j|⟨j,s,x⟩|j;linarith only[J,u2,u3,n,u1,t,h.b0,h.so,h.cz,d,ut,av,la,m,g0x0,g0x1,y,j];rcases h.vCases with l|⟨l,f0,m0,g0,a1,u0⟩;rcases h.uCases with o|⟨o,j0,q0,p0,x0⟩;obtain c0|c0:=ubS v6 (by decide) 127;linarith only[n,t,u6,v1,lm,g0x0,c0];rcases h.ueM high with ⟨d0,s0⟩|d0|⟨d0,s0,h1,i1⟩|⟨d0,s0,h1,i1⟩;obtain i0|i0:=h.byT74 0;exact q2 Afy 0 o d0 i0;obtain o0|o0:=ubS (ubj a) (by decide) 0;obtain r0|r0:=step53 r 256;linarith only[J,u1,t,h.bi,h.cz,d,u9,g0x0,g0x1,y,j,s,x,o,c0,i0,r0];linarith only[J,n,u1,h.bi,h.cz,d,ay,m,g0x0,g0x1,y,j,s,x,l,o,i0,o0,r0];obtain r0|r0:=step53 k 256;obtain d1|d1:=step53 b 0;linarith only[J,n,t,h.so,h.cz,d,ya,lm,g0x0,g0x1,y,j,s,x,o,i0,o0,r0,d1];linarith only[J,n,h.bi,h.so,h.cz,d,g0x0,g0x1,y,j,s,x,l,o,c0,i0,d1];linarith only[J,n,u1,h.bi,h.cz,d,ya,m,g0x0,g0x1,y,j,s,x,l,o,i0,o0,r0];rcases h.ubv high with ⟨i0,v0⟩|⟨i0,v0,e1,f1⟩|⟨i0,v0,e1,f1⟩|⟨i0,v0,e1,f1,j1⟩|⟨i0,v0,e1,f1,j1⟩;obtain o0|o0:=h.byT74 0;exact q2 Afy 0 o i0 o0;obtain r0|r0:=step53 r 256;linarith only[J,u1,t,h.bi,h.cz,d,u9,g0x0,g0x1,y,j,s,x,o,c0,o0,r0];linarith only[J,n,u1,h.bi,h.cz,d,m,g0x0,g0x1,y,j,s,x,l,o,d0,o0,r0];obtain o0|o0:=step53 r 256;linarith only[J,u1,t,h.bi,h.cz,d,u8,u9,g0x0,g0x1,y,j,s,x,o,c0,o0];linarith only[J,n,u1,h.bi,h.cz,d,u8,m,g0x0,g0x1,y,j,s,x,l,o,d0,o0];obtain o0|o0:=step53 k 256;linarith only[t,h.b0,h.so,m,g0x0,j,c0,d0,v0,o0];linarith only[J,n,u1,h.bi,h.cz,d,u8,g0x0,g0x1,y,j,s,x,l,o,c0,o0];linarith only[t,ie,lm,m,d0,v0];linarith only[t,ie,lm,m,d0,v0];linarith only[J,u6,h.bi,h.cz,d,u8,ie,m,g0x0,g0x1,y,j,s,x,l,o,s0,h1];obtain i0|i0:=ubS (ubj a) (by decide) 0;exact q2 Afy 3 ay s0 i0;obtain o0|o0:=step53 k 256;obtain r0|r0:=step53 b 0;obtain d1|d1:=step53 i 0;linarith only[t,h.b0,h.so,m,g0x0,j,s0,o0,d1];linarith only[J,n,h.so,h.cz,d,u8,g0x0,g0x1,y,j,s,x,l,o,c0,r0,d1];linarith only[J,n,h.bi,h.so,h.cz,d,u8,g0x0,g0x1,y,j,s,x,l,o,c0,r0];linarith only[J,n,u1,h.bi,h.cz,d,u8,m,g0x0,g0x1,y,j,s,x,l,o,s0,o0];obtain c0|c0:=ubS v6 (by decide) 128;linarith only[n,t,u6,lm,g0x0,q0,c0];linarith only[J,n,u1,h.bi,h.so,h.cz,d,um,g0x0,g0x1,y,j,s,x,l,j0,c0];obtain o|o:=ubS v6 (by decide) 128;linarith only[n,u6,m,u9,g0x0,l,f0,o];linarith only[J,u1,h.bi,h.cz,u8,v7,ie,m,g0x0,g0x1,y,j,s,x,l,f0,u0,o];linarith only[J,u2,u3,n,v1,h.bi,h.cz,u8,v7,av,ie,lm,m,u9,g0x0,g0x1,y,j]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[J,u2,u3,n,u1,h.bi,h.so,h.cz,d,ut,av,cm,lm,la,m,u9,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end

section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCgR:Rules53 .p 256 ⟨1639042483,1409712351,-1578935326,345170709,942671349,-510021932,-316055226,0,90760301,5000,28859784,60947646,-455723682,100,19610343,33828512,45967128⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have t:=h.q.hL
  have x:=h.q.hX
  have y:=h.q.hr
  have d:=h.q.he.1
  have u3:=h.q.hv.1
  have u4:=h.q.hv.2
  have u5:=h.limit
  have u6:=hz.hw
  have u7:=h.pay.pole.1
  have u9:=h.q.hi
  have v0:=h.pay.pos
  have v3:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  refine LB fun J=>?_
  rcases cost with ⟨m,s,k0,z0⟩|⟨m,s,k0,z0,c1⟩|⟨m,s⟩|⟨m,s,k0⟩|⟨m,s⟩|⟨m,s,k0⟩|⟨m,s,k0⟩|⟨m,s⟩
  ·linarith only[J,n,u9,u3,y,h.bi,h.so,h.cz,v0,u7,un,ezr,m,s,k0,z0]
  ·linarith only[J,n,u9,u3,y,h.bi,h.so,v0,u7,un,ezr,m,s,k0,z0,c1]
  ·rcases h.noGPay with j|⟨j,e0⟩|j
   ·exact q8 AfK 8 d u3 u4 h.b0 h.so az u6 m j
   ·rcases h.cash67 with l|⟨l,f0⟩;exact q1 Afw 0 j l;linarith only[J,n,t,x,d,u4,y,h.bi,h.cz,v3,ezr,erz,az,u6,m,s,f0]
   ·rcases h.ucJ with ⟨l,f0⟩|⟨l,f0⟩|⟨l,f0,m0,g0⟩|⟨l,f0,m0,g0⟩|⟨l,f0,m0,g0⟩|⟨l,f0,m0,g0⟩|⟨l,f0,m0,g0⟩
    ·rcases h.cash67 with o|⟨o,j0⟩;exact q1 Afw 0 l o;linarith only[J,n,t,x,d,u4,y,h.bi,h.cz,av,ezr,erz,u6,m,s,j,j0]
    ·linarith only[J,n,t,x,d,h.bi,h.cz,u5,u7,un,uv,ez,ezr,m,s,j,f0]
    ·rcases h.ucM with o|o|o|o|⟨o,j0⟩|o|o|o;exact q1 Afw 1 l o;exact q3 AfA 0 f0 o;linarith only[J,n,t,x,d,u3,y,h.bi,h.cz,ut,erz,m,s,l,m0,g0,o];linarith only[J,n,t,x,d,u3,y,h.bi,h.cz,u5,ut,ez,erz,m,s,l,o];linarith only[J,n,t,x,d,u4,h.bi,h.cz,u5,u7,un,ezr,erz,u6,m,s,o];linarith only[J,n,t,x,d,u4,h.bi,h.cz,ut,ezr,erz,u6,m,s,l,m0,o];linarith only[J,n,t,x,d,u4,h.bi,h.cz,u5,u7,un,ezr,erz,u6,m,s,o];linarith only[J,n,t,x,d,u3,u4,y,h.bi,h.cz,u5,ut,erz,m,s,l,o]
    ·rcases h.ucM with o|o|o|o|⟨o,j0⟩|o|o|o;exact q1 Afw 1 l o;exact q3 AfA 0 f0 o;rcases h.zero67 with c0|c0|c0|⟨c0,n0⟩|c0|c0|c0;exact q1 Afw 1 l c0;exact q3 AfA 0 f0 c0;linarith only[J,n,t,x,d,u3,y,h.bi,h.cz,ut,erz,m,s,l,g0,o,c0];linarith only[J,n,t,x,d,y,h.bi,h.cz,ut,erz,u6,m,s,l,g0,o,n0];linarith only[J,n,t,x,d,y,h.bi,h.cz,ut,erz,u6,m,s,l,g0,o,c0];linarith only[J,n,t,x,d,y,h.bi,h.cz,ut,ezr,erz,m,s,l,g0,o,c0];linarith only[J,n,t,x,d,u3,y,h.bi,h.cz,ut,erz,m,s,l,g0,o,c0];linarith only[J,n,t,x,d,u3,u4,y,h.bi,h.cz,u5,ut,erz,m,s,l,o];linarith only[J,n,t,x,d,y,h.bi,h.cz,u5,ut,ez,erz,m,s,l,o,j0];linarith only[J,n,t,x,d,u3,y,h.bi,h.cz,ut,ez,erz,m,s,l,g0,o];linarith only[J,n,t,x,d,u3,y,h.bi,h.cz,u5,ut,ez,erz,m,s,l,o];linarith only[J,n,t,x,d,u3,u4,y,h.bi,h.cz,u5,ut,erz,m,s,l,o]
    ·linarith only[J,n,t,x,d,u3,y,h.bi,h.cz,ut,ez,erz,m,s,l,m0,g0]
    ·rcases h.vCases with o|⟨o,j0,q0,p0,x0,w0⟩
     ·rcases h.ufO l f0 with ⟨c0,alignedPay⟩|⟨⟨c0,n0⟩,alignedPay⟩|⟨c0,alignedPay⟩|⟨c0,alignedPay⟩|⟨c0,alignedPay⟩;rcases alignedPay with d0|d0;linarith only[J,n,t,x,d,u3,y,h.bi,h.cz,ut,erz,m,s,l,g0,c0,d0];linarith only[J,n,t,x,d,u3,u4,y,h.bi,h.cz,u5,ut,erz,m,s,l,d0];rcases alignedPay with d0|⟨d0,s0⟩;linarith only[J,n,t,x,y,h.bi,h.cz,ut,erz,u6,m,s,l,g0,o,n0,d0];linarith only[J,n,t,x,d,u3,u4,y,h.bi,h.cz,u5,ut,erz,m,s,l,s0];linarith only[J,n,t,x,d,u3,u4,y,h.bi,h.cz,ut,erz,m,s,l,g0,c0];rcases alignedPay with d0|d0;linarith only[J,n,t,x,y,h.bi,h.cz,ut,erz,u6,m,s,l,g0,o,c0,d0];linarith only[J,n,t,x,d,u3,u4,y,h.bi,h.cz,u5,ut,erz,m,s,l,d0];rcases alignedPay with d0|d0;linarith only[J,n,t,x,d,u3,y,h.bi,h.cz,ut,erz,m,s,l,g0,c0,d0];linarith only[J,n,t,x,d,u3,u4,y,h.bi,h.cz,u5,ut,erz,m,s,l,d0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o
      linarith only[J,n,t,x,u9,h.bi,h.cz,u7,m,s,j,g0,o,j0,w0,ve,vr]
    ·rcases h.vCases with o|⟨o,j0,q0,p0,x0,w0⟩
     ·rcases h.ufO l f0 with ⟨c0,alignedPay⟩|⟨⟨c0,n0⟩,alignedPay⟩|⟨c0,alignedPay⟩|⟨c0,alignedPay⟩|⟨c0,alignedPay⟩;rcases alignedPay with d0|d0;linarith only[J,n,t,x,d,u3,y,h.bi,h.cz,ut,erz,m,s,l,g0,c0,d0];linarith only[J,n,t,x,d,u3,u4,y,h.bi,h.cz,u5,ut,erz,m,s,l,d0];rcases alignedPay with d0|⟨d0,s0⟩;linarith only[J,n,t,x,y,h.bi,h.cz,re,ut,u6,m,s,l,g0,o,n0,d0];linarith only[J,n,t,x,u4,y,h.bi,h.cz,u5,re,ut,u6,m,s,l,o,d0];linarith only[J,n,t,x,d,u4,y,h.bi,h.cz,ut,u6,m,s,l,g0,o,c0];rcases alignedPay with d0|d0;linarith only[J,n,t,x,y,h.bi,h.cz,re,ut,u6,m,s,l,g0,o,c0,d0];linarith only[J,n,t,x,u4,y,h.bi,h.cz,u5,re,ut,u6,m,s,l,o,d0];rcases alignedPay with d0|d0;linarith only[J,n,t,x,d,u3,y,h.bi,h.cz,ut,erz,m,s,l,g0,c0,d0];linarith only[J,n,t,x,d,u3,u4,y,h.bi,h.cz,u5,ut,erz,m,s,l,d0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o
      linarith only[J,n,t,x,u9,h.bi,h.cz,u7,m,s,g0,o,j0,w0,ve,vr,vw]
  ·linarith only[J,n,t,x,u4,y,h.bi,v3,re,rb,ezr,erz,az,u6,m,s,k0]
  ·rcases h.noGPay with j|⟨j,e0⟩|j;linarith only[d,u3,u4,h.b0,h.so,az,u6,m,j];rcases h.cash67 with l|⟨l,f0⟩;exact q1 Afw 0 j l;linarith only[J,n,t,x,d,u4,y,h.bi,h.cz,v3,ezr,erz,az,u6,m,s,f0];rcases h.ucJ with ⟨l,f0⟩|⟨l,f0⟩|⟨l,f0,m0,g0⟩|⟨l,f0,m0,g0⟩|⟨l,f0,m0,g0⟩|⟨l,f0,m0,g0⟩|⟨l,f0,m0,g0⟩;linarith only[J,n,t,x,u4,y,h.bi,h.cz,re,ezr,erz,az,u6,m,s,j,f0];linarith only[J,n,t,x,d,h.bi,h.cz,u5,u7,un,uv,ez,ezr,m,s,j,f0];linarith only[J,n,t,x,d,u3,u4,y,h.bi,h.cz,u5,ut,erz,m,s,l,g0];linarith only[J,n,t,x,d,y,h.bi,h.cz,u5,u7,un,ez,ezr,erz,m,s,g0];linarith only[J,n,t,x,d,u3,y,h.bi,h.cz,ut,ez,erz,m,s,l,m0,g0];linarith only[J,n,t,x,u4,h.bi,h.cz,u5,u7,un,uv,ez,ezr,m,s,j,g0];linarith only[J,n,t,x,u4,h.bi,h.cz,u5,u7,un,uv,ez,ezr,erz,m,s,g0]
  ·linarith only[J,n,t,u9,h.bi,h.cz,v0,ut,uv,uk,ez,kz,kwz,m,s,k0]
  ·linarith only[J,n,t,x,u9,h.bi,v0,ut,uv,uk,ez,kz,kwz,m,s,k0]
  ·linarith only[J,n,t,x,u9,h.bi,h.cz,v0,ut,uv,uk,ez,kz,kwz,m,s]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hX
  have t:=h.q.hi
  have x:=h.q.he.2
  have y:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  refine LB fun J=>?_
  rcases ucN cost hp with ⟨m,s⟩|⟨m,s,k0⟩|⟨m,s,k0⟩|⟨m,s⟩;rcases hf with j|j;linarith only[J,h.q.hL,n,x,t,h.bi,h.so,h.cz,y,ut,uv,uk,cm,hg,ie,s,j];linarith only[J,h.q.hL,n,x,t,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,y,h.pay.pole.1,av,cm,hg,m,s,j];linarith only[J,h.q.hL,n,x,t,h.q.hv.2,h.bi,h.so,h.cz,y,ut,uv,cm,gr,her,s,k0];rcases hf with j|j;linarith only[J,n,x,t,h.bi,h.so,h.cz,y,ut,uv,cm,hg,ie,m,s,k0,j];rcases h.vCases with l|⟨l,f0,m0,d,a1,u0⟩;linarith only[J,n,t,h.q.ha,h.b0,h.cz,y,ut,av,cm,hg,ef,her,m,s,k0,j,l];obtain o|o:=step53 r 257;exact q5 AfE 5 hg m j f0 d o;linarith only[J,n,x,t,h.b0,h.so,h.cz,y,h.pay.pole.1,cm,m,s,k0,j,l,f0,u0,o];linarith only[J,h.q.hL,n,x,t,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,gr,her,hw,m,s]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.hi
  have m:=h.pay.pos
  have n:=h.q.he.2
  have s:=h.q.hc
  have x:=h.pay.pole.1
  have o:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun J=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with j|j;linarith only[J,s,n,l,o,h.q.ha,h.so,h.cz,m,x,av,hg,hk,hs,hL,hX,wax0,wax1,j];linarith only[J,s,n,l,h.q.hv.2,h.bi,h.so,h.cz,m,ut,uv,hg,hs,hL,hX,wax0,wax1,j]
   ·rcases nu with j|j;linarith only[J,s,n,l,o,h.q.ha,h.so,h.cz,m,x,av,hg,hk,hs,wax0,wax1,wax2,wax3,j];linarith only[J,s,n,l,h.q.hv.2,h.bi,h.so,h.cz,m,ut,uv,hg,hs,wax0,wax1,wax2,wax3,j]
   ·rcases nu with j|j;linarith only[J,s,n,l,o,h.q.ha,h.so,h.cz,m,x,av,hg,hk,hs,wax0,wax1,wax2,wax3,j];linarith only[J,s,n,l,h.q.hv.2,h.bi,h.so,h.cz,m,ut,uv,hg,hs,wax0,wax1,wax2,wax3,j]
   ·rcases h.vCases with j|⟨j,e0,h0,l0,t0,d⟩
    ·linarith only[J,s,l,h.q.hs,h.bi,h.cz,m,x,re,uk,ur,hs,g0x0,wax0,wax1,wax2,j]
    ·have vr:=hv j
     linarith only[J,s,n,l,h.bi,h.so,h.cz,m,x,hs,g0x0,wax0,wax1,wax2,j,d,vr]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j;linarith only[J,n,l,o,h.q.ha,h.so,h.cz,m,x,av,cm,hk,hs,hX,lmu,xmu,g0x0,y,j];linarith only[J,n,l,h.bi,h.so,h.cz,m,ut,uv,ue,cm,hs,rv,lmu,xmu,g0x0,y,j]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have s:=h.q.he.2
  have x:=h.q.hL
  have d:=h.q.hc
  have u2:=h.q.hX
  have u3:=h.q.hv.1
  have u5:=h.q.hv.2
  have u6:=h.q.hi
  have u7:=h.pay.pos
  have u8:=h.pay.pole.1
  have u9:=high.w2
  have v0:=h.q.ha
  have v2:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun J=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact q8 AfK 9 u3 u5 v0 h.b0 h.so hg hw m wax0
   ·exact q8 AfK 5 u3 u5 v0 h.b0 h.so hg hw m wax0
   ·rcases h.uCases with j|⟨j,n,h0,l0,t0⟩;obtain l|l:=step53 r 255;exact q8 AfM 0 u3 u5 v0 h.b0 h.so hg m wax0 l;linarith only[J,d,u2,s,u3,h.b0,h.so,h.cz,u7,u8,hw,g0x0,wax0,wax1,wax2,j,l];exact q8 AfM 1 u3 u5 h.b0 h.so hg hw m wax0 h0
   ·linarith only[J,d,x,u2,s,u6,u3,h.b0,h.so,h.cz,u7,ut,av,hg,la,m,wax0,wax1]
   ·rcases h.uCases with j|⟨j,n,h0,l0,t0⟩;linarith only[J,d,s,u6,v0,h.b0,h.cz,u7,u8,av,hg,la,m,wax0,wax1,wax2,wax3,j];linarith only[J,d,s,u6,h.b0,h.so,h.cz,u7,um,uv,hg,m,wax0,wax1,wax2,wax3,n,h0]
   ·rcases h.uCases with j|⟨j,n,h0,l0,t0⟩;obtain l|l:=step53 r 179;obtain o|o:=step53 i 0;linarith only[u3,v0,h.b0,h.so,hg,m,wax0,l,o];obtain t|t:=step53 r 178;exact q8 AfK 20 u3 u5 v0 h.b0 h.so hg m wax0 t;obtain d0|d0:=step53 w 333;linarith only[J,d,x,s,u5,h.bi,h.cz,u7,u8,g0x0,wax0,wax1,wax2,j,o,t,d0];linarith only[u3,u5,h.b0,h.so,wax0,l,d0];rcases h.vCases with o|⟨o,j0,q0,p0,x0,w0⟩;rcases h.ueM high with ⟨t,n0⟩|t|⟨t,n0,y0,b1⟩|⟨t,n0,y0,b1⟩;obtain d0|d0:=h.byR74 89;linarith only[s,l,d0];linarith only[J,d,x,u6,h.bi,h.so,h.cz,u7,g0x0,wax0,wax1,wax2,j,l,o,t,d0];obtain d0|d0:=h.byR74 89;linarith only[s,l,d0];linarith only[J,d,x,u6,h.bi,h.cz,u7,u8,m,g0x0,wax0,wax1,wax2,j,l,o,t,d0];linarith only[J,d,x,s,u6,h.b0,h.so,h.cz,u7,u8,hg,m,wax0,wax1,wax2,j,o,n0];linarith only[J,d,x,s,u3,u5,h.b0,h.so,h.cz,u8,v2,hg,m,wax0,wax1,wax2,j,y0];obtain t|t:=step53 r 180;exact q5 AfE 1 hg m wax0 j0 p0 t;linarith only[J,d,x,s,u6,h.bi,h.cz,u7,u8,m,g0x0,wax0,wax1,wax2,j,o,j0,t];linarith only[J,d,x,s,u6,h.b0,h.so,h.cz,u7,um,uv,hg,m,wax0,wax1,wax2,n,h0]
   ·linarith only[J,d,u2,s,u5,h.bi,h.cz,u8,v2,ut,av,lm,m,u9,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨j,n⟩|⟨j,n,h0,l0⟩|⟨j,n,h0,l0⟩|⟨j,n,h0,l0,t0⟩|⟨j,n,h0,l0,t0⟩;rcases h.cash67 with l|⟨l,f0⟩;exact q1 Afw 0 j l;linarith only[J,d,x,u2,u6,h.bi,h.cz,v2,uv,av,ie,lm,m,u9,g0x0,wax0,wax1,f0];obtain l|l:=h.byR74 84;exact q6 AfG 21 s u3 u5 v0 hg lm l;rcases h.vCases with o|⟨o,j0,q0,p0,x0,w0⟩;obtain t|t:=step53 r 170;linarith only[v0,hg,m,n,l,t];obtain d0|d0:=step53 e 0;linarith only[J,d,x,u2,u6,h.bi,h.cz,ut,m,g0x0,wax0,wax1,j,n,l0,o,t,d0];obtain i0|i0:=step53 p 2078;linarith only[J,d,x,u2,s,u3,u5,h.bi,h.cz,ut,m,g0x0,wax0,wax1,j,n,l0,i0];obtain o0|o0:=step53 k 277;linarith only[J,d,x,u2,h.bi,h.cz,ut,m,g0x0,wax0,wax1,j,h0,o,t,d0,i0,o0];linarith only[J,d,x,u2,s,u6,h.bi,h.cz,ut,m,g0x0,wax1,j,h0,l0,o,t,o0];linarith only[J,d,x,u2,s,u5,h.bi,h.cz,u8,m,u9,g0x0,wax0,wax1,l0,o,j0,w0];rcases h.vCases with l|⟨l,f0,m0,g0,a1,u0⟩;obtain o|o:=step53 b 0;obtain t|t:=step53 i 0;obtain d0|d0:=step53 k 277;linarith only[lm,m,g0x0,wax0,n,l,t,d0];linarith only[J,d,x,u2,s,u6,v0,h.cz,ut,m,g0x0,wax1,eq7,j,l0,l,o,d0];exact q3 AfA 3 s n l t;exact q4 AfC 0 s h.bi n l o;exact q6 AfG 0 s u6 u9 h0 l f0;linarith only[J,d,x,u2,u3,u5,h.bi,h.cz,ut,ie,lm,m,g0x0,wax0,wax1,j,n,l0];linarith only[J,d,x,u2,u3,u5,h.bi,h.cz,ut,ie,lm,m,g0x0,wax0,wax1,j,n,l0]
    ·rcases h.ubv high with ⟨j,n⟩|⟨j,n,h0,l0⟩|⟨j,n,h0,l0⟩|⟨j,n,h0,l0,t0⟩|⟨j,n,h0,l0,t0⟩;linarith only[J,d,x,u2,s,u5,h.bi,h.cz,v2,uv,av,lm,m,u9,g0x0,wax1,ge8,n];linarith only[J,d,x,u2,s,u3,u5,h.bi,h.cz,ut,m,u9,g0x0,wax1,ge8,j,h0,l0];linarith only[J,d,x,u2,s,h.bi,h.cz,ut,uv,ie,m,u9,high.w5,g0x0,wax1,ge8,j,l0];linarith only[J,d,x,u2,u3,u5,h.bi,h.cz,ut,ie,lm,m,g0x0,wax1,ge8,j,n,l0];linarith only[J,d,x,u2,s,u3,h.bi,h.cz,ut,ie,lm,m,g0x0,wax1,ge8,j,n,l0]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 g0x0 with j|⟨j,n⟩|j;linarith only[J,x,u2,s,u6,u3,h.b0,h.so,h.cz,u7,ut,av,la,m,g0x0,g0x1,y,j];linarith only[J,u2,s,u6,u3,h.b0,h.so,h.cz,u7,ut,av,la,m,g0x0,g0x1,y,j,n];linarith only[J,x,u2,s,u5,h.bi,h.cz,u8,v2,ut,av,lm,m,u9,g0x0,g0x1,y,j]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 g0x0 with j|⟨j,n,h0⟩|j;linarith only[J,x,u2,s,u6,u3,h.b0,h.so,h.cz,u7,ut,av,la,m,g0x0,g0x1,y,j];rcases h.vCases with l|⟨l,f0,m0,g0,a1,u0⟩;rcases h.uCases with o|⟨o,j0,q0,p0,x0⟩;obtain t|t:=h.byR74 255;linarith only[s,u3,u5,v0,lm,g0x0,t];linarith only[J,u6,v0,h.bi,h.so,h.cz,u7,u8,m,u9,g0x0,g0x1,y,n,h0,l,o,t];linarith only[J,s,u6,h.b0,h.so,h.cz,u7,um,m,g0x0,g0x1,y,j,n,h0,l,j0,q0];linarith only[J,s,u6,h.bi,h.cz,u7,u8,m,u9,g0x0,g0x1,y,j,n,h0,l,f0,u0];linarith only[J,x,u2,s,u5,h.bi,h.cz,u8,v2,ut,av,lm,m,u9,g0x0,g0x1,y,j]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[J,x,u2,s,u6,h.b0,h.so,h.cz,u7,ut,av,cm,lm,la,m,u9,g0x1,y]
theorem uCgQ:Rules53 .p 512 ⟨1615291687,1417633487,-1586429013,346573513,947435034,-1293992548,-314124744,0,87405177,5000,28971902,43328664,-459508171,3130431077,19063073,36191002,45781479⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have t:=h.q.hL
  have x:=h.q.hX
  have u0:=h.q.hv.1
  have u1:=h.q.hr
  have u3:=h.q.he.1
  have u4:=h.limit
  have u5:=h.q.hv.2
  have u6:=h.pay.pole.1
  have u7:=h.q.hi
  have u9:=hz.hw
  have v0:=h.pay.pos
  have v1:=h.q.he.2
  have v4:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  refine LB fun J=>?_
  rcases cost with ⟨m,s,k0,z0⟩|⟨m,s,k0,z0,c1⟩|⟨m,s⟩|⟨m,s,k0⟩|⟨m,s⟩|⟨m,s,k0⟩|⟨m,s,k0⟩|⟨m,s⟩
  ·linarith only[J,n,u7,h.bi,h.so,h.cz,v0,u6,un,ue,ezr,erz,m,s,k0,z0]
  ·linarith only[J,n,u7,h.bi,h.so,v0,u6,un,ue,ezr,erz,m,s,k0,z0,c1]
  ·rcases h.noGPay with j|⟨j,e0⟩|j
   ·exact q8 AfK 18 u3 u0 u5 h.b0 h.so az u9 m j
   ·rcases h.cash67 with l|⟨l,f0⟩;exact q1 Afw 0 j l;linarith only[J,n,t,x,u0,h.bi,h.cz,v4,re,av,ez,ezr,erz,u9,m,s,f0]
   ·rcases h.ucJ with ⟨l,f0⟩|⟨l,f0⟩|⟨l,f0,m0,d⟩|⟨l,f0,m0,d⟩|⟨l,f0,m0,d⟩|⟨l,f0,m0,d⟩|⟨l,f0,m0,d⟩
    ·rcases h.cash67 with o|⟨o,j0⟩;exact q1 Afw 0 l o;linarith only[J,n,t,x,u0,h.bi,h.cz,re,av,ez,ezr,erz,u9,m,s,j,j0]
    ·linarith only[J,n,t,x,v1,u7,h.bi,h.cz,u4,u6,un,ez,ezr,m,s,j,f0]
    ·rcases h.ucM with o|o|o|o|⟨o,j0⟩|o|o|o;exact q1 Afw 1 l o;exact q3 AfA 0 f0 o;linarith only[J,n,t,x,u3,u0,u1,h.bi,h.cz,ut,erz,m,s,l,m0,d,o];linarith only[J,n,t,x,u3,u0,u1,h.bi,h.cz,u4,ut,ez,erz,m,s,l,o];linarith only[J,n,t,x,u3,h.bi,h.cz,u4,u6,un,ez,ezr,erz,u9,m,s,j0];linarith only[J,n,t,x,u3,u1,h.bi,h.cz,ut,ez,erz,u9,m,s,l,m0,o];linarith only[J,n,t,x,u3,h.bi,h.cz,u4,u6,un,ez,ezr,erz,u9,m,s,o];linarith only[J,n,t,x,u3,h.bi,h.cz,u4,u6,un,ez,ezr,erz,u9,m,s,o]
    ·rcases h.zero66 with o|o|o|o;exact q1 Afw 1 l o;exact q3 AfA 0 f0 o;rcases h.ufO l f0 with ⟨y,alignedPay⟩|⟨⟨y,n0⟩,alignedPay⟩|⟨y,alignedPay⟩|⟨y,alignedPay⟩|⟨y,alignedPay⟩;rcases alignedPay with d0|d0;linarith only[J,n,t,x,u3,u0,u1,h.bi,h.cz,ut,erz,m,s,l,d,y,d0];linarith only[J,n,t,x,u3,u0,u5,u1,h.bi,h.cz,u4,ut,erz,m,s,l,d0];rcases alignedPay with d0|⟨d0,s0⟩;linarith only[J,n,t,x,u0,u1,h.bi,h.cz,ut,erz,m,s,l,d,o,n0,d0];linarith only[J,n,t,x,u5,u1,h.bi,h.cz,u4,ut,erz,m,s,l,o,d0,s0];linarith only[J,n,t,x,u3,u0,u5,u1,h.bi,h.cz,ut,erz,m,s,l,d,y];rcases alignedPay with d0|d0;linarith only[J,n,t,x,u1,h.bi,h.cz,ut,ezr,erz,m,s,l,d,o,y,d0];linarith only[J,n,t,x,u3,u0,u5,u1,h.bi,h.cz,u4,ut,erz,m,s,l,d0];rcases alignedPay with d0|d0;linarith only[J,n,t,x,u0,u1,h.bi,h.cz,ut,erz,m,s,l,d,o,y,d0];linarith only[J,n,t,x,u3,u0,u5,u1,h.bi,h.cz,u4,ut,erz,m,s,l,d0];linarith only[J,n,t,x,v1,u7,u0,h.bi,h.cz,u6,un,ezr,erz,m,s,d,o]
    ·linarith only[J,n,t,x,u3,u0,u1,h.bi,h.cz,ut,ez,erz,m,s,l,m0,d]
    ·rcases h.vCases with o|⟨o,j0,q0,p0,x0,w0⟩
     ·rcases h.ufO l f0 with ⟨y,alignedPay⟩|⟨⟨y,n0⟩,alignedPay⟩|⟨y,alignedPay⟩|⟨y,alignedPay⟩|⟨y,alignedPay⟩;rcases alignedPay with d0|d0;linarith only[J,n,t,x,u3,u0,u1,h.bi,h.cz,ut,erz,m,s,l,d,y,d0];linarith only[J,n,t,x,u3,u0,u5,u1,h.bi,h.cz,u4,ut,erz,m,s,l,d0];rcases alignedPay with d0|⟨d0,s0⟩;linarith only[J,n,t,x,u0,u1,h.bi,h.cz,re,ut,erz,m,s,l,d,n0,d0];linarith only[J,n,t,x,u3,u0,u5,u1,h.bi,h.cz,u4,ut,erz,m,s,l,s0];linarith only[J,n,t,x,u3,u0,u5,u1,h.bi,h.cz,ut,erz,m,s,l,d,y];rcases alignedPay with d0|d0;linarith only[J,n,t,x,u1,h.bi,h.cz,re,ut,erz,m,s,l,d,o,y,d0];linarith only[J,n,t,x,u3,u0,u5,u1,h.bi,h.cz,u4,ut,erz,m,s,l,d0];rcases alignedPay with d0|d0;linarith only[J,n,t,x,u0,u1,h.bi,h.cz,re,ut,erz,m,s,l,d,y,d0];linarith only[J,n,t,x,u3,u0,u5,u1,h.bi,h.cz,u4,ut,erz,m,s,l,d0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o
      rcases h.zero67 with y|y|y|⟨y,n0⟩|y|y|y;exact q1 Afw 1 l y;exact q3 AfA 0 f0 y;linarith only[J,n,t,x,u7,h.bi,h.cz,u6,m,s,d,o,j0,w0,ve,vr,y];linarith only[J,n,t,x,u7,h.bi,h.cz,u6,m,s,d,o,j0,w0,ve,vr,n0];linarith only[J,n,t,x,u7,h.bi,h.cz,u6,m,s,d,o,j0,w0,ve,vr,y];linarith only[J,n,t,x,u7,h.bi,h.cz,u6,m,s,d,o,j0,w0,ve,vr,y];linarith only[J,n,t,x,u7,h.bi,h.cz,u6,m,s,d,o,j0,w0,ve,vr,y]
    ·rcases h.ufO l f0 with ⟨o,alignedPay⟩|⟨⟨o,j0⟩,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩|⟨o,alignedPay⟩;rcases alignedPay with y|y;linarith only[J,n,t,x,u3,u0,u1,h.bi,h.cz,ut,erz,m,s,l,d,o,y];linarith only[J,n,t,x,u3,u0,u1,h.bi,h.cz,u4,ut,ez,erz,m,s,l,y];rcases alignedPay with y|⟨y,n0⟩;linarith only[J,n,t,x,u0,u1,h.bi,h.cz,re,ut,erz,m,s,l,d,j0,y];linarith only[J,n,t,x,u3,u0,u5,u1,h.bi,h.cz,u4,ut,erz,m,s,l,n0];linarith only[J,n,t,x,u3,u0,u5,h.bi,h.cz,u6,un,ezr,erz,m,s,d,o];rcases alignedPay with y|y;linarith only[J,n,t,x,u1,h.bi,h.cz,re,ut,ezr,erz,m,s,l,d,o,y];linarith only[J,n,t,x,u3,u0,u5,u1,h.bi,h.cz,u4,ut,erz,m,s,l,y];rcases alignedPay with y|y;linarith only[J,n,t,x,u0,u1,h.bi,h.cz,re,ut,erz,m,s,l,d,o,y];linarith only[J,n,t,x,u3,u0,u5,u1,h.bi,h.cz,u4,ut,erz,m,s,l,y]
  ·linarith only[J,n,t,x,u3,u0,u5,u1,h.bi,v4,av,rb,ezr,erz,m,s,k0]
  ·rcases h.noGPay with j|⟨j,e0⟩|j;linarith only[u3,u0,u5,h.b0,h.so,az,u9,m,j];rcases h.cash67 with l|⟨l,f0⟩;exact q1 Afw 0 j l;linarith only[J,n,t,x,u0,u5,h.bi,h.cz,v4,re,av,ezr,erz,u9,m,s,f0];rcases h.ucJ with ⟨l,f0⟩|⟨l,f0⟩|⟨l,f0,m0,d⟩|⟨l,f0,m0,d⟩|⟨l,f0,m0,d⟩|⟨l,f0,m0,d⟩|⟨l,f0,m0,d⟩;linarith only[J,n,t,x,u0,u5,h.bi,h.cz,av,ezr,erz,az,u9,m,s,j,f0];linarith only[J,n,t,x,v1,u7,h.bi,h.cz,u4,u6,un,ez,ezr,m,s,j,f0];linarith only[J,n,t,x,u0,h.bi,h.cz,u4,ut,ez,ezr,erz,u9,m,s,l,d];linarith only[J,n,t,x,v1,u7,u0,h.bi,h.cz,u4,u6,un,ezr,erz,m,s,d];linarith only[J,n,t,x,u3,u0,u1,h.bi,h.cz,ut,ez,erz,m,s,l,m0,d];linarith only[J,n,t,x,u7,h.bi,h.cz,u4,u6,un,uv,ez,ezr,m,s,j,d];linarith only[J,n,t,x,v1,u7,h.bi,h.cz,u4,u6,un,ez,ezr,erz,m,s,d]
  ·linarith only[J,n,t,u7,h.bi,h.cz,v0,ut,uv,uk,ez,kz,kwz,m,s,k0]
  ·linarith only[J,n,t,x,u7,h.bi,v0,ut,uv,uk,ez,kz,kwz,m,s,k0]
  ·linarith only[J,n,t,x,u7,h.bi,h.cz,v0,ut,uv,uk,ez,kz,kwz,m,s]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.he.2
  have t:=h.q.hX
  have x:=h.q.hi
  have y:=h.pay.pos
  have d:=h.pay.pole.1
  have u4:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  refine LB fun J=>?_
  rcases ucN cost hp with ⟨m,s⟩|⟨m,s,k0⟩|⟨m,s,k0⟩|⟨m,s⟩;rcases hf with j|j;linarith only[J,h.q.hL,t,n,x,h.q.hK,h.bi,h.so,h.cz,y,d,uv,cm,hg,ie,s,j];linarith only[J,h.q.hL,t,n,x,u4,h.q.ha,h.b0,h.so,h.cz,y,d,av,cm,hg,m,s,j];linarith only[J,h.q.hL,t,n,x,h.b0,h.so,h.cz,y,d,un,uv,cm,gr,her,s,k0];rcases hf with j|j;linarith only[J,t,n,x,h.b0,h.so,h.cz,y,d,un,uv,cm,hg,m,s,k0,j];rcases h.vCases with l|⟨l,f0,m0,g0,a1,u0⟩;rcases h.bucket hg with o|⟨o,j0⟩|⟨o,j0⟩|⟨o,j0⟩;rcases h.uCases with c0|⟨c0,n0,y0,b1,m1⟩;obtain d0|d0:=step53 k 256;linarith only[J,h.q.hc,t,u4,h.b0,h.so,h.cz,y,d,ef,her,m,s,k0,o,c0,d0];linarith only[J,h.q.hc,t,n,x,h.bi,h.cz,y,d,her,m,s,k0,l,o,c0,d0];obtain d0|d0:=h.byR74 256;exact q5 AfE 6 n hg hw j y0 d0;linarith only[J,h.q.hc,t,n,x,h.b0,h.so,h.cz,y,um,m,s,k0,l,o,n0,d0];linarith only[J,t,n,x,u4,h.q.ha,h.b0,h.so,h.cz,y,d,av,m,s,k0,j,o,j0];linarith only[J,t,n,x,u4,h.q.ha,h.b0,h.so,h.cz,y,d,av,m,s,k0,j,o,j0];linarith only[J,t,n,x,u4,h.q.ha,h.b0,h.so,h.cz,y,d,av,m,s,k0,j,o,j0];obtain o|o:=step53 r 513;exact q5 AfE 7 hg m j f0 g0 o;rcases h.bucket hg with c0|⟨c0,n0⟩|⟨c0,n0⟩|⟨c0,n0⟩;obtain d0|d0:=h.byR74 256;exact q2 Afy 14 n o d0;linarith only[J,h.q.hc,t,n,x,h.b0,h.so,h.cz,y,d,m,s,k0,l,u0,c0,d0];linarith only[J,t,n,x,h.b0,h.so,h.cz,y,d,m,s,k0,j,l,f0,u0,c0,n0];linarith only[J,t,n,x,h.b0,h.so,h.cz,y,d,m,s,k0,j,l,f0,u0,c0,n0];linarith only[J,t,n,x,h.b0,h.so,h.cz,y,d,m,s,k0,j,l,f0,u0,c0,n0];linarith only[J,h.q.hL,t,n,x,h.bi,h.cz,d,h.pay.floor,uv,av,cm,ie,gr,her,hw,m,s]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.he.2
  have n:=h.pay.pos
  have s:=h.q.hi
  have x:=h.q.hc
  have d:=h.pay.pole.1
  have u0:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun J=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with j|j;linarith only[J,x,m,s,u0,h.q.ha,h.bi,h.so,h.cz,n,d,av,hg,hs,hL,hX,wax0,wax1,j];linarith only[J,x,m,s,h.bi,h.so,h.cz,n,d,un,uv,hg,hs,hL,hX,wax0,wax1,j]
   ·rcases nu with j|j;linarith only[J,x,m,s,u0,h.q.ha,h.bi,h.so,h.cz,n,d,av,hg,hs,wax0,wax1,wax2,wax3,j];linarith only[J,x,m,s,h.bi,h.so,h.cz,n,d,un,uv,hg,hs,wax0,wax1,wax2,wax3,j]
   ·rcases nu with j|j;linarith only[J,x,m,s,u0,h.q.ha,h.bi,h.so,h.cz,n,d,av,hg,hs,wax0,wax1,wax2,wax3,j];linarith only[J,x,m,s,h.bi,h.so,h.cz,n,d,un,uv,hg,hs,wax0,wax1,wax2,wax3,j]
   ·rcases h.vCases with j|⟨j,e0,h0,l0,t0,g1⟩
    ·obtain l|l:=step53 w 0;linarith only[J,x,s,h.bi,h.cz,n,d,re,uk,ue,hk,g0x0,wax0,wax1,wax2,j,l];rcases h.uCases with o|⟨o,j0,q0,p0,x0⟩;obtain c0|c0:=step53 i 0;obtain d0|d0:=step53 k 0;exact q5 AfE 2 u0 h.b0 h.so l c0 d0;linarith only[J,x,m,s,h.bi,h.cz,n,d,hk,g0x0,wax0,wax1,wax2,j,l,o,d0];linarith only[J,x,m,h.so,h.cz,n,d,re,hk,hs,g0x0,wax0,wax1,wax2,j,o,c0];linarith only[J,x,m,s,h.bi,h.cz,n,uk,ur,hk,g0x0,wax0,wax1,wax2,j,o,j0]
    ·have vr:=hv j
     obtain l|l:=h.byR74 0;exact q2 Afy 1 m vr l;linarith only[J,x,m,s,h.bi,h.so,h.cz,n,d,hs,g0x0,wax0,wax1,wax2,j,g1,l]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j;linarith only[J,m,s,u0,h.q.ha,h.bi,h.so,h.cz,n,d,av,cm,hs,hX,lmu,xmu,g0x0,y,j];linarith only[J,m,s,h.bi,h.so,h.cz,n,ut,uv,ue,cm,hs,rv,lmu,xmu,g0x0,y,j]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have s:=h.q.he.2
  have x:=h.q.hv.1
  have d:=h.q.hi
  have u1:=h.pay.pos
  have u3:=h.q.hL
  have u4:=h.q.hc
  have u5:=h.q.hX
  have u6:=h.q.hv.2
  have u8:=h.pay.pole.1
  have u9:=high.w2
  have v2:=h.q.ha
  have v3:=h.pay.floor
  have v4:=h.q.hp
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun J=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact q8 AfK 10 x u6 v2 h.b0 h.so hg hw m wax0
   ·exact q8 AfK 11 x u6 v2 h.b0 h.so hg hw m wax0
   ·rcases h.uCases with j|⟨j,n,t,l0,t0⟩;obtain l|l:=step53 r 511;exact q8 AfM 2 x u6 v2 h.b0 h.so hg m wax0 l;obtain o|o:=ubS v4 (by decide) 255;exact q2 Afy 15 s l o;linarith only[x,u6,h.b0,h.so,ie,hw,wax0,o];exact q8 AfM 3 x u6 h.b0 h.so hg hw m wax0 t
   ·linarith only[J,u4,u3,u5,s,d,x,h.b0,h.so,h.cz,u1,ut,av,hg,la,m,wax0,wax1]
   ·rcases h.uCases with j|⟨j,n,t,l0,t0⟩;obtain l|l:=ubS v4 (by decide) 204;linarith only[J,u4,s,x,v2,h.b0,h.cz,u1,u8,hg,la,m,wax0,wax1,wax2,wax3,j,l];linarith only[J,u4,s,d,h.b0,h.so,h.cz,u1,u8,un,av,hg,m,wax0,wax1,wax2,wax3,l];linarith only[J,u4,s,d,h.b0,h.so,h.cz,u1,um,uv,hg,m,wax0,wax1,wax2,wax3,n,t]
   ·rcases h.uCases with j|⟨j,n,t,l0,t0⟩;obtain l|l:=step53 r 358;obtain o|o:=ubS v4 (by decide) 178;exact q9 AfO 1 s x u6 v2 h.b0 h.so hg m wax0 o;exact q9 AfO 2 x v2 h.b0 h.so hg ie m wax0 l o;rcases h.vCases with o|⟨o,j0,q0,p0,x0,w0⟩;linarith only[J,u4,u3,s,d,h.b0,h.so,h.cz,u1,u8,g0x0,wax0,wax1,wax2,j,l,o];obtain c0|c0:=ubS v4 (by decide) 179;exact q6 AfG 12 s hg m wax0 j0 p0 c0;linarith only[J,u4,u3,d,h.bi,h.cz,u8,v3,ie,m,g0x0,wax0,wax1,wax2,j,o,j0,c0];linarith only[J,u4,u3,s,d,h.b0,h.so,h.cz,u1,um,uv,hg,m,wax0,wax1,wax2,n,t]
   ·linarith only[J,u4,u5,s,u6,h.bi,h.cz,u8,v3,ut,av,lm,m,u9,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨j,n⟩|⟨j,n,t,l0⟩|⟨j,n,t,l0⟩|⟨j,n,t,l0,t0⟩|⟨j,n,t,l0,t0⟩;rcases h.cash67 with l|⟨l,f0⟩;exact q1 Afw 0 j l;rcases h.vCases with o|⟨o,j0,q0,p0,x0,w0⟩;obtain c0|c0:=h.byT74 430;linarith only[J,u4,u3,u5,s,v2,h.bi,h.cz,v3,av,lm,m,g0x0,wax0,wax1,f0,o,c0];linarith only[J,u4,u3,u5,s,x,u6,h.bi,h.cz,v3,av,lm,m,u9,g0x0,wax0,wax1,c0];exact q1 Afw 0 j x0;obtain l|l:=step53 p 4213;linarith only[J,u4,u3,u5,x,u6,h.bi,h.cz,ut,m,g0x0,wax0,wax1,j,n,t,l0,l];linarith only[J,u4,u3,u5,s,h.bi,h.cz,u8,un,av,m,u9,g0x0,wax0,wax1,t,l0,l];rcases h.vCases with l|⟨l,f0,m0,g0,a1,u0⟩;linarith only[J,u4,u3,u5,s,v2,h.bi,h.cz,ut,lm,m,g0x0,wax0,wax1,j,n,l0,l];exact q6 AfG 0 s d u9 t l f0;linarith only[J,u4,u3,u5,x,u6,h.bi,h.cz,ut,ie,lm,m,g0x0,wax0,wax1,j,n,l0];linarith only[J,u4,u3,u5,x,u6,h.bi,h.cz,ut,ie,lm,m,g0x0,wax0,wax1,j,n,l0]
    ·rcases h.ubv high with ⟨j,n⟩|⟨j,n,t,l0⟩|⟨j,n,t,l0⟩|⟨j,n,t,l0,t0⟩|⟨j,n,t,l0,t0⟩;linarith only[J,u4,u3,u5,s,u6,h.bi,h.cz,v3,uv,av,lm,m,u9,g0x0,wax1,ge8,n];linarith only[J,u4,u3,u5,s,x,u6,h.bi,h.cz,ut,m,u9,g0x0,wax1,ge8,j,t,l0];linarith only[J,u4,u3,u5,s,h.bi,h.cz,ut,uv,ie,m,u9,high.w5,g0x0,wax1,ge8,j,l0];linarith only[J,u4,u3,u5,x,u6,h.bi,h.cz,ut,ie,lm,m,g0x0,wax1,ge8,j,n,l0];linarith only[J,u4,u3,u5,s,x,h.bi,h.cz,ut,ie,lm,m,g0x0,wax1,ge8,j,n,l0]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 g0x0 with j|⟨j,n⟩|j;linarith only[J,u3,u5,s,d,x,h.b0,h.so,h.cz,u1,ut,av,la,m,g0x0,g0x1,y,j];linarith only[J,u5,s,d,x,h.b0,h.so,h.cz,u1,ut,av,la,m,g0x0,g0x1,y,j,n];linarith only[J,u3,u5,s,u6,h.bi,h.cz,u8,v3,ut,av,lm,m,u9,g0x0,g0x1,y,j]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 g0x0 with j|⟨j,n,t⟩|j;linarith only[J,u3,u5,s,d,x,h.b0,h.so,h.cz,u1,ut,av,la,m,g0x0,g0x1,y,j];rcases h.vCases with l|⟨l,f0,m0,g0,a1,u0⟩;rcases h.uCases with o|⟨o,j0,q0,p0,x0⟩;obtain c0|c0:=ubS v4 (by decide) 511;linarith only[s,x,u6,v2,lm,g0x0,c0];rcases h.ueM high with ⟨d0,s0⟩|d0|⟨d0,s0,h1,i1⟩|⟨d0,s0,h1,i1⟩;obtain i0|i0:=h.byT74 0;exact q2 Afy 0 o d0 i0;obtain o0|o0:=ubS (ubj a) (by decide) 0;obtain r0|r0:=step53 r 1024;linarith only[J,d,x,h.bi,h.cz,u1,u9,g0x0,g0x1,y,j,n,t,o,c0,i0,r0];linarith only[J,s,d,h.bi,h.cz,u1,ay,m,g0x0,g0x1,y,j,n,t,l,o,i0,o0,r0];obtain r0|r0:=step53 k 1024;linarith only[J,s,h.b0,h.so,h.cz,u1,ya,lm,g0x0,g0x1,y,j,n,t,l,o,i0,o0,r0];linarith only[J,s,d,h.bi,h.cz,u1,ya,m,g0x0,g0x1,y,j,n,t,l,o,i0,o0,r0];rcases h.ubv high with ⟨i0,v0⟩|⟨i0,v0,e1,f1⟩|⟨i0,v0,e1,f1⟩|⟨i0,v0,e1,f1,j1⟩|⟨i0,v0,e1,f1,j1⟩;obtain o0|o0:=h.byT74 0;exact q2 Afy 0 o i0 o0;obtain r0|r0:=step53 r 1024;linarith only[J,d,x,h.bi,h.cz,u1,u9,g0x0,g0x1,y,j,n,t,o,c0,o0,r0];linarith only[J,s,d,h.bi,h.cz,u1,m,g0x0,g0x1,y,j,n,t,l,o,d0,o0,r0];obtain o0|o0:=step53 r 1024;linarith only[J,d,x,h.bi,h.cz,u1,u8,u9,g0x0,g0x1,y,j,n,t,o,c0,o0];linarith only[J,s,d,h.bi,h.cz,u1,u8,m,g0x0,g0x1,y,j,n,t,l,o,d0,o0];obtain o0|o0:=step53 k 1024;linarith only[x,h.b0,h.so,m,g0x0,j,c0,d0,v0,o0];linarith only[J,s,d,h.bi,h.cz,u1,u8,g0x0,g0x1,y,j,n,t,l,o,c0,o0];linarith only[x,ie,lm,m,d0,v0];linarith only[x,ie,lm,m,d0,v0];linarith only[J,d,h.bi,h.so,h.cz,u1,u8,m,g0x0,g0x1,y,j,n,t,l,o,s0,h1];obtain i0|i0:=ubS (ubj a) (by decide) 0;exact q2 Afy 3 ay s0 i0;obtain o0|o0:=step53 k 1024;obtain r0|r0:=step53 i 0;linarith only[x,h.b0,h.so,m,g0x0,j,s0,o0,r0];linarith only[J,s,h.b0,h.so,h.cz,u1,u8,g0x0,g0x1,y,j,n,t,l,o,c0,r0];linarith only[J,s,d,h.bi,h.cz,u1,u8,m,g0x0,g0x1,y,j,n,t,l,o,s0,o0];obtain c0|c0:=ubS v4 (by decide) 512;linarith only[s,x,u6,lm,g0x0,q0,c0];linarith only[J,s,d,h.b0,h.so,h.cz,u1,um,g0x0,g0x1,y,j,n,t,l,j0,c0];obtain o|o:=ubS v4 (by decide) 512;linarith only[s,u6,m,u9,g0x0,l,f0,o];linarith only[J,d,h.bi,h.cz,u8,v3,ie,m,g0x0,g0x1,y,j,n,t,l,f0,u0,o];linarith only[J,u3,u5,s,u6,h.bi,h.cz,u8,v3,ut,av,lm,m,u9,g0x0,g0x1,y,j]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[J,u3,u5,s,d,h.b0,h.so,h.cz,u1,ut,av,cm,lm,la,m,u9,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
