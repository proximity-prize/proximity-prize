import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
set_option Elab.async false
set_option linter.all false
noncomputable section
open ProximityPrize.SubmissionBinaryLower.uvB
namespace ProximityPrize.SubmissionBinaryLower.uAoX
noncomputable section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower.uAoX
open ProximityPrize.SubmissionBinaryLower.uAoX
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1 → q1
open ProximityPrize.SubmissionBinaryLower.FQ renaming f2 → q2


section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCgS:Rules53 .g 32 ⟨3042049818,2657061153,-2556555489,916938091,1175308079,-2092230170,-573584606,0,40516876,1326370706,0,6000,-613732856,100,55980389,0,43313034⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun J=>?_
  rcases cost with ⟨s,j,x0,m⟩|⟨s,j⟩|⟨s,j⟩|⟨s,j⟩|⟨s,j⟩;linarith only[J,h.q.hc,h.q.hi,l,h.bi,h.so,h.cz,re,ut,ezr,erz,s,j,m];linarith only[J,h.q.hc,h.q.hL,h.q.hi,l,h.bi,h.cz,un,ut,ezr,erz,hz.hw,s,j];linarith only[J,h.q.hc,h.q.hL,h.q.hi,l,h.bi,h.cz,un,ut,ezr,erz,hz.hw,s,j];linarith only[J,h.q.hc,h.q.hL,h.q.hi,l,h.bi,h.cz,re,ut,ur,ezr,erz,s,j];linarith only[J,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,ut,uk,ez,kwz,s,j]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.he.2
  have t:=h.q.hL
  have x:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun J=>?_
  rcases cost with ⟨s,m⟩|⟨s,m⟩|⟨s,m,x0⟩|⟨s,m,x0⟩|⟨s,m⟩;rcases hf with j|j;linarith only[J,t,n,x,h.q.hv.2,h.q.hK,h.bi,h.so,h.cz,ut,uv,cm,hg,m,j];linarith only[J,t,n,x,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,uk,cm,hg,m,j];rcases h.far1 hg more s with j|j;rcases hf with o|o;linarith only[J,t,n,x,h.b0,h.so,h.cz,um,ut,uv,cm,hg,s,m,o];obtain l|l:=step53 k 14;obtain y|y:=step53 i 0;linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,s,o,l,y];linarith only[J,t,n,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,cm,hg,s,m,o,y];rcases h.vCases with y|⟨y,o0,q0,p0,o1,d⟩;linarith only[J,t,n,x,h.q.ha,h.bi,h.cz,ut,av,cm,hg,s,m,o,l,y];linarith only[J,t,n,x,h.b0,h.so,h.cz,h.pay.pole.1,cm,hg,s,m,o,y,o0,d];linarith only[J,t,n,x,h.b0,h.so,h.cz,um,ut,uv,cm,gr,s,m,j];rcases id hp with j|⟨j,f0⟩|j;linarith only[s,j];linarith only[J,n,x,h.b0,h.so,h.cz,ut,uv,cm,ef,gr,her,s,x0,f0];linarith only[J,t,n,x,h.bi,h.cz,un,ut,uv,cm,gr,her,hw,x0,j];linarith only[J,t,n,x,h.q.hv.2,h.bi,h.cz,ut,uv,cm,gr,her,hw,s,x0];linarith only[J,t,n,x,h.q.hv.2,h.bi,h.cz,ut,uv,cm,gr,her,hw,s,m]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.hi
  have m:=h.q.he.2
  have n:=h.q.hc
  have s:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun J=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with j|j;linarith only[J,n,m,l,s,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,hk,hL,wax0,wax1,j];linarith only[J,n,m,l,h.b0,h.so,h.cz,um,ut,uv,hg,hk,hL,wax0,wax1,j];rcases nu with j|j;linarith only[J,n,m,l,s,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,hk,wax0,wax1,wax3,j];linarith only[J,n,m,l,h.b0,h.so,h.cz,um,ut,uv,hg,hk,wax0,wax1,wax3,j];rcases nu with j|j;linarith only[J,n,m,l,s,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,hk,wax0,wax1,wax3,j];linarith only[J,n,m,l,h.b0,h.so,h.cz,um,ut,uv,hg,hk,wax0,wax1,wax3,j];linarith only[J,n,l,h.b0,h.so,h.cz,re,ut,ur,ue,hk,rv,g0x0,wax0,wax2]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j;linarith only[J,m,l,s,h.q.ha,h.b0,h.so,h.cz,ut,av,cm,hk,hL,lmu,g0x0,y,j];linarith only[J,m,l,h.b0,h.so,h.cz,ut,uv,ue,cm,hs,rv,lmu,g0x0,y,j]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have n:=h.q.he.2
  have s:=h.q.hi
  have t:=h.q.hL
  have x:=h.q.hc
  have u0:=h.q.hv.1
  have u3:=h.pay.pole.1
  have u4:=h.q.ha
  have u6:=high.w2
  have v2:=h.q.he.1
  have v3:=h.q.hv.2
  have v4:=high.w5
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
   ·linarith only[u0,v3,u4,h.b0,h.so,hg,hw,m,wax0]
   ·linarith only[u0,v3,u4,h.b0,h.so,hg,hw,m,wax0]
   ·linarith only[J,x,n,u0,h.b0,h.so,h.cz,ut,av,hg,la,hw,m,wax0,wax1,wax2]
   ·rcases h.uCases with j|⟨j,f0,k0,m0,b1⟩;obtain o|o:=step53 r 29;linarith only[J,x,t,n,s,u0,h.b0,h.cz,u3,hg,la,m,wax0,wax1,j,o];linarith only[J,x,t,n,s,h.b0,h.so,h.cz,u3,hg,la,m,wax0,wax1,j,o];linarith only[J,x,t,n,s,u0,h.b0,h.so,h.cz,um,hg,m,wax0,wax1,f0,k0]
   ·linarith only[J,x,n,s,u0,h.b0,h.so,h.cz,ut,av,hg,la,m,wax0,wax1,wax3]
   ·rcases h.uCases with j|⟨j,f0,k0,m0,b1⟩;linarith only[J,x,t,n,s,u0,h.b0,h.so,h.cz,u3,hg,la,m,wax0,wax2,j];linarith only[J,x,t,n,s,u0,h.b0,h.so,h.cz,um,hg,m,wax0,wax2,f0,k0]
   ·rcases h.vCases with j|⟨j,f0,k0,m0,b1,h1⟩;rcases h.ubv high with ⟨o,d⟩|⟨o,d,l0,i0⟩|⟨o,d,l0,i0⟩|⟨o,d,l0,i0,z0⟩|⟨o,d,l0,i0,z0⟩;obtain l|l:=h.byT74 0;linarith only[J,x,n,s,h.bi,h.cz,av,lm,v4,g0x0,wax0,wax1,wax2,j,o,l];rcases h.cash67 with c0|⟨c0,o0⟩;exact q1 Afw 0 o c0;obtain e0|e0:=step53 r 21;linarith only[J,x,n,u0,u4,h.bi,h.cz,av,hg,lm,u6,wax0,wax1,wax2,l,e0];rcases h.uCases with d0|⟨d0,v0,f1,k1,l1⟩;linarith only[J,x,n,s,h.bi,h.cz,lm,m,g0x0,wax0,wax1,wax2,j,l,e0,d0];linarith only[J,x,n,s,h.bi,h.cz,um,lm,v4,g0x0,wax0,wax1,wax2,j,l,f1];obtain l|l:=h.byR74 10;linarith only[J,x,u0,v3,u4,h.bi,h.cz,ut,hg,lm,wax0,wax1,wax2,o,l0,l];linarith only[J,x,s,h.bi,h.cz,ut,m,g0x0,wax0,wax1,wax2,j,o,d,l0,l];obtain l|l:=step53 r 21;linarith only[n,u4,hg,lm,j,d,l];linarith only[J,x,n,s,h.bi,h.cz,ut,lm,m,g0x0,wax0,wax1,wax2,j,o,l];linarith only[J,x,v2,h.bi,h.cz,ut,ie,lm,m,g0x0,wax0,wax1,wax2,j,o,d];linarith only[J,x,v2,h.bi,h.cz,ut,ie,lm,m,g0x0,wax0,wax1,wax2,j,o,d];linarith only[J,x,n,s,h.bi,h.cz,u3,m,u6,g0x0,wax0,wax1,wax2,j,f0,h1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with j|⟨j,f0,k0,m0,b1,h1⟩;rcases h.ubv high with ⟨o,d⟩|⟨o,d,l0,i0⟩|⟨o,d,l0,i0⟩|⟨o,d,l0,i0,z0⟩|⟨o,d,l0,i0,z0⟩;obtain l|l:=h.byT74 0;linarith only[J,x,t,n,s,h.bi,h.cz,av,lm,v4,g0x0,wax0,y7,j,o,l];rcases h.cash67 with c0|⟨c0,o0⟩;exact q1 Afw 0 o c0;obtain e0|e0:=step53 r 21;linarith only[J,x,t,n,u0,u4,h.bi,h.cz,av,hg,lm,u6,wax0,y7,l,e0];rcases h.uCases with d0|⟨d0,v0,f1,k1,l1⟩;linarith only[J,x,t,n,s,h.bi,h.cz,lm,m,g0x0,wax0,y7,j,l,e0,d0];linarith only[J,x,t,n,s,h.bi,h.cz,um,lm,v4,g0x0,wax0,y7,j,l,f1];obtain l|l:=h.byR74 10;linarith only[J,x,t,u0,v3,u4,h.bi,h.cz,ut,hg,lm,wax0,y7,o,l0,l];linarith only[J,x,t,s,h.bi,h.cz,ut,m,g0x0,wax0,y7,j,o,d,l0,l];obtain l|l:=step53 r 21;linarith only[n,u4,hg,lm,j,d,l];linarith only[J,x,t,n,s,h.bi,h.cz,ut,lm,m,g0x0,wax0,y7,j,o,l];linarith only[J,x,t,v2,h.bi,h.cz,ut,ie,lm,m,g0x0,wax0,y7,j,o,d];linarith only[J,x,t,v2,h.bi,h.cz,ut,ie,lm,m,g0x0,wax0,y7,j,o,d];linarith only[J,x,t,n,s,h.bi,h.cz,u3,m,u6,g0x0,wax0,y7,j,f0,h1]
    ·linarith only[J,x,t,n,s,h.bi,h.cz,ut,uv,av,lm,m,u6,g0x0,wax1,ge8]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.vCases with j|⟨j,f0,k0,m0,b1,h1⟩;rcases h.uCases with o|⟨o,d,l0,i0,z0⟩;rcases hb2 g0x0 with l|⟨l,h0⟩|l;linarith only[J,t,n,s,u0,h.b0,h.so,h.cz,u3,la,m,g0x0,g0x1,y,o,l];linarith only[J,n,s,u0,h.b0,h.so,h.cz,u3,la,m,g0x0,g0x1,y,o,l,h0];rcases h.ubv high with ⟨c0,o0⟩|⟨c0,o0,q0,p0⟩|⟨c0,o0,q0,p0⟩|⟨c0,o0,q0,p0,o1⟩|⟨c0,o0,q0,p0,o1⟩;obtain e0|e0:=h.byT74 0;exact q2 Afy 0 o c0 e0;rcases h.cash67 with d0|⟨d0,v0⟩;exact q1 Afw 0 c0 d0;obtain j0|j0:=step53 k 45;linarith only[J,t,u4,h.bi,h.cz,lm,m,u6,g0x0,g0x1,y,j,o,l,e0,j0];linarith only[J,t,n,s,u4,h.bi,h.cz,lm,m,g0x0,g0x1,y,j,o,e0,j0];linarith only[J,t,s,u4,h.bi,h.cz,u3,lm,m,g0x0,g0x1,y,j,o,l,q0];obtain e0|e0:=step53 k 45;linarith only[n,lm,m,g0x0,j,l,o0,e0];linarith only[J,t,n,s,u4,h.bi,h.cz,u3,lm,m,g0x0,g0x1,y,j,o,e0];linarith only[J,t,v2,h.bi,h.cz,u3,ie,lm,m,g0x0,g0x1,y,j,o,l,o0];linarith only[J,t,v2,h.bi,h.cz,u3,ie,lm,m,g0x0,g0x1,y,j,o,l,o0];rcases hb2 g0x0 with l|⟨l,h0⟩|l;linarith only[J,t,n,s,u0,h.b0,h.so,h.cz,um,m,g0x0,g0x1,y,d,l0,l];linarith only[J,n,s,u0,h.b0,h.so,h.cz,um,m,g0x0,g0x1,y,d,l0,l,h0];linarith only[J,t,n,s,h.bi,h.cz,um,lm,v4,g0x0,g0x1,y,j,d,l0,l];rcases hb2 g0x0 with o|⟨o,d⟩|o;linarith only[J,t,n,s,h.b0,h.so,h.cz,u3,m,g0x0,g0x1,y,j,f0,h1,o];linarith only[J,n,s,h.b0,h.so,h.cz,u3,m,g0x0,g0x1,y,j,f0,h1,o,d];linarith only[J,t,n,s,h.bi,h.cz,u3,m,u6,g0x0,g0x1,y,j,f0,h1,o]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 g0x0 with j|⟨j,f0,k0⟩|j;linarith only[J,t,n,s,u0,h.b0,h.so,h.cz,ut,av,la,m,g0x0,g0x1,y,j];rcases h.vCases with o|⟨o,d,l0,i0,z0,g1⟩;rcases h.uCases with l|⟨l,h0,s0,t0,d1⟩;obtain c0|c0:=h.byR74 31;linarith only[n,u0,v3,u4,lm,g0x0,c0];linarith only[J,s,u4,h.b0,h.so,h.cz,u3,lm,g0x0,g0x1,y,j,f0,o,l,c0];linarith only[J,n,s,u0,h.b0,h.so,h.cz,um,m,g0x0,g0x1,y,j,f0,h0,s0];linarith only[J,n,s,h.bi,h.cz,u3,m,u6,g0x0,g0x1,y,j,f0,o,d,g1];linarith only[J,t,n,s,h.bi,h.cz,ut,uv,av,lm,m,u6,g0x0,g0x1,y,j]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[J,t,n,s,h.b0,h.so,h.cz,ut,av,lm,la,m,u6,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
