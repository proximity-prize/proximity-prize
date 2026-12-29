import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85AlignCore85
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85LocalWide71PriceProofP6463x341r1gen71
import ProximityPrize.SubmissionBinaryLower.Rates85OuterBand72
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
set_option Elab.async false
set_option linter.all false
noncomputable section
open ProximityPrize.SubmissionBinaryLower.uvB
namespace ProximityPrize.SubmissionBinaryLower.uAoU
noncomputable section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower.uAoU
open ProximityPrize.SubmissionBinaryLower.uAoU
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1 → q1
open ProximityPrize.SubmissionBinaryLower.FQ renaming f2 → q2
open ProximityPrize.SubmissionBinaryLower.FQ renaming f3 → q3
open ProximityPrize.SubmissionBinaryLower.FQ renaming f6 → q6
open ProximityPrize.SubmissionBinaryLower.FQ renaming f7 → q7
open ProximityPrize.SubmissionBinaryLower.FQ renaming f8 → q8
open ProximityPrize.SubmissionBinaryLower.FQ renaming f9 → q9

section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBRg:Rules53 .g 1024 ⟨157342055800228050187422318592,157342055800228050187422318592,-302225529968836953971723091968,-13062379834254186821135335824,242846172718786688900708041104,-229783792884532502079572705280,-13062379834254186821135335824,0,10577876933961377272133276743,-5614472067418659020800000,11667518102208095012941873152,17383253126266684910900391936,-131211549104811292095439555412,0,13129607050469806478058302328,8529079978857113355537686198,5900654049915956050569720834⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t:=h.q.hc
  have x:=h.q.hL
  have y:=h.q.hX
  have d:=h.q.hv.1
  have u0:=h.q.hv.2
  have u2:=h.q.hr
  have u3:=h.limit
  have u4:=h.q.he.1
  have u5:=hz.hw
  have u8:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun J=>?_
  rcases cost with ⟨m,n,v0,d1⟩|⟨m,n⟩|⟨m,n⟩|⟨m,n⟩|⟨m,n⟩;linarith only[J,re,ezr,t,m,h.q.hi,h.pay.pos,h.pay.pole.1,un,n,v0,d1];rcases h.noGPay with o|⟨o,d0⟩|o;exact q8 AfK 25 h.so u5 az o h.b0 d u0 u4 m;rcases h.cash67 with j|⟨j,h0⟩;exact q1 Afw 0 o j;linarith only[J,u8,u5,u2,ezr,av,t,erz,h0,d,u0,x,y,n,m];rcases h.ucJ with ⟨j,h0⟩|⟨j,h0⟩|⟨j,h0,q0,k0⟩|⟨j,h0,q0,k0⟩|⟨j,h0,q0,k0⟩|⟨j,h0,q0,k0⟩|⟨j,h0,q0,k0⟩;rcases h.cash67 with l|⟨l,l0⟩;exact q1 Afw 0 j l;linarith only[J,o,u5,u0,az,d,t,l0,erz,ezr,av,x,y,n,m];linarith only[J,o,u3,ez,u2,u0,t,h0,j,ut,x,y,n,d,m];rcases h.ucM with l|l|l|l|⟨l,l0⟩|l|l|l;exact q1 Afw 0 l j;exact q3 AfA 1 l h0;linarith only[J,k0,ez,ezr,u0,t,u5,d,h.pay.pole.1,ut,x,y,n,l,m];obtain s|s:=step53 a 343;obtain e0|e0:=step53 r 170;linarith only[J,l,erz,u0,t,u5,u4,e0,j,ut,x,y,n,u3,m];linarith only[J,l,erz,s,t,d,u4,u0,j,ut,x,y,n,e0,m];linarith only[J,erz,u8,ez,u4,d,t,s,j,ut,x,y,n,u3,m];linarith only[J,l,u2,u0,t,ezr,u3,l0,j,ut,x,y,n,d,m];linarith only[J,l,u0,u2,d,t,q0,u4,j,ut,x,y,n,erz,m];linarith only[J,l,u0,u3,u2,t,u4,erz,ezr,ut,x,y,n,d,m];linarith only[J,l,u2,u3,erz,u0,t,u4,d,ut,x,y,n,ezr,m];rcases h.zero67 with l|l|l|⟨l,l0⟩|l|l|l;exact q1 Afw 0 l j;exact q3 AfA 0 h0 l;linarith only[J,k0,u4,ez,u3,t,d,l,erz,j,ut,x,y,n,m];linarith only[J,u3,l0,u2,erz,t,d,u4,ez,j,ut,x,y,n,m];linarith only[J,k0,l,erz,t,j,u0,u4,d,ut,x,y,n,u2,m];linarith only[J,l,erz,u4,d,t,u3,ez,j,ut,x,y,n,u2,m];linarith only[J,l,erz,u3,u4,t,j,u0,d,ut,x,y,n,u2,m];linarith only[J,k0,u0,ez,d,t,erz,q0,j,ut,x,y,n,u2,m];rcases h.zero67 with l|l|l|⟨l,l0⟩|l|l|l;exact q1 Afw 0 l j;exact q3 AfA 1 l h0;linarith only[J,k0,d,u4,t,u0,l,erz,j,ut,x,y,n,u3,m];linarith only[J,l0,u0,l,u4,t,u2,ezr,d,ut,x,y,n,u3,m];linarith only[J,k0,l,u4,u2,t,erz,u0,u5,j,ut,x,y,n,m];linarith only[J,l,u2,d,u0,t,erz,u3,u5,j,ut,x,y,n,m];linarith only[J,l,u2,u3,d,t,erz,u0,u5,j,ut,x,y,n,m];rcases h.zero67 with l|l|l|⟨l,l0⟩|l|l|l;exact q1 Afw 0 l j;exact q3 AfA 1 l h0;linarith only[J,k0,d,u4,t,u0,l,erz,j,ut,x,y,n,u3,m];linarith only[J,u3,l0,u4,l,u2,t,ezr,u0,d,ut,x,y,n,m];linarith only[J,k0,l,u5,u2,t,erz,u0,j,ut,x,y,n,u4,m];linarith only[J,l,u0,u5,u2,t,erz,u3,j,ut,x,y,n,d,m];linarith only[J,l,u5,u3,u2,t,erz,u0,j,ut,x,y,n,d,m];rcases h.noGPay with o|⟨o,d0⟩|o;exact q8 AfM 10 h.so u5 az o h.b0 d u0 u4 m;rcases h.cash67 with j|⟨j,h0⟩;exact q1 Afw 0 o j;linarith only[J,u8,u5,u2,ezr,av,t,erz,h0,d,u0,x,y,n,m];rcases h.ucJ with ⟨j,h0⟩|⟨j,h0⟩|⟨j,h0,q0,k0⟩|⟨j,h0,q0,k0⟩|⟨j,h0,q0,k0⟩|⟨j,h0,q0,k0⟩|⟨j,h0,q0,k0⟩;linarith only[J,h0,u5,ez,az,u2,t,d,u0,o,x,y,n,ezr,m];linarith only[J,o,u3,ez,u2,u0,t,h0,j,ut,x,y,n,d,m];linarith only[J,k0,erz,d,u0,t,u5,u3,j,ut,x,y,n,o,m];linarith only[J,k0,ezr,ez,o,t,u2,u0,d,ut,x,y,n,u3,m];linarith only[J,k0,u0,ez,d,t,erz,q0,j,ut,x,y,n,u2,m];linarith only[J,k0,o,ez,d,t,u2,u0,j,ut,x,y,n,u3,m];linarith only[J,k0,o,ez,d,t,u2,u0,j,ut,x,y,n,u3,m];rcases h.noGPay with o|⟨o,d0⟩|o;exact q8 AfM 11 h.so u5 az o h.b0 d u0 u4 m;rcases h.cash67 with j|⟨j,h0⟩;exact q1 Afw 0 o j;linarith only[J,u8,u5,u2,ezr,av,t,erz,h0,d,u0,x,y,n,m];linarith only[J,o,u2,ez,az,u5,t,d,u0,ut,x,y,n,ezr,m];linarith only[J,ez,kwz,t,h.q.hi,h.pay.pos,uv,ut,x,y,n,h.q.he.2,m]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.he.2
  have t:=h.q.hL
  have x:=h.q.hX
  have y:=h.q.hv.1
  have d:=h.q.hv.2
  have u3:=h.pay.floor
  have u4:=h.q.hK
  have u6:=h.q.hc
  have u8:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun J=>?_
  rcases cost with ⟨c0,m⟩|⟨c0,m⟩|⟨c0,m,v0⟩|⟨c0,m,v0⟩|⟨c0,m⟩;rcases h.fix with o|⟨o,d0,f0⟩;rcases hf with j|j;obtain l|l:=step53 p 40909;obtain s|s:=step53 w (-10246);exact q7 AfI 13 y h.q.ha u3 l ie d u4 s;obtain e0|e0:=ubV hb0 (by decide) (-49);linarith only[J,cm,u3,n,u4,ie,j,av,y,s,uk,ut,t,x,m,e0];linarith only[J,y,j,n,u4,u3,u6,av,d,e0,o,ut,t,x,m,hg];rcases h.bucket hg with s|⟨s,n0⟩|⟨s,n0⟩|⟨s,n0⟩;obtain e0|e0:=step53 w (-10246);obtain g0|g0:=step53 p 40913;obtain i0|i0:=step53 r 2047;exact q8 AfM 12 u4 i0 lf d y e0 uk g0 o;linarith only[J,h.q.ha,cm,u3,n,ie,s,av,i0,y,uk,ut,t,x,m,g0];obtain i0|i0:=step53 w (-10247);obtain m0|m0:=step53 p 40920;obtain o0|o0:=ubV hb0 (by decide) (-49);linarith only[J,m0,d,u4,uk,n,s,y,u3,cm,av,ut,t,x,m,o0];linarith only[y,lf,ut,d,o0,i0,o,m0];obtain o0|o0:=step53 w (-10248);obtain s0|s0:=ubV hb0 (by decide) (-49);linarith only[J,lf,y,o,n,ie,s,av,u3,cm,uk,ut,t,x,m,s0];linarith only[J,y,j,n,lf,ut,d,u6,s0,hg,o0,o,t,x,m];rcases h.vCases with s0|⟨s0,n2,o2,p2,r2,s2⟩;obtain t0|t0:=ubV hb0 (by decide) (-49);linarith only[J,m0,o0,u4,s0,n,s,d,cm,uk,ut,t,x,m,t0];linarith only[J,y,j,n,lf,ut,d,u6,t0,hg,i0,o,t,x,m];linarith only[J,j,n,lf,cm,d,u4,s0,i0,uv,o,t,x,m,s];rcases h.vCases with m0|⟨m0,x1,e2,f2,z1,g2⟩;obtain o0|o0:=ubV hb0 (by decide) (-49);linarith only[J,g0,i0,u4,m0,n,s,d,cm,uk,ut,t,x,m,o0];linarith only[J,y,j,n,lf,ut,d,u6,o0,hg,e0,o,t,x,m];linarith only[J,u4,n,lf,j,d,s,m0,e0,uv,o,t,x,m,cm];rcases h.vCases with g0|⟨g0,u0,b1,i1,a2,t2⟩;obtain i0|i0:=ubV hb0 (by decide) (-49);linarith only[J,l,d,g0,u4,n,s,e0,cm,uk,ut,t,x,m,i0];linarith only[J,j,n,i0,g0,u6,d,hg,o,ut,t,x,m,l];linarith only[J,u0,j,n,o,u3,u6,g0,d,hg,uk,ut,t,x,m,lf];linarith only[J,y,n0,n,u4,ie,j,u3,av,s,o,ut,t,x,m,lf];linarith only[J,y,n0,n,u4,ie,j,u3,av,s,o,ut,t,x,m,lf];linarith only[J,y,n,u4,ie,n0,j,u3,av,s,o,ut,t,x,m,lf];linarith only[J,c0,j,n,h.so,h.q.ha,u6,h.b0,h.q.hi,av,u8,h.pay.pole.1,un,t,x,m,hg];rcases hf with j|j;linarith only[J,n,j,f0,uk,y,u3,u6,d,u8,av,t,x,m,um,hg];linarith only[J,n,j,h.so,c0,y,o,u6,h.b0,av,h.q.hi,u8,un,t,x,m,hg];rcases hf with o|o;linarith only[J,c0,d,h.q.hi,u6,n,o,u8,uv,ut,t,x,m,hg];linarith only[J,h.so,c0,n,y,h.q.hi,u6,h.b0,av,o,u8,h.pay.pole.1,un,t,x,m,hg];linarith only[J,u8,ie,n,her,gr,cm,h.q.hi,uv,ut,t,x,v0,c0];linarith only[J,hw,u3,ie,av,n,her,gr,ut,cm,uv,t,x,v0,y,c0];linarith only[J,hw,u3,ie,av,n,her,gr,uv,cm,ut,t,x,m,y,c0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.he.2
  have n:=h.pay.pos
  have x:=h.q.hi
  have d:=h.q.hc
  have u0:=h.pay.pole.1
  have u1:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun J=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with o|o;linarith only[J,hk,x,h.so,h.q.ha,o,d,h.b0,m,av,n,u0,un,wax0,hX,wax1,lmu,hg];linarith only[J,hk,u1,x,o,d,m,n,uv,ut,wax0,hX,wax1,lmu,hg]
   ·rcases nu with o|o;linarith only[J,hk,x,h.so,h.q.ha,o,d,h.b0,m,av,n,u0,un,wax3,wax0,hg,xmu,wax1];linarith only[J,hk,u1,x,o,d,m,n,uv,ut,wax3,wax0,hg,xmu,wax1]
   ·rcases nu with o|o;linarith only[J,hk,x,h.so,h.q.ha,wax0,d,h.b0,m,av,n,u0,un,hg,o,xmu,lmu,wax3];linarith only[J,hk,u1,x,wax0,d,m,n,uv,ut,hg,o,xmu,lmu,wax3]
   ·rcases nu with o|o
    ·linarith only[J,hk,x,h.so,rv,o,d,h.b0,m,av,n,u0,un,re,hg,xmu,lmu,wax2]
    ·rcases h.vCases with j|⟨j,h0,q0,k0,j1,s1⟩
     ·rcases h.fix with l|⟨l,l0,y0⟩;linarith only[J,hk,l,j,g0x0,m,n,ue,ut,wax1,cm,wax0,re,wax2];rcases h.cash67 with s|⟨s,n0⟩;exact q1 Afw 0 l s;rcases h.uCases with e0|⟨e0,p0,x0,z0,g1⟩;linarith only[J,hk,j,x,m,g0x0,l,n,e0,wax1,cm,wax0,re,wax2];linarith only[J,ur,hk,m,x0,u1,g0x0,uv,n0,n,wax1,cm,wax0,uk,e0,wax2]
     ·have vr:=hv j
      rcases uca nuq with l|⟨l,l0⟩;linarith only[J,hk,u1,o,g0x0,x,m,n,uv,ut,wax1,cm,wax0,l,wax2];obtain s|s:=h.byR74 0;exact q2 Afy 8 vr m s;linarith only[J,s,ie,x,m,g0x0,n,uv,ut,wax1,cm,wax0,hk,wax2]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with o|o;linarith only[J,hk,x,h.so,h.q.ha,o,av,h.b0,m,cm,n,u0,un,y,hX,xmu,lmu,g0x0];linarith only[J,hk,x,o,m,cm,n,uv,ut,y,rv,xmu,lmu,ue,g0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have n:=h.q.he.2
  have t:=h.q.hX
  have u0:=h.q.hv.2
  have u3:=h.q.hv.1
  have u4:=h.q.hL
  have u6:=h.q.ha
  have u7:=h.pay.floor
  have u8:=high.w2
  have u9:=h.pay.pole.1
  have v0:=h.pay.pos
  have v7:=high.w5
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
   ·exact q8 AfK 26 hw m h.b0 u0 u3 h.so u6 wax0 hg
   ·exact q8 AfK 27 u3 u6 u0 wax0 h.b0 hw h.so m hg
   ·linarith only[J,av,un,u9,la,n,h.q.hc,h.b0,u0,hg,m,v0,wax1,t,wax2,wax0]
   ·linarith only[J,n,m,av,h.so,la,h.q.hc,h.b0,v0,hg,u9,un,u4,t,wax1,wax0]
   ·linarith only[J,h.b0,m,h.so,la,h.q.hc,n,v0,hg,av,u9,un,wax1,wax2,wax3,wax0]
   ·obtain o|o:=h.byR74 358;rcases h.vCases with j|⟨j,h0,q0,k0,j1,s1⟩;obtain l|l:=h.byR74 357;linarith only[u0,u3,h.so,n,u6,m,h.b0,hg,l,wax0];linarith only[J,la,m,hg,u6,l,h.q.hc,h.b0,n,ut,v0,av,j,u4,wax1,wax2,wax0];linarith only[k0,h0,m,n,hg,o,wax0];linarith only[J,cm,g0x0,n,o,v0,uv,h.q.hi,u0,ut,u4,wax1,wax2,wax0]
   ·rcases h.ubv high with ⟨o,x⟩|⟨o,x,f0,d⟩|⟨o,x,f0,d⟩|⟨o,x,f0,d,h1⟩|⟨o,x,f0,d,h1⟩;rcases h.cash67 with j|⟨j,h0⟩;exact q1 Afw 0 o j;obtain l|l:=h.byR74 340;linarith only[hg,u6,u0,u3,l,lm,n];rcases h.uCases with s|⟨s,n0,c1,e1,k1⟩;rcases h.vCases with e0|⟨e0,p0,x0,z0,g1,u1⟩;obtain g0|g0:=step53 T 1379;obtain i0|i0:=step53 p 1295;obtain m0|m0:=step53 k 852;linarith only[ie,lm,m0,m,g0x0,u3,u0,wax0];linarith only[J,m0,i0,g0,n,m,g0x0,h0,cm,u7,s,wax1,t,wax2,wax0,e0];obtain m0|m0:=h.byT74 344;obtain o0|o0:=step53 a 0;obtain s0|s0:=h.byT74 343;obtain t0|t0:=step53 r 682;linarith only[ie,u3,hg,t0,u6,lm,l];linarith only[J,s0,h.q.hi,l,t0,o0,m,g0x0,h0,cm,e0,av,wax1,t,wax2,wax0];obtain t0|t0:=step53 r 682;linarith only[hg,l,ie,u3,lm,t0,u6];linarith only[J,t0,s0,n,cm,o0,m,g0x0,av,h0,un,u7,wax1,t,wax2,wax0];obtain s0|s0:=step53 e 0;linarith only[J,u7,s0,ie,lm,m,g0x0,o0,h0,cm,e0,s,wax1,t,wax2,wax0];obtain t0|t0:=step53 i 0;linarith only[J,u7,t0,e0,lm,m,g0x0,n,h0,cm,o0,s,wax1,t,wax2,wax0];obtain w0|w0:=step53 k 852;linarith only[lm,ie,u3,w0,m,g0x0,u0,wax0];linarith only[J,g0x0,l,w0,wax0,m,m0,u0,h0,t0,s,wax1,t,wax2,n,cm];linarith only[m0,g0,un];obtain i0|i0:=step53 k 852;linarith only[u3,ie,lm,m,g0x0,i0,u0,wax0];obtain m0|m0:=step53 i 0;linarith only[J,s,g0,cm,e0,u6,m,m0,l,g0x0,u7,lm,wax1,t,wax2,wax0];obtain o0|o0:=step53 T 1383;obtain s0|s0:=h.byT74 345;linarith only[J,i0,s0,cm,l,m,g0x0,e0,h0,m0,n,wax1,t,wax2,s,wax0];linarith only[un,o0,s0];linarith only[J,i0,u0,cm,l,m,g0x0,e0,o0,u7,n,wax1,t,wax2,s,wax0];exact q1 Afw 0 o g1;obtain e0|e0:=h.byR74 341;linarith only[u0,hg,c1,u3,e0,lm,n];linarith only[J,u7,cm,uv,m,g0x0,e0,h0,n,u3,v7,wax1,t,wax2,ie,wax0];obtain j|j:=h.byR74 340;linarith only[u3,u0,u6,lm,hg,n,j];obtain l|l:=step53 p 3358;linarith only[J,d,n,u0,u3,m,g0x0,x,cm,o,ut,wax1,t,wax2,l,wax0];rcases h.vCases with s|⟨s,n0,c1,e1,k1,r1⟩;obtain e0|e0:=step53 a 0;linarith only[J,d,m,lm,av,e0,j,g0x0,cm,ie,u9,un,wax1,t,wax2,wax0];obtain g0|g0:=step53 k 853;linarith only[J,n,u0,g0,cm,x,g0x0,e0,l,f0,o,ut,wax1,t,wax2,wax0];linarith only[J,d,m,u0,s,g0,cm,g0x0,e0,n,o,ut,wax1,t,wax2,wax0];linarith only[J,d,m,cm,s,u8,g0x0,u0,n,uv,ut,wax1,t,wax2,n0,wax0];rcases h.vCases with j|⟨j,h0,q0,k0,j1,s1⟩;rcases h.ueM high with ⟨l,l0⟩|l|⟨l,l0,y0,r0⟩|⟨l,l0,y0,r0⟩;exact q1 Afw 0 l o;obtain s|s:=step53 i 0;linarith only[J,d,s,cm,lm,g0x0,j,n,m,o,ut,wax1,t,wax2,l,wax0];linarith only[j,n,x,s];linarith only[J,j,cm,r0,m,x,g0x0,n,y0,o,ut,wax1,t,wax2,l0,wax0];linarith only[J,r0,cm,v7,lm,g0x0,n,x,j,o,ut,wax1,t,wax2,m,wax0];exact q6 AfG 1 h.q.hi f0 u8 n j h0;linarith only[J,d,u3,n,m,lm,g0x0,x,cm,o,ut,wax1,t,wax2,ie,wax0];linarith only[J,d,n,cm,x,m,g0x0,u3,lm,o,ut,wax1,t,wax2,ie,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨o,x⟩|⟨o,x,f0,d⟩|⟨o,x,f0,d⟩|⟨o,x,f0,d,h1⟩|⟨o,x,f0,d,h1⟩;rcases h.cash67 with j|⟨j,h0⟩;exact q1 Afw 0 o j;linarith only[J,u7,cm,u3,ie,m,g0x0,n,h0,u8,av,lm,u4,t,y7,wax0];linarith only[J,d,m,u0,x,u6,f0,g0x0,cm,n,o,ut,u4,t,y7,wax0];linarith only[J,d,u0,cm,v7,u8,g0x0,n,lm,o,ut,u4,t,y7,m,wax0];linarith only[J,d,u3,n,m,lm,g0x0,x,cm,o,ut,u4,t,y7,ie,wax0];linarith only[J,d,u3,cm,x,n,g0x0,m,lm,o,ut,u4,t,y7,ie,wax0]
    ·rcases h.ubv high with ⟨o,x⟩|⟨o,x,f0,d⟩|⟨o,x,f0,d⟩|⟨o,x,f0,d,h1⟩|⟨o,x,f0,d,h1⟩;rcases h.cash67 with j|⟨j,h0⟩;exact q1 Afw 0 o j;linarith only[J,u7,cm,u3,ie,m,g0x0,n,h0,u8,av,lm,u4,t,wax1,ge8];linarith only[J,d,m,u0,x,u6,f0,g0x0,cm,n,av,ut,u4,t,wax1,ge8];linarith only[J,d,n,cm,v7,u0,g0x0,u8,lm,o,ut,u4,t,wax1,m,ge8];linarith only[J,d,lm,n,m,x,g0x0,u3,cm,o,ut,u4,t,wax1,ie,ge8];linarith only[J,d,u3,cm,x,n,g0x0,m,lm,o,ut,u4,t,wax1,ie,ge8]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 g0x0 with o|⟨o,x⟩|o;linarith only[J,av,m,la,g0x1,o,h.b0,n,h.so,v0,u9,un,u4,t,y,g0x0];linarith only[J,h.so,av,g0x1,m,la,h.b0,v0,g0x0,n,u9,un,x,t,y,o];rcases h.ubv high with ⟨j,h0⟩|⟨j,h0,q0,k0⟩|⟨j,h0,q0,k0⟩|⟨j,h0,q0,k0,j1⟩|⟨j,h0,q0,k0,j1⟩;rcases h.cash67 with l|⟨l,l0⟩;exact q1 Afw 0 j l;obtain s|s:=h.byT74 174;linarith only[J,u7,g0x1,s,ie,m,g0x0,n,l0,u8,lm,av,u4,t,y,o];linarith only[J,m,g0x1,u3,g0x0,u6,u0,n,o,s,av,u7,u4,t,y,lm];obtain l|l:=step53 p 1653;linarith only[J,k0,u3,u0,g0x1,l,m,h0,g0x0,n,j,ut,u4,t,y,o];rcases h.vCases with s|⟨s,n0,c1,e1,k1,r1⟩;obtain e0|e0:=step53 k 1450;linarith only[J,n,s,g0x1,q0,l,e0,g0x0,m,u9,av,un,u4,t,y,u0];linarith only[J,k0,s,u0,g0x1,u6,e0,g0x0,n,m,j,ut,u4,t,y,lm];linarith only[J,k0,s,g0x0,g0x1,u8,n,m,u0,uv,ut,u4,t,y,n0,o];rcases h.vCases with l|⟨l,l0,y0,r0,t1,v1⟩;linarith only[J,k0,g0x1,g0x0,v7,lm,n,h0,l,j,ut,u4,t,y,m,o];exact q6 AfG 18 q0 h.q.hi u8 n l l0;linarith only[J,k0,u3,n,m,lm,h0,g0x1,g0x0,j,ut,u4,t,y,ie,o];linarith only[J,k0,g0x1,g0x0,h0,m,n,u3,lm,j,ut,u4,t,y,ie,o]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 g0x0 with o|⟨o,x,f0⟩|o;linarith only[J,av,g0x1,la,o,m,h.b0,n,h.so,v0,u9,un,u4,t,y,g0x0];linarith only[J,v0,g0x1,av,la,m,u8,h.b0,n,g0x0,u9,un,x,f0,y,o];linarith only[J,o,g0x0,u3,u0,n,m,u7,av,cm,u8,lm,ut,u4,t,y]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[J,av,m,u7,u8,g0x1,lm,n,u9,v0,h.q.hi,un,u4,t,y,g0x0]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end



section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBRi:MixRules62 .aux 256 ⟨1274143165875716241897211328318789488698981726208,1274143165875716241897211328318789488698981726208,-4265196694009186284983336380302011823406233903104,656428261200798310581081821796721962334426317840,1476170085803794831910586368354283949368690633712,-2132598347004593142491668190151005911703116951552,-6423320897115200384140037985431215980367356912,0,297988373568568793144666034815220549097436543261,5269161013738823471952116864054944071459153255936,73487338245333981576322316518442636669416163840,132277208841601166837380169733196746004949094912,-1297500257561420015493455576377118000612155757080,201333377192061601663721145148560655875524220986,100134730036994817465331099099059557805747547540,141174735077675552266931344473663668688930731482,2471924035835413150601515722017928824769133466⟩ 30079321057193024698394900337448493593296744752:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x:=h.q.hc
  have y:=h.q.hL
  have u2:=h.q.hX
  have u3:=h.q.hv.2
  have u4:=h.q.he.1
  have u6:=h.q.hv.1
  have u7:=h.q.hi
  have u8:=h.q.hr
  have u9:=h.pay.pole.1
  have v1:=h.pay.pos
  have v2:=h.limit
  have v3:=hz.hw
  have v4:=h.q.he.2
  have v5:=h.pay.floor
  have v6:=h.q.hp
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun J=>?_
  rcases cost with ⟨t,n,v0,d1⟩|⟨t,n⟩|⟨t,n⟩|⟨t,n⟩|⟨t,n⟩
  ·have mixZ:=uo5 (by decide) t mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨o,m,f0,j0⟩|⟨o,m,f0,j0,h1⟩;linarith only[J,u7,t,erz,ezr,x,v1,u9,un,h.cz,n,v0,d1,j0];linarith only[J,u7,t,erz,ezr,x,v1,u9,un,n,v0,d1,h1,j0]
  ·have mixZ:=ukU (by decide) t mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨o,m⟩|⟨o,m,f0⟩
   ·rcases h.noGPay with j|⟨j,h0⟩|j
    ·linarith only[h.so,v3,u4,az,j,h.b0,u6,u3,t]
    ·rcases h.cash67 with l|⟨l,l0⟩;exact q1 Afw 0 j l;linarith only[J,v5,v3,u8,ezr,u3,x,erz,l0,u6,av,h.cz,y,u2,n,m,t]
    ·rcases h.ucJ with ⟨l,l0⟩|⟨l,l0⟩|⟨l,l0,y0,r0⟩|⟨l,l0,y0,r0⟩|⟨l,l0,y0,r0⟩|⟨l,l0,y0,r0⟩|⟨l,l0,y0,r0⟩
     ·rcases h.cash67 with s|⟨s,n0⟩;exact q1 Afw 0 l s;linarith only[J,j,v3,az,av,x,n0,erz,u3,ezr,h.cz,y,u2,n,m,u6,t]
     ·linarith only[J,j,v2,ez,ezr,u3,x,l0,u9,h.cz,y,u2,n,m,u7,t]
     ·rcases h.ucM with s|s|s|s|⟨s,n0⟩|s|s|s;exact q1 Afw 0 s l;exact q3 AfA 1 s l0;linarith only[J,r0,ezr,u4,u3,x,v3,y0,u9,un,h.cz,y,u2,n,m,s,t];linarith only[J,s,erz,u3,x,v3,u4,l,ut,h.cz,y,u2,n,m,v2,t];linarith only[J,s,erz,u3,x,ezr,v2,n0,u9,un,h.cz,y,u2,n,m,u4,t];linarith only[J,s,u3,u6,ezr,y0,x,erz,u4,l,ut,h.cz,y,u2,n,m,t];linarith only[J,s,u3,v2,u8,x,u4,erz,ezr,ut,h.cz,y,u2,n,m,u6,t];linarith only[J,s,u3,v2,erz,u6,x,u4,u9,h.cz,y,u2,n,m,ezr,t]
     ·rcases h.vCases with s|⟨s,n0,c1,e1,k1,r1⟩
      ·rcases h.ufO l l0 with ⟨d,alignedPay⟩|⟨⟨d,p0⟩,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩;rcases alignedPay with g0|g0;linarith only[J,r0,u8,u4,u3,x,ezr,d,u9,un,h.cz,y,u2,n,m,g0,t];linarith only[J,g0,u6,u3,x,erz,v2,l,ut,h.cz,y,u2,n,m,u4,t];rcases alignedPay with g0|⟨g0,u0⟩;linarith only[J,r0,p0,u4,u8,x,ezr,u3,u9,un,h.cz,y,u2,n,m,g0,t];linarith only[J,g0,u0,v2,u8,x,s,u3,l,ut,h.cz,y,u2,n,m,re,t];linarith only[J,r0,d,u4,x,ezr,u8,erz,u9,u6,h.cz,y,u2,n,m,u3,t];rcases alignedPay with g0|g0;linarith only[J,d,u8,u4,u3,x,ezr,r0,u9,un,h.cz,y,u2,n,m,g0,t];linarith only[J,g0,erz,u3,x,u6,v2,u4,l,ut,h.cz,y,u2,n,m,u8,t];rcases alignedPay with g0|g0;linarith only[J,d,u8,r0,u4,x,ezr,u3,u9,un,h.cz,y,u2,n,m,g0,t];linarith only[J,g0,erz,v2,u4,x,u6,u3,l,ut,h.cz,y,u2,n,m,u8,t]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv s
       linarith only[J,r0,vr,ez,j,x,u7,u3,uv,ut,h.cz,y,u2,n,m,n0,t]
     ·linarith only[J,r0,u3,l,y0,x,erz,ez,u6,ut,h.cz,y,u2,n,m,u8,t]
     ·rcases h.vCases with s|⟨s,n0,c1,e1,k1,r1⟩
      ·rcases h.ufO l l0 with ⟨d,alignedPay⟩|⟨⟨d,p0⟩,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩;rcases alignedPay with g0|g0;linarith only[J,r0,u8,u4,x,ezr,d,erz,un,u9,h.cz,y,u2,n,m,g0,t];linarith only[J,g0,u4,u6,x,u3,v2,l,ut,h.cz,y,u2,n,m,erz,t];rcases alignedPay with g0|⟨g0,u0⟩;linarith only[J,p0,u3,d,u4,x,u8,ezr,u9,un,h.cz,y,u2,n,m,g0,t];linarith only[J,u0,u3,g0,u4,x,erz,ezr,u9,un,h.cz,y,u2,n,m,v2,t];linarith only[J,r0,d,u4,u8,x,erz,u3,v3,l,ut,h.cz,y,u2,n,m,t];rcases alignedPay with g0|g0;linarith only[J,d,u8,u4,u3,x,ezr,r0,u9,un,h.cz,y,u2,n,m,g0,t];linarith only[J,g0,u8,u4,u3,x,erz,v2,v3,l,ut,h.cz,y,u2,n,m,t];rcases alignedPay with g0|g0;linarith only[J,d,u8,u4,ezr,x,r0,u3,u9,un,h.cz,y,u2,n,m,g0,t];linarith only[J,g0,u8,v2,u4,x,erz,u3,v3,l,ut,h.cz,y,u2,n,m,t]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv s
       rcases h.zero67 with d|d|d|⟨d,p0⟩|d|d|d;exact q1 Afw 0 d l;exact q3 AfA 1 d l0;linarith only[J,r0,u7,s,ezr,x,vr,d,un,u9,h.cz,y,u2,n,m,n0,t];linarith only[J,r0,p0,vr,ez,x,u7,u4,uv,ut,h.cz,y,u2,n,m,n0,t];linarith only[J,r0,d,ez,vr,x,u7,u3,uv,ut,h.cz,y,u2,n,m,n0,t];linarith only[J,d,vr,ez,u3,x,u7,r0,uv,ut,h.cz,y,u2,n,m,n0,t];linarith only[J,d,vr,ez,u7,x,r0,u3,uv,ut,h.cz,y,u2,n,m,n0,t]
     ·rcases h.vCases with s|⟨s,n0,c1,e1,k1,r1⟩
      ·rcases h.ufO l l0 with ⟨d,alignedPay⟩|⟨⟨d,p0⟩,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩|⟨d,alignedPay⟩;rcases alignedPay with g0|g0;linarith only[J,r0,u8,u4,x,erz,d,un,u9,ezr,h.cz,y,u2,n,m,g0,t];linarith only[J,g0,u4,u6,x,u3,v2,l,ut,h.cz,y,u2,n,m,erz,t];rcases alignedPay with g0|⟨g0,u0⟩;linarith only[J,r0,p0,u4,u8,x,ezr,u3,u9,un,h.cz,y,u2,n,m,g0,t];linarith only[J,u0,u4,g0,erz,x,ezr,u3,u9,un,h.cz,y,u2,n,m,v2,t];linarith only[J,r0,d,v3,u8,x,erz,u3,l,ut,h.cz,y,u2,n,m,u4,t];rcases alignedPay with g0|g0;linarith only[J,d,u3,u4,u8,x,ezr,r0,u9,un,h.cz,y,u2,n,m,g0,t];linarith only[J,g0,u3,v3,u8,x,erz,v2,l,ut,h.cz,y,u2,n,m,u4,t];rcases alignedPay with g0|g0;linarith only[J,d,ezr,u4,u8,x,r0,u3,u9,un,h.cz,y,u2,n,m,g0,t];linarith only[J,g0,erz,u4,u8,x,v2,u3,l,ut,h.cz,y,u2,n,m,v3,t]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv s
       rcases h.zero67 with d|d|d|⟨d,p0⟩|d|d|d;exact q1 Afw 0 d l;exact q3 AfA 1 d l0;linarith only[J,r0,u7,u4,ezr,x,vr,d,un,u9,h.cz,y,u2,n,m,n0,t];linarith only[J,r0,p0,vr,ez,x,u7,u4,uv,ut,h.cz,y,u2,n,m,n0,t];linarith only[J,r0,d,ez,vr,x,u7,u3,uv,ut,h.cz,y,u2,n,m,n0,t];linarith only[J,d,u3,ez,vr,x,u7,r0,uv,ut,h.cz,y,u2,n,m,n0,t];linarith only[J,d,u7,ez,vr,x,r0,u3,uv,ut,h.cz,y,u2,n,m,n0,t]
   ·rcases h.noGPay with j|⟨j,h0⟩|j;linarith only[v3,u4,az,j,h.b0,u6,u3,h.so,t];rcases h.cash67 with l|⟨l,l0⟩;exact q1 Afw 0 j l;linarith only[J,m,v3,u8,ezr,u3,x,erz,l0,u6,av,v5,y,u2,n,f0,t];linarith only[J,m,u8,ez,az,v3,x,u6,u3,ut,j,y,u2,n,f0,ezr,t]
  ·have mixZ:=uih (by decide) t mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨o,m⟩
   ·linarith only[J,rb,v3,u8,az,v5,x,u6,u3,ezr,h.cz,y,u2,n,m,ez,t]
  ·have mixZ:=uiS (by decide) t mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨o,m⟩
   ·linarith only[J,rb,v3,u8,az,v5,x,u6,u3,ezr,h.cz,y,u2,n,m,ez,t]
  ·have mixZ:=ums (by decide) t mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨o,m,f0⟩|⟨o,m,f0⟩|⟨o,m⟩
   ·rcases h.vCases with j|⟨j,h0,q0,k0,j1,s1⟩
    ·rcases h.fix with l|⟨l,l0,y0⟩;obtain s|s:=ubS v6 (by decide) 31;linarith only[kwz,s,u6,ez,t];rcases h.ucJ with ⟨d,p0⟩|⟨d,p0⟩|⟨d,p0,x0,z0⟩|⟨d,p0,x0,z0⟩|⟨d,p0,x0,z0⟩|⟨d,p0,x0,z0⟩|⟨d,p0,x0,z0⟩;exact q1 Afw 0 d l;obtain g0|g0:=ubS (ubj a) (by decide) 0;obtain i0|i0:=step53 r 64;linarith only[J,l,i0,s,j,x,h.q.hK,kwz,u7,v1,ut,h.cz,y,m,n,f0];linarith only[J,j,v4,i0,ay,x,p0,u7,v1,l,ut,h.cz,y,m,n,f0,g0,o];obtain i0|i0:=step53 k 0;obtain m0|m0:=step53 r 64;linarith only[J,j,s,m0,x,l,u7,v1,uk,ut,h.cz,y,m,n,f0,kwz];linarith only[J,i0,h.so,ez,m0,u6,x,h.b0,v1,l,ut,h.cz,y,m,n,f0,o];linarith only[J,j,ez,s,u7,x,i0,v1,l,ut,h.cz,y,m,n,f0,o];linarith only[J,ez,u6,h.so,p0,x,h.b0,x0,v5,l,ut,h.cz,y,m,n,f0,u3,t];linarith only[J,z0,ez,h.so,p0,x,h.b0,x0,j,l,ut,h.cz,y,m,n,f0,v4,t];linarith only[J,ez,u6,h.so,p0,x,h.b0,x0,v5,l,ut,h.cz,y,m,n,f0,u3,t];linarith only[J,v4,j,h.so,p0,x,h.b0,z0,x0,l,ut,h.cz,y,m,n,f0,ez,t];linarith only[J,u4,u6,h.so,p0,x,h.b0,z0,x0,l,ut,h.cz,y,m,n,f0,ez,t];rcases h.cash67 with s|⟨s,n0⟩;exact q1 Afw 1 s l;rcases h.uCases with d|⟨d,p0,x0,z0,g1⟩;obtain g0|g0:=ubS v6 (by decide) 31;linarith only[kwz,u6,ez,g0,t];obtain i0|i0:=h.byT74 0;exact q2 Afy 2 l d i0;linarith only[J,i0,d,g0,j,x,h.b0,h.so,u7,v1,h.cz,y,m,n,f0,v4,o];obtain g0|g0:=ubS v6 (by decide) 31;linarith only[kwz,u6,ez,g0,t];obtain i0|i0:=step53 T 10;linarith only[J,v4,n0,i0,ez,x,g1,av,j,h.cz,y,m,n,f0,d,t];obtain m0|m0:=h.byT74 2;linarith only[i0,m0,um];linarith only[J,m0,v4,g0,um,x,g1,v1,j,h.cz,y,m,n,f0,u7,o]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
     rcases h.neg hz with l|⟨l,l0⟩;linarith only[J,l,ez,ut,u7,x,h.b0,h.so,v1,j,h.cz,y,m,n,f0,uv,t];obtain s|s:=ubS v6 (by decide) 32;linarith only[j,s,l0,ve,t];linarith only[J,ut,s,u7,x,l,j,v1,uv,h.cz,y,m,n,f0,o]
   ·rcases h.vCases with j|⟨j,h0,q0,k0,j1,s1⟩
    ·rcases h.fix with l|⟨l,l0,y0⟩;obtain s|s:=ubS v6 (by decide) 31;linarith only[kwz,s,u6,ez,t];rcases h.ucJ with ⟨d,p0⟩|⟨d,p0⟩|⟨d,p0,x0,z0⟩|⟨d,p0,x0,z0⟩|⟨d,p0,x0,z0⟩|⟨d,p0,x0,z0⟩|⟨d,p0,x0,z0⟩;exact q1 Afw 1 l d;obtain g0|g0:=ubS (ubj a) (by decide) 0;obtain i0|i0:=step53 r 64;linarith only[J,m,l,i0,s,j,x,h.q.hK,kwz,u7,v1,ut,y,u2,n,f0];linarith only[J,m,v4,i0,ay,x,p0,u7,v1,l,ut,j,y,u2,n,f0,g0,o];obtain i0|i0:=step53 k 0;obtain m0|m0:=step53 r 64;linarith only[J,m,j,s,m0,x,l,u7,v1,uk,ut,y,u2,n,f0,kwz];linarith only[J,m,h.so,ez,m0,u6,x,h.b0,v1,l,ut,i0,y,u2,n,f0,o];linarith only[J,m,ez,s,u7,x,i0,v1,l,ut,j,y,u2,n,f0,o];linarith only[J,m,u6,h.so,p0,x,h.b0,x0,v5,l,ut,ez,y,u2,n,f0,u3,t];linarith only[J,m,ez,h.so,p0,x,h.b0,x0,j,l,ut,z0,y,u2,n,f0,v4,t];linarith only[J,m,u6,h.so,p0,x,h.b0,x0,v5,l,ut,ez,y,u2,n,f0,u3,t];linarith only[J,m,j,h.so,p0,x,h.b0,z0,x0,l,ut,v4,y,u2,n,f0,ez,t];linarith only[J,m,u6,h.so,p0,x,h.b0,z0,x0,l,ut,u4,y,u2,n,f0,ez,t];rcases h.cash67 with s|⟨s,n0⟩;exact q1 Afw 1 s l;rcases h.uCases with d|⟨d,p0,x0,z0,g1⟩;obtain g0|g0:=ubS v6 (by decide) 31;linarith only[kwz,u6,ez,g0,t];obtain i0|i0:=h.byT74 0;exact q2 Afy 4 d i0 l;linarith only[J,m,d,g0,j,x,h.b0,h.so,u7,v1,i0,y,u2,n,f0,v4,o];obtain g0|g0:=ubS v6 (by decide) 31;linarith only[kwz,u6,ez,g0,t];obtain i0|i0:=step53 T 10;linarith only[J,m,n0,i0,ez,x,g1,av,j,v4,y,u2,n,f0,d,t];obtain m0|m0:=h.byT74 2;linarith only[m0,um,i0];linarith only[J,m,v4,g0,um,x,g1,v1,j,m0,y,u2,n,f0,u7,o]
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
     rcases h.neg hz with l|⟨l,l0⟩;linarith only[J,m,ez,ut,u7,x,h.b0,h.so,v1,j,l,y,u2,n,f0,uv,t];obtain s|s:=ubS v6 (by decide) 32;linarith only[j,s,l0,ve,t];linarith only[J,m,ut,s,u7,x,l,j,v1,uv,y,u2,n,f0,o]
   ·linarith only[J,ez,kwz,x,u7,kz,v1,uv,ut,h.cz,y,u2,n,m,uk,o]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hi
  have t:=h.q.hc
  have x:=h.q.hX
  have y:=h.q.hL
  have d:=h.q.he.1
  have u0:=h.pay.pos
  have u1:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  refine LB fun J=>?_
  rcases cost with ⟨l,n⟩|⟨l,n⟩|⟨l,n,v0⟩|⟨l,n,v0⟩|⟨l,n⟩
  ·obtain ⟨o,m⟩:=ust mix l
   rcases hf with j|j;linarith only[J,s,j,ie,h.q.he.2,u1,t,av,u0,uk,ut,h.cz,y,x,n,m,uv,hg];linarith only[J,l,j,ie,h.so,h.q.ha,t,h.b0,d,s,u0,av,ut,h.cz,y,x,n,m,hg]
  ·obtain ⟨o,m,f0⟩:=uip mix l (by decide)
   rcases hf with j|j;linarith only[J,h.so,l,s,t,h.b0,ie,j,u0,uv,ut,h.cz,y,x,n,f0,d,hg];linarith only[J,h.so,l,ie,d,s,t,h.b0,av,j,u0,h.pay.pole.1,un,h.cz,y,x,n,f0,hg]
  ·rcases usu mix l hp (by decide) with ⟨o,m,f0⟩|⟨o,m⟩;linarith only[J,u0,h.so,ie,her,gr,h.b0,t,d,s,ut,h.cz,m,x,v0,f0,um,l];linarith only[J,hw,u1,ie,d,gr,av,cm,s,uv,ut,h.cz,y,x,v0,m,t,o]
  ·obtain ⟨o,m⟩:=uoU mix l (by decide) (by decide)
   linarith only[J,hw,u1,ie,av,d,gr,ut,cm,uv,s,h.cz,y,x,v0,m,t,l]
  ·obtain ⟨o,m⟩:=uoU mix l (by decide) (by decide)
   linarith only[J,hw,u1,ie,av,d,gr,uv,cm,s,ut,h.cz,y,x,n,m,t,l]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hi
  have n:=h.pay.pos
  have x:=h.q.he.1
  have u1:=h.q.hc
  have u3:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  refine LB fun J=>?_
  obtain g0x0|g0x0:=h.step hg
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=unO (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,ubL,ubM,ubq,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·obtain ⟨o,d0⟩:=mixCell
    rcases nu with j|j;linarith only[J,hk,x,h.so,u3,j,u1,h.b0,ie,m,n,av,ut,h.cz,o,hX,wax1,d0,lmu,hg];linarith only[J,h.so,hk,m,j,u1,h.b0,ie,n,uv,ut,h.cz,o,hX,wax1,d0,lmu,x,hg]
   ·obtain ⟨o,d0,f0,d⟩:=mixCell
    rcases nu with j|j;linarith only[J,hk,x,h.so,u3,j,u1,h.b0,ie,m,n,av,ut,h.cz,wax3,o,hg,d,xmu,wax1];linarith only[J,h.so,hk,m,j,u1,h.b0,ie,n,uv,ut,h.cz,wax3,o,hg,d,xmu,x,wax1]
   ·obtain ⟨o,d0,f0,d⟩:=mixCell
    rcases nu with j|j
    ·linarith only[J,hk,x,h.so,u3,o,u1,h.b0,ie,m,n,av,ut,h.cz,hg,j,d,xmu,lmu,wax3]
    ·have l:=j
     obtain s|s:=step53 k 42;linarith only[J,hk,ie,h.so,wax0,u1,h.b0,lmu,s,n,um,ut,h.cz,hg,j,d,xmu,h.q.hv.1,wax3];rcases h.fix with e0|⟨e0,p0,x0⟩;linarith only[J,h.so,hk,m,wax0,u1,h.b0,ie,n,uv,ut,h.cz,hg,j,d,xmu,lmu,e0,wax3];rcases h.cash67 with g0|⟨g0,u0⟩;exact q1 Afw 0 e0 g0;obtain i0|i0:=h.byT74 0;linarith only[J,x0,hk,x,e0,wax2,g0x0,uv,m,i0,av,h.cz,cm,d,wax1,s,wax3];linarith only[J,hk,p0,i0,ie,wax0,u1,s,m,n,h.cz,hg,j,d,xmu,lmu,um,wax3]
   ·obtain ⟨o,d0,f0⟩:=mixCell
    linarith only[J,m,ur,re,x,ie,g0x0,h.q.hs,n,uk,ut,h.cz,wax1,cm,wax0,wax2,f0]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by clear J;omega)
   simp only[ubq,auxSpec] at y2
   have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain o|o:=nu2;rcases nu with j|j;linarith only[J,hk,x,h.so,u3,o,m,h.b0,ie,cm,n,av,ut,h.cz,y,hX,xmu2,y2,lmu2,j,g0x0];linarith only[J,cm,hk,j,u3,o,h.so,h.b0,x,ie,m,ut,h.cz,y,n,xmu,lmu2,xmu2,y2,av,g0x0];rcases nu with j|j;linarith only[J,cm,hk,o,u3,j,h.so,h.b0,x,ie,m,ut,h.cz,xmu2,y2,lmu,n,y,xmu,av,g0x0];rcases uca nuq2 with l|⟨l,l0⟩;linarith only[J,h.so,hk,m,o,ie,h.b0,cm,n,uv,ut,h.cz,y,y2,xmu2,l,lmu2,j,x,g0x0];rcases h.bucket hg with s|⟨s,n0⟩|⟨s,n0⟩|⟨s,n0⟩;linarith only[s,g0x0];linarith only[J,h.q.hK,l,m,y2,h.q.hs,x,ie,n,ur,ut,h.cz,l0,n0,rv,xmu2,y,j,g0x0];linarith only[J,h.q.hK,l,m,n0,y2,x,ie,n,ur,ut,h.cz,l0,h.q.hs,rv,xmu2,y,j,s];linarith only[J,h.q.hK,l,m,n0,y2,x,ie,n,ur,ut,h.cz,l0,h.q.hs,rv,xmu2,y,j,cm]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have t:=h.q.hX
  have x:=h.q.hL
  have d:=h.q.he.1
  have u2:=h.q.hi
  have u5:=h.q.hv.1
  have u6:=h.pay.pos
  have u8:=h.q.hv.2
  have u9:=h.q.ha
  have v2:=h.q.he.2
  have v5:=h.q.hc
  have v6:=h.pay.floor
  have v7:=high.w2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun J=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have paired:=unV (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[Mode53.spec,ubL,ubM,ubq,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·linarith only[hw,m,h.b0,u8,u5,h.so,u9,wax0,hg]
   ·linarith only[u5,u9,u8,wax0,h.b0,hw,h.so,m,hg]
   ·obtain ⟨o,d0,f0⟩:=mixCell
    linarith only[J,hw,u5,ut,av,ie,h.so,v5,h.b0,u9,hg,m,u6,h.cz,wax1,t,wax2,f0,wax0]
   ·obtain ⟨o,d0⟩:=mixCell
    obtain j|j:=step53 r 230;obtain l|l:=h.byR74 114;linarith only[l,m,v2,u5,u9,h.so,h.b0,hg,u8,wax0];linarith only[l,m,h.so,u9,j,h.b0,wax0,hg,u5,ie];rcases h.uCases with l|⟨l,l0,y0,r0,t1⟩;rcases h.vCases with s|⟨s,n0,c1,e1,k1,r1⟩;obtain n|n:=h.byR74 115;linarith only[J,n,u6,l,j,la,g0x0,h.b0,s,h.so,cm,m,ut,h.cz,x,t,wax1,d0,wax0];obtain g0|g0:=step53 k 141;linarith only[J,n,cm,u6,l,g0,ie,g0x0,h.b0,h.so,ut,h.cz,x,t,wax1,d0,u5,wax0];linarith only[J,d,n,wax0,u6,u2,g0x0,s,l,cm,ut,h.cz,x,t,wax1,d0,g0];obtain n|n:=h.byR74 115;linarith only[n,wax0,v2,e1,n0,hg,m];linarith only[J,n,v6,wax0,uv,s,u2,g0x0,cm,m,ut,h.cz,x,t,wax1,d0,n0,ie];obtain s|s:=step53 k 141;obtain n|n:=step53 e 0;linarith only[h.so,u5,ie,s,h.b0,hg,y0,m,n,wax0];linarith only[J,hg,uv,l0,u8,h.so,v5,h.b0,n,y0,m,l,h.cz,x,t,wax1,d0,u6,wax0];rcases h.fix with n|⟨n,p0,x0⟩;exact q1 Afw 0 l0 n;rcases h.cash67 with g0|⟨g0,u0⟩;exact q1 Afw 1 g0 l0;linarith only[J,u6,d,cm,av,s,u2,g0x0,uv,u0,m,h.cz,x,t,wax1,d0,l,wax0]
   ·obtain ⟨o,d0,f0,j0⟩:=mixCell
    linarith only[J,h.b0,m,h.so,d,u2,v5,ie,u6,j0,av,h.pay.pole.1,un,h.cz,wax1,wax2,wax3,hg,wax0]
   ·obtain ⟨o,d0,f0⟩:=mixCell
    obtain j|j:=h.byR74 89;linarith only[J,ie,h.b0,av,h.so,m,v5,u9,u6,hg,j,u5,ut,h.cz,x,wax1,wax2,f0,wax0];rcases h.uCases with l|⟨l,l0,y0,r0,t1⟩;rcases h.ueM high with ⟨s,n0⟩|s|⟨s,n0,c1,e1⟩|⟨s,n0,c1,e1⟩;linarith only[J,j,h.b0,l,g0x0,s,d,u2,u6,cm,h.so,h.cz,x,wax1,wax2,f0,ie,wax0];linarith only[J,ie,m,j,u6,d,cm,g0x0,l,u2,ut,h.cz,x,wax1,wax2,f0,s,wax0];linarith only[J,ut,m,l,h.so,ie,v5,h.b0,hg,u6,u2,n0,h.cz,x,wax1,wax2,f0,d,wax0];linarith only[J,v6,v2,m,h.so,u8,v5,h.b0,c1,hg,l,ut,h.cz,x,wax1,wax2,f0,u5,wax0];linarith only[J,h.b0,m,h.so,u6,y0,ie,v5,d,hg,l0,l,h.cz,x,wax1,wax2,f0,uv,wax0]
   ·obtain ⟨o,d0,f0,_⟩:=mixCell
    rcases h.ubv high with ⟨j,h0⟩|⟨j,h0,q0,k0⟩|⟨j,h0,q0,k0⟩|⟨j,h0,q0,k0,j1⟩|⟨j,h0,q0,k0,j1⟩;rcases h.cash67 with l|⟨l,l0⟩;exact q1 Afw 0 j l;linarith only[J,v6,cm,m,ie,u2,g0x0,lm,l0,v7,d,av,h.cz,wax1,t,wax2,f0,wax0];obtain l|l:=h.byR74 85;obtain s|s:=step53 r 170;linarith only[u5,u8,h0,s,lm,hg,m,u9];rcases h.vCases with n|⟨n,p0,x0,z0,g1,u1⟩;obtain g0|g0:=step53 p 798;linarith only[k0,m,u8,u5,g0x0,h0,v2,g0,l,wax0];obtain i0|i0:=step53 k 213;linarith only[J,m,l,i0,u8,s,g0x0,cm,g0,q0,j,ut,h.cz,wax1,t,wax2,f0,wax0];linarith only[J,k0,l,u8,av,v2,hg,v5,i0,m,h.pay.pole.1,un,h.cz,wax1,t,wax2,f0,wax0];linarith only[m,n,p0,v7,hg,u8,l,v2];rcases h.vCases with s|⟨s,n0,c1,e1,k1,r1⟩;rcases h.ueM high with ⟨n,p0⟩|n|⟨n,p0,x0,z0⟩|⟨n,p0,x0,z0⟩;exact q1 Afw 1 j n;linarith only[J,k0,m,d,u2,ie,g0x0,cm,l,j,ut,h.cz,wax1,t,wax2,f0,n,wax0];obtain g0|g0:=ubS (ubj a) (by decide) 0;exact q2 Afy 20 p0 ay g0;obtain i0|i0:=step53 p 829;linarith only[J,z0,m,s,l,ie,i0,g0x0,h0,cm,j,ut,h.cz,wax1,t,wax2,f0,wax0];linarith only[J,h0,m,s,d,g0x0,p0,i0,u2,j,ut,h.cz,wax1,t,wax2,f0,cm,wax0];linarith only[J,z0,s,h0,u2,m,g0x0,cm,x0,j,ut,h.cz,wax1,t,wax2,f0,l,wax0];linarith only[J,k0,ie,s,m,g0x0,u2,cm,l,uv,ut,h.cz,wax1,t,wax2,f0,n0,wax0];rcases h.vCases with l|⟨l,l0,y0,r0,t1,v1⟩;rcases h.ueM high with ⟨s,n0⟩|s|⟨s,n0,c1,e1⟩|⟨s,n0,c1,e1⟩;exact q1 Afw 0 s j;obtain n|n:=step53 i 0;linarith only[J,k0,cm,l,lm,g0x0,n,h0,m,j,ut,h.cz,wax1,t,wax2,f0,wax0];linarith only[l,v2,h0,n];linarith only[J,l,cm,e1,m,h0,g0x0,u2,c1,j,ut,h.cz,wax1,t,wax2,f0,n0,wax0];linarith only[J,e1,cm,lm,g0x0,v2,h0,l,j,ut,h.cz,wax1,t,wax2,f0,m,wax0];exact q6 AfG 1 u2 q0 v7 v2 l l0;linarith only[J,k0,u5,d,m,lm,g0x0,h0,cm,j,ut,h.cz,wax1,t,wax2,f0,ie,wax0];linarith only[J,k0,d,cm,h0,m,g0x0,u5,lm,j,ut,h.cz,wax1,t,wax2,f0,ie,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨o,d0⟩:=mixCell
     linarith only[J,v6,u5,lm,ie,m,g0x0,d,cm,v7,av,ut,h.cz,x,t,y7,d0,wax0]
    ·obtain ⟨o,d0⟩:=mixCell
     linarith only[J,ge8,v6,lm,ut,u5,av,g0x0,ie,cm,v7,d,m,h.cz,x,t,wax1,d0]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear J;omega)
   simp only[ubq,auxSpec] at y2
   linarith only[J,u2,m,d,g0x1,u9,lm,h.b0,ie,h.so,u6,av,ut,h.cz,x,t,y,y2,g0x0]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear J;omega)
   simp only[ubq,auxSpec] at y2
   linarith only[J,u2,g0x1,d,u9,lm,m,h.b0,ie,h.so,u6,av,ut,h.cz,x,t,y,y2,g0x0]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear J;omega)
   simp only[ubq,auxSpec] at y2
   linarith only[J,u2,m,d,u9,g0x1,lm,h.b0,ie,h.so,u6,av,ut,h.cz,x,t,y,y2,g0x0]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end

section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBRl:Rules53 .g 512 ⟨6158175166527164904701601945538541568,0,-235676789234520096494447436333004107776,-2488442724890581216945764709466456696,120326837342150629464169482875968510584,-117838394617260048247223718166502053888,-8646617891417746121647366655004998264,0,334051747177041949322399329332628364340,380861074520472844839726187420256673792,5584010972536644167126105811048175616,8351667573750300651123201859838041728,-65171302114368609786737373650856048514,0,6562826903944971392215716642412581232,3927375259594416398332891687184303393,3015318746645052780319536891072534823⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t:=h.q.hc
  have x:=h.q.hv.2
  have y:=h.q.hL
  have d:=h.q.hX
  have u0:=h.q.hr
  have u1:=h.q.hv.1
  have u3:=h.q.he.1
  have u4:=h.limit
  have u5:=h.pay.pole.1
  have u6:=hz.hw
  have u9:=h.pay.pos
  have v3:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun J=>?_
  rcases cost with ⟨m,n,v0,d1⟩|⟨m,n⟩|⟨m,n⟩|⟨m,n⟩|⟨m,n⟩
  ·rcases h.ucJ with ⟨o,d0⟩|⟨o,d0⟩|⟨o,d0,f0,j0⟩|⟨o,d0,f0,j0⟩|⟨o,d0,f0,j0⟩|⟨o,d0,f0,j0⟩|⟨o,d0,f0,j0⟩
   ·linarith only[J,m,ez,u1,ezr,t,h.bi,h.so,u9,un,n,v0,d1,o]
   ·obtain j|j:=step53 k (-1)
    ·linarith only[J,h.q.hs,u0,re,t,h.so,x,m,u9,uk,ut,n,v0,d1,j]
    ·rcases h.vCases with l|⟨l,l0,y0,r0,t1,v1⟩
     ·obtain s|s:=step53 r 0;linarith only[J,m,ezr,t,h.bi,s,j,u9,u5,un,n,v0,d1];linarith only[J,m,ezr,l,t,h.bi,ez,u9,ue,ut,n,v0,d1,erz,s]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv l
      linarith only[J,m,d0,ez,vr,x,t,h.bi,h.q.hi,u9,uv,ut,n,v0,d1,l0]
   ·linarith only[J,h.so,ezr,ez,m,t,h.bi,h.q.hi,f0,u9,u5,un,n,v0,d1,d0]
   ·linarith only[J,f0,ez,m,x,t,h.b0,av,h.q.hi,u9,u5,h.so,n,v0,d1,d0]
   ·linarith only[J,f0,ez,m,x,t,h.b0,av,h.q.hi,u9,u5,h.so,n,v0,d1,d0]
   ·linarith only[J,j0,f0,ez,m,t,h.b0,x,u9,o,ut,n,v0,d1,h.so,d0]
   ·linarith only[J,j0,f0,ez,m,t,h.b0,h.so,x,u9,o,ut,n,v0,d1,d0]
  ·rcases h.noGPay with o|⟨o,d0⟩|o;exact q8 AfM 13 h.so u6 az o h.b0 u1 x u3 m;rcases h.cash67 with j|⟨j,h0⟩;exact q1 Afw 0 o j;linarith only[J,x,u6,u0,ezr,av,t,h.bi,erz,h0,u1,v3,y,d,n,m];rcases h.ucJ with ⟨j,h0⟩|⟨j,h0⟩|⟨j,h0,q0,k0⟩|⟨j,h0,q0,k0⟩|⟨j,h0,q0,k0⟩|⟨j,h0,q0,k0⟩|⟨j,h0,q0,k0⟩;rcases h.cash67 with l|⟨l,l0⟩;exact q1 Afw 0 j l;linarith only[J,x,u6,o,az,u1,t,h.bi,l0,erz,ezr,av,y,d,n,m];linarith only[J,o,u4,ez,u0,x,t,h.bi,h0,j,ut,y,d,n,u1,m];rcases h.ucM with l|l|l|l|⟨l,l0⟩|l|l|l;exact q1 Afw 0 l j;exact q3 AfA 1 l h0;linarith only[J,k0,ez,ezr,x,t,h.bi,u6,q0,u5,un,y,d,n,l,m];linarith only[J,l,erz,x,t,h.bi,u6,u3,j,ut,y,d,n,u4,m];linarith only[J,l,u0,x,t,h.bi,ezr,u4,l0,j,ut,y,d,n,u1,m];linarith only[J,l,x,u0,u1,t,h.bi,q0,u3,j,ut,y,d,n,erz,m];linarith only[J,l,x,u4,u0,t,h.bi,u3,erz,ezr,ut,y,d,n,u1,m];linarith only[J,l,x,u4,erz,u0,t,h.bi,u3,u1,ut,y,d,n,ezr,m];rcases h.ufO j h0 with ⟨l,alignedPay⟩|⟨⟨l,l0⟩,alignedPay⟩|⟨l,alignedPay⟩|⟨l,alignedPay⟩|⟨l,alignedPay⟩;rcases alignedPay with s|s;linarith only[J,k0,u0,u3,x,t,h.bi,ezr,l,u5,un,y,d,n,s,m];linarith only[J,s,erz,u3,t,h.bi,x,u4,j,ut,y,d,n,u1,m];rcases alignedPay with s|⟨s,n0⟩;linarith only[J,k0,l0,u1,u0,t,h.bi,ezr,x,u5,un,y,d,n,s,m];linarith only[J,u4,n0,u0,u1,t,h.bi,x,erz,j,ut,y,d,n,u3,m];linarith only[J,k0,l,erz,t,h.bi,j,x,u3,u1,ut,y,d,n,u0,m];rcases alignedPay with s|s;linarith only[J,l,u0,u1,x,t,h.bi,ezr,k0,u5,un,y,d,n,s,m];linarith only[J,s,erz,x,t,h.bi,u1,u4,u3,j,ut,y,d,n,u0,m];rcases alignedPay with s|s;linarith only[J,l,u0,k0,u1,t,h.bi,ezr,x,u5,un,y,d,n,s,m];linarith only[J,s,erz,u4,u3,t,h.bi,j,x,u1,ut,y,d,n,u0,m];linarith only[J,k0,x,ez,u1,t,h.bi,erz,q0,j,ut,y,d,n,u0,m];rcases h.ufO j h0 with ⟨l,alignedPay⟩|⟨⟨l,l0⟩,alignedPay⟩|⟨l,alignedPay⟩|⟨l,alignedPay⟩|⟨l,alignedPay⟩;rcases alignedPay with s|s;linarith only[J,k0,u0,u3,t,h.bi,ezr,l,x,un,u5,y,d,n,s,m];linarith only[J,s,u3,erz,t,h.bi,x,u4,j,ut,y,d,n,u1,m];rcases alignedPay with s|⟨s,n0⟩;linarith only[J,l0,x,l,u3,t,h.bi,u0,ezr,u5,un,y,d,n,s,m];linarith only[J,n0,x,s,u3,t,h.bi,u0,ezr,u5,u1,y,d,n,u4,m];linarith only[J,k0,l,u3,u0,t,h.bi,erz,x,u6,j,ut,y,d,n,m];rcases alignedPay with s|s;linarith only[J,l,u0,u3,x,t,h.bi,ezr,k0,u5,un,y,d,n,s,m];linarith only[J,s,u0,u1,x,t,h.bi,erz,u4,u6,j,ut,y,d,n,m];rcases alignedPay with s|s;linarith only[J,l,u0,k0,u3,t,h.bi,ezr,x,u5,un,y,d,n,s,m];linarith only[J,s,u0,u4,u1,t,h.bi,erz,x,u6,j,ut,y,d,n,m];rcases h.ufO j h0 with ⟨l,alignedPay⟩|⟨⟨l,l0⟩,alignedPay⟩|⟨l,alignedPay⟩|⟨l,alignedPay⟩|⟨l,alignedPay⟩;rcases alignedPay with s|s;linarith only[J,k0,u0,u3,t,h.bi,u5,l,ezr,un,x,y,d,n,s,m];linarith only[J,s,u3,erz,t,h.bi,x,u4,j,ut,y,d,n,u1,m];rcases alignedPay with s|⟨s,n0⟩;linarith only[J,k0,l0,re,u0,t,h.bi,ezr,x,u5,un,y,d,n,s,m];linarith only[J,n0,u3,s,u0,t,h.bi,ezr,x,u5,u1,y,d,n,u4,m];linarith only[J,k0,l,u6,u0,t,h.bi,erz,x,j,ut,y,d,n,u1,m];rcases alignedPay with s|s;linarith only[J,l,x,u3,u0,t,h.bi,ezr,k0,u5,un,y,d,n,s,m];linarith only[J,s,x,u6,u0,t,h.bi,erz,u4,j,ut,y,d,n,u1,m];rcases alignedPay with s|s;linarith only[J,l,u3,k0,u0,t,h.bi,ezr,x,u5,un,y,d,n,s,m];linarith only[J,s,u6,u4,u0,t,h.bi,erz,x,j,ut,y,d,n,u1,m]
  ·rcases h.noGPay with o|⟨o,d0⟩|o;exact q8 AfM 14 h.so u6 az o h.b0 u1 x u3 m;rcases h.cash67 with j|⟨j,h0⟩;exact q1 Afw 0 o j;linarith only[J,x,u6,u0,ezr,av,t,h.bi,erz,h0,u1,v3,y,d,n,m];rcases h.ucJ with ⟨j,h0⟩|⟨j,h0⟩|⟨j,h0,q0,k0⟩|⟨j,h0,q0,k0⟩|⟨j,h0,q0,k0⟩|⟨j,h0,q0,k0⟩|⟨j,h0,q0,k0⟩;linarith only[J,h0,u6,ez,az,u0,t,h.bi,u1,x,o,y,d,n,ezr,m];linarith only[J,o,u4,ez,u0,x,t,h.bi,h0,j,ut,y,d,n,u1,m];linarith only[J,k0,erz,u1,x,t,h.bi,u6,u4,j,ut,y,d,n,m];linarith only[J,k0,ezr,ez,o,t,h.bi,u1,x,u5,u0,y,d,n,u4,m];linarith only[J,k0,x,ez,u1,t,h.bi,erz,q0,j,ut,y,d,n,u0,m];linarith only[J,k0,o,ez,ezr,t,h.bi,u0,x,j,ut,y,d,n,u4,m];linarith only[J,k0,o,ez,ezr,t,h.bi,u0,x,j,ut,y,d,n,u4,m]
  ·rcases h.noGPay with o|⟨o,d0⟩|o;exact q8 AfM 15 h.so u6 az o h.b0 u1 x u3 m;rcases h.cash67 with j|⟨j,h0⟩;exact q1 Afw 0 o j;linarith only[J,x,u6,u0,ezr,av,t,h.bi,erz,h0,u1,v3,y,d,n,m];linarith only[J,o,u0,ez,az,u6,t,h.bi,u1,x,ut,y,d,n,ezr,m]
  ·linarith only[J,ez,kwz,x,t,h.bi,h.q.hi,kz,u9,uv,ut,y,d,n,m]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have t:=h.q.hL
  have x:=h.q.hX
  have u1:=h.q.hv.1
  have u2:=h.pay.floor
  have u3:=h.q.he.1
  have u4:=h.q.hK
  have u5:=h.q.he.2
  have u6:=h.pay.pos
  have u7:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun J=>?_
  rcases cost with ⟨d,m⟩|⟨d,m⟩|⟨d,m,v0⟩|⟨d,m,v0⟩|⟨d,m⟩;rcases h.fix with o|⟨o,d0,f0⟩;rcases hf with j|j;obtain l|l:=step53 p 20429;obtain s|s:=step53 w (-5126);exact q7 AfI 14 u1 h.q.ha u2 l ie u7 u4 s;obtain y|y:=ubV hb0 (by decide) (-49);linarith only[J,cm,u2,u5,u4,ie,n,h.bi,av,u1,s,uk,ut,t,x,m,y];linarith only[J,o,j,ie,u2,u4,n,h.bi,u1,u5,y,av,ut,t,x,m,hg];obtain s|s:=step53 w (-5126);obtain y|y:=step53 p 20433;obtain g0|g0:=ubV hb0 (by decide) (-49);linarith only[J,y,u7,u4,uk,ie,n,h.bi,u1,u2,cm,av,ut,t,x,m,g0];exact q8 AfM 16 u1 lf ut u7 g0 s o y;obtain g0|g0:=ubV hb0 (by decide) (-49);linarith only[J,lf,u5,o,uk,ie,n,h.bi,u1,cm,ut,t,x,m,g0];linarith only[J,u1,j,ie,lf,ut,u7,n,h.bi,g0,hg,s,o,t,x,m];obtain y|y:=h.byR74 511;obtain g0|g0:=ubV hb0 (by decide) (-49);linarith only[s,u5,u1,u7,y,u4,g0];linarith only[J,u4,j,ie,g0,o,n,h.bi,u5,y,hg,ut,t,x,m,l];linarith only[J,u1,cm,u3,o,ie,n,h.bi,u2,av,y,u4,ut,t,x,m,lf];linarith only[J,d,j,ie,h.so,h.q.ha,n,h.b0,u3,h.q.hi,u6,av,ut,t,x,m,hg];rcases hf with j|j;linarith only[J,ie,j,f0,h.q.ha,u2,n,h.bi,u1,u5,u6,av,t,x,m,uk,hg];linarith only[J,u3,j,h.so,d,ie,o,n,h.b0,av,u6,un,t,x,m,hg];rcases hf with o|o;linarith only[J,h.so,d,u3,h.q.hi,n,h.bi,ie,o,u6,ut,t,x,m,um,hg];linarith only[J,h.so,d,ie,u3,n,h.b0,av,o,u6,h.pay.pole.1,un,t,x,m,hg];linarith only[J,u6,h.so,ie,her,n,h.bi,u3,cm,h.q.hi,ut,t,x,v0,um,d];linarith only[J,hw,u2,ie,u3,her,n,h.bi,ut,cm,av,h.q.hi,t,x,v0,um,d];linarith only[J,hw,u2,ie,u3,her,n,h.bi,av,cm,h.q.hi,ut,t,x,m,um,d]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=h.q.he.1
  have l:=h.q.hi
  have m:=h.pay.pos
  have n:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun J=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with o|o;linarith only[J,hk,j,h.so,h.q.ha,o,n,h.b0,ie,l,m,av,ut,wax0,hX,wax1,lmu,hg];linarith only[J,h.so,hk,j,o,n,h.bi,l,ie,m,ut,wax0,hX,wax1,lmu,um,hg];rcases nu with o|o;linarith only[J,hk,j,h.so,h.q.ha,o,n,h.b0,ie,l,m,av,ut,wax3,wax0,hg,xmu,wax1];linarith only[J,h.so,hk,j,o,n,h.bi,l,ie,m,ut,wax3,wax0,hg,xmu,um,wax1];rcases nu with o|o;linarith only[J,hk,j,h.so,h.q.ha,wax0,n,h.b0,ie,l,m,av,ut,hg,o,xmu,lmu,wax3];linarith only[J,h.so,hk,j,wax0,n,h.bi,l,ie,m,ut,hg,o,xmu,lmu,um,wax3];linarith only[J,l,h.q.hr,j,ur,ie,n,h.bi,h.so,m,hk,ut,wax1,cm,wax0,wax2]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with o|o;linarith only[J,hk,j,h.so,h.q.ha,o,l,h.b0,ie,cm,m,av,ut,y,hX,xmu,lmu,g0x0];linarith only[J,h.q.hK,hk,j,o,ie,h.bi,l,cm,m,h.q.hr,ut,y,ur,xmu,lmu,g0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have n:=h.q.hc
  have t:=h.q.hX
  have x:=h.q.hv.1
  have u1:=h.q.he.1
  have u2:=h.q.hL
  have u5:=h.pay.pos
  have u6:=h.q.hi
  have u8:=h.q.ha
  have u9:=h.q.hv.2
  have v0:=h.pay.floor
  have v1:=high.w2
  have v3:=h.q.hp
  have v5:=h.pay.pole.1
  have v7:=h.q.he.2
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
   ·exact q8 AfM 17 hw m h.b0 u9 x h.so u8 wax0 hg
   ·exact q8 AfM 18 x u8 u9 wax0 h.b0 hw h.so m hg
   ·linarith only[J,hw,x,ut,av,ie,h.so,n,h.b0,u8,hg,m,u5,wax1,t,wax2,wax0]
   ·obtain o|o:=ubS v3 (by decide) 230;obtain j|j:=step53 r 460;linarith only[h.so,m,u9,x,u8,j,h.b0,hg,wax0];linarith only[J,o,u5,v5,av,u9,n,h.b0,wax0,la,hg,m,un,u2,t,wax1,j];rcases h.uCases with j|⟨j,h0,q0,k0,j1⟩;linarith only[J,ie,o,u6,u1,cm,n,h.bi,wax0,u5,j,ut,u2,t,wax1,h.so];obtain l|l:=step53 r 462;linarith only[l,h.so,m,o,q0,x,h.b0,wax0,hg,ie];linarith only[J,cm,l,uv,h0,u1,u5,n,h.bi,wax0,h.so,ie,j,u2,t,wax1]
   ·linarith only[J,h.b0,m,h.so,u1,n,ie,u5,hg,av,v5,un,wax1,wax2,wax3,wax0]
   ·obtain o|o:=step53 r 358;obtain j|j:=ubS v3 (by decide) 178;exact q9 AfO 15 u9 x h.so v7 u8 m h.b0 hg j wax0;linarith only[x,m,j,hg,u8,h.so,o,ie,h.b0,wax0];rcases h.uCases with j|⟨j,h0,q0,k0,j1⟩;obtain l|l:=ubS v3 (by decide) 179;linarith only[J,o,m,u9,l,av,n,h.b0,la,hg,u5,v5,un,u2,wax1,wax2,wax0];obtain s|s:=step53 k 333;linarith only[J,s,j,u5,ie,n,h.b0,l,h.so,cm,ut,u2,wax1,wax2,x,wax0];linarith only[J,ie,l,j,u5,u1,n,h.bi,cm,u6,ut,u2,wax1,wax2,s,wax0];obtain l|l:=step53 k 333;obtain s|s:=step53 e 0;linarith only[m,s,x,l,h.so,h.b0,q0,ie,hg,wax0];linarith only[J,m,s,u5,h.b0,uv,u9,n,h.so,q0,h0,x,u2,wax1,wax2,hg,wax0];rcases h.fix with s|⟨s,n0,c1⟩;exact q1 Afw 0 h0 s;rcases h.cash67 with e0|⟨e0,p0⟩;exact q1 Afw 1 e0 h0;linarith only[J,u5,j,u6,u1,m,l,n,uv,p0,av,h.bi,u2,wax1,wax2,hg,wax0]
   ·rcases h.ubv high with ⟨o,d⟩|⟨o,d,f0,j0⟩|⟨o,d,f0,j0⟩|⟨o,d,f0,j0,h1⟩|⟨o,d,f0,j0,h1⟩;rcases h.cash67 with j|⟨j,h0⟩;exact q1 Afw 0 o j;obtain l|l:=ubS v3 (by decide) 170;linarith only[J,u9,u8,hg,v1,l,n,h.bi,v0,h0,lm,x,av,wax1,t,wax2,wax0];rcases h.uCases with s|⟨s,n0,c1,e1,k1⟩;obtain e0|e0:=h.byT74 170;obtain g0|g0:=step53 k 426;linarith only[J,x,cm,e0,g0,ie,m,g0x0,h.bi,l,h0,lm,s,wax1,t,wax2,wax0];linarith only[J,e0,wax0,l,m,n,h.bi,g0,h0,u1,ie,s,wax1,t,wax2,u6,cm];obtain g0|g0:=step53 k 426;linarith only[J,cm,x,l,lm,g0x0,h.bi,ie,h0,g0,s,v0,wax1,t,wax2,m,wax0];obtain i0|i0:=step53 T 686;obtain m0|m0:=h.byT74 171;linarith only[J,g0,m0,cm,u6,l,u1,n,h.bi,m,h0,s,wax1,t,wax2,ie,wax0];linarith only[i0,m0,un];obtain m0|m0:=h.byT74 171;linarith only[i0,s,m0];linarith only[J,u6,s,cm,g0,u1,m0,n,h.bi,m,v0,l,wax1,t,wax2,ie,wax0];obtain e0|e0:=ubS v3 (by decide) 171;obtain g0|g0:=step53 T 692;linarith only[J,m,cm,c1,ie,e0,n,h.bi,g0,h0,lm,x,wax1,t,wax2,uv,wax0];linarith only[J,cm,e0,s,ie,x,av,n,h.bi,lm,v0,m,wax1,t,wax2,g0,wax0];linarith only[J,v0,cm,uv,high.w5,m,n,h.bi,x,h0,ie,u1,wax1,t,wax2,e0,wax0];obtain j|j:=ubS v3 (by decide) 170;obtain l|l:=step53 p 1653;linarith only[j0,x,u9,d,l,m,g0x0,v7,j,wax0];linarith only[J,av,f0,j,u8,m,n,h.bi,hg,l,u9,v5,x,wax1,t,wax2,wax0];obtain l|l:=step53 p 1679;linarith only[J,j0,ie,x,l,m,g0x0,h.bi,d,cm,o,ut,wax1,t,wax2,j,wax0];linarith only[J,m,u1,u6,j,n,h.bi,cm,l,ie,o,ut,wax1,t,wax2,d,wax0];rcases h.vCases with j|⟨j,h0,q0,k0,j1,s1⟩;linarith only[J,j0,cm,lm,n,h.bi,v7,d,j,o,ut,wax1,t,wax2,m,wax0];exact q6 AfG 1 u6 f0 v1 v7 j h0;linarith only[J,j0,x,u1,m,lm,n,h.bi,d,cm,o,ut,wax1,t,wax2,ie,wax0];linarith only[J,j0,u1,cm,d,m,n,h.bi,x,lm,o,ut,wax1,t,wax2,ie,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨o,d⟩|⟨o,d,f0,j0⟩|⟨o,d,f0,j0⟩|⟨o,d,f0,j0,h1⟩|⟨o,d,f0,j0,h1⟩;rcases h.cash67 with j|⟨j,h0⟩;exact q1 Afw 0 o j;linarith only[J,v0,cm,u1,ie,m,n,h.bi,x,h0,v1,av,lm,u2,t,y7,wax0];linarith only[J,j0,m,x,d,u1,n,h.bi,cm,ie,o,ut,u2,t,y7,v1,wax0];linarith only[J,j0,u6,cm,high.w5,v1,n,h.bi,ie,lm,o,ut,u2,t,y7,m,wax0];linarith only[J,j0,x,u1,m,lm,n,h.bi,d,cm,o,ut,u2,t,y7,ie,wax0];linarith only[J,j0,x,cm,d,u1,n,h.bi,m,lm,o,ut,u2,t,y7,ie,wax0]
    ·rcases h.ubv high with ⟨o,d⟩|⟨o,d,f0,j0⟩|⟨o,d,f0,j0⟩|⟨o,d,f0,j0,h1⟩|⟨o,d,f0,j0,h1⟩;rcases h.cash67 with j|⟨j,h0⟩;exact q1 Afw 0 o j;linarith only[J,v0,cm,u1,ie,m,n,h.bi,x,h0,v1,av,lm,u2,t,wax1,ge8];linarith only[J,j0,m,ie,d,u1,n,h.bi,cm,x,v1,av,ut,u2,t,wax1,ge8];linarith only[J,j0,ie,cm,high.w5,u6,n,h.bi,v1,lm,o,ut,u2,t,wax1,m,ge8];linarith only[J,j0,lm,u1,m,d,n,h.bi,x,cm,o,ut,u2,t,wax1,ie,ge8];linarith only[J,j0,x,cm,d,u1,n,h.bi,m,lm,o,ut,u2,t,wax1,ie,ge8]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[J,u6,m,u1,g0x1,u8,lm,h.bi,ie,v0,u5,av,ut,u2,t,y,g0x0]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[J,u6,g0x1,u1,u8,lm,m,h.bi,ie,v0,u5,av,ut,u2,t,y,g0x0]
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[J,u6,m,u1,u8,g0x1,lm,h.bi,ie,v0,u5,av,ut,u2,t,y,g0x0]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
