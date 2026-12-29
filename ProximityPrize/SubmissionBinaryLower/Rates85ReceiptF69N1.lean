import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay72PriceProofG25663x236
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
set_option Elab.async false
set_option linter.all false
noncomputable section
private theorem LB {a b : Int} (h : a < b → False) : b ≤ a := Int.not_lt.mp h
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1 → g0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f3 → r0
open ProximityPrize.SubmissionBinaryLower.LPR

section ProofsLocalPay71PriceProofF12863x223
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCge:Rules53 .f 512 ⟨13781938580,30000003000,-29999997000,-895016211,22850858073,-21955825862,-895024211,0,1454412008,5000,1323620457,1970308850,-12806621996,100,1090883315,1695586444,111877847⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have n:=h.q.hL
  have s:=h.q.hX
  have t:=h.q.hv.1
  have d:=h.q.hv.2
  have u0:=h.q.he.1
  have u1:=h.q.hr
  have u2:=h.limit
  have u6:=h.pay.pos
  have u7:=h.q.hi
  have v0:=hz.hw
  have v2:=h.q.he.2
  have v3:=h.q.hp
  have v8:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -512 ∨ 0≤4*(k-r+w):=by omega
  refine LB fun ζ=>?_
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[ζ,m,u7,t,u1,h.b0,h.cz,u6,v8,un,ezr,erz,t0,l0,x0,y0]
  ·rcases h.noGPay with u3|⟨u3,u9⟩|u3;exact FQ.f8 Yi 0 u0 t d h.b0 h.so az v0 t0 u3;rcases h.cash67 with l|⟨l,o⟩;exact g0 Yf 0 u3 l;linarith only[ζ,m,n,s,u0,t,d,u1,h.b0,h.cz,h.pay.floor,av,ezr,erz,t0,y0,o];rcases h.ucJ with ⟨l,o⟩|⟨l,o⟩|⟨l,o,v1,u4⟩|⟨l,o,v1,u4⟩|⟨l,o,v1,u4⟩|⟨l,o,v1,u4⟩|⟨l,o,v1,u4⟩;rcases h.cash67 with j|⟨j,u5⟩;exact g0 Yf 0 l j;linarith only[ζ,m,n,s,u0,t,d,h.b0,h.cz,av,ezr,erz,az,t0,y0,u3,u5];linarith only[ζ,m,n,s,t,d,u1,h.b0,h.cz,u2,ut,ez,t0,y0,u3,l,o];rcases h.ucM with j|j|j|j|⟨j,u5⟩|j|j|j;exact g0 Yf 1 l j;exact r0 Y1 0 o j;linarith only[ζ,m,n,s,t,d,h.b0,h.cz,ut,ez,ezr,v0,t0,y0,l,u4,j];obtain x|x:=step53 r 85;obtain y|y:=ubS v3 (by decide) 42;linarith only[ζ,m,n,s,u0,t,h.b0,h.cz,u2,ut,ez,erz,t0,y0,l,j,y];linarith only[u0,x,y];linarith only[ζ,m,n,s,u0,t,h.b0,h.cz,h.pay.floor,ut,ez,v0,t0,y0,l,j,x];linarith only[ζ,m,n,s,t,d,u1,h.b0,h.cz,u2,ut,ezr,t0,y0,l,j,u5];linarith only[ζ,m,n,s,u0,t,d,h.b0,h.cz,ut,az,v0,t0,y0,l,v1,j];linarith only[ζ,m,n,s,u0,t,d,h.b0,h.cz,u2,ut,ezr,v0,t0,y0,l,j];linarith only[ζ,m,n,s,u0,t,d,h.b0,h.cz,u2,ut,ezr,v0,t0,y0,l,j];rcases h.zero67 with j|j|j|⟨j,u5⟩|j|j|j;exact g0 Yf 1 l j;exact r0 Y1 0 o j;linarith only[ζ,m,n,s,u0,u1,h.b0,h.cz,u2,ut,ez,ezr,t0,y0,l,u4,j];linarith only[ζ,m,n,s,t,d,u1,h.b0,h.cz,u2,ut,erz,t0,y0,l,u4,u5];linarith only[ζ,m,n,s,u0,t,d,u1,h.b0,h.cz,ut,erz,t0,y0,l,u4,j];linarith only[ζ,m,n,s,u0,t,d,u1,h.b0,h.cz,u2,ut,erz,t0,y0,l,j];linarith only[ζ,m,n,s,u0,t,d,u1,h.b0,h.cz,u2,ut,erz,t0,y0,l,j];linarith only[ζ,m,n,s,t,d,h.b0,h.cz,ut,ez,erz,az,t0,y0,l,v1,u4];rcases h.zero67 with j|j|j|⟨j,u5⟩|j|j|j;exact g0 Yf 1 l j;exact r0 Y1 0 o j;linarith only[ζ,m,n,s,u0,t,h.b0,h.cz,u2,ut,ez,erz,t0,y0,l,u4,j];linarith only[ζ,m,n,s,t,d,u1,h.b0,h.cz,u2,ut,erz,t0,y0,l,j,u5];linarith only[ζ,m,n,s,u0,t,d,u1,h.b0,h.cz,ut,erz,t0,y0,l,u4,j];linarith only[ζ,m,n,s,u0,t,d,u1,h.b0,h.cz,u2,ut,v0,t0,y0,l,j];linarith only[ζ,m,n,s,u0,t,d,u1,h.b0,h.cz,u2,ut,erz,t0,y0,l,j];rcases h.zero67 with j|j|j|⟨j,u5⟩|j|j|j;exact g0 Yf 1 l j;exact r0 Y1 0 o j;linarith only[ζ,m,n,s,u0,t,h.b0,h.cz,u2,ut,ez,erz,t0,y0,l,u4,j];linarith only[ζ,m,n,s,t,d,u1,h.b0,h.cz,u2,ut,erz,t0,y0,l,j,u5];linarith only[ζ,m,n,s,u0,t,d,u1,h.b0,h.cz,ut,erz,t0,y0,l,u4,j];linarith only[ζ,m,n,s,u0,t,d,u1,h.b0,h.cz,u2,ut,v0,t0,y0,l,j];linarith only[ζ,m,n,s,u0,t,d,u1,h.b0,h.cz,u2,ut,erz,t0,y0,l,j]
  ·have tf:4*(k-r+w)≤ -512:=by clear ζ;omega
   rcases h.fix with u3|⟨u3,u9,y3⟩
   ·rcases h.neg hz with l|⟨l,o⟩
    ·obtain j|j:=ubS v3 (by decide) 63
     ·exact FQ.f6 Yh 0 t ez kwz tf j
     ·rcases h.vCases with x|⟨x,v9,y1,v7,y2,v4⟩
      ·obtain y|y:=ubV hb0 (by decide) (-2);linarith only[ζ,m,n,s,v2,h.b0,h.so,h.cz,u6,ut,ez,kwz,y0,u3,x,y];linarith only[ζ,m,n,s,u7,h.b0,h.so,h.cz,u6,ut,kwz,y0,u3,j,x,y]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv x
       linarith only[ζ,m,n,s,u7,h.b0,h.cz,u6,v8,tf,y0,l,x,v7,v4,ve]
    ·obtain j|j:=ubS v3 (by decide) 63
     ·exact FQ.f5 Yg 0 v2 t tf o j
     ·rcases h.vCases with x|⟨x,v9,y1,v7,y2,v4⟩
      ·obtain y|y:=ubV hb0 (by decide) (-2);linarith only[ζ,m,n,s,v2,h.b0,h.cz,u6,ut,ez,kwz,y0,u3,l,x,y];linarith only[ζ,m,n,s,u7,h.b0,h.cz,u6,ut,kwz,y0,u3,l,j,x,y]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv x
       obtain y|y:=ubS v3 (by decide) 64;exact FQ.f5 Yg 1 tf o x ve y;linarith only[ζ,m,n,s,u7,h.b0,h.cz,u6,v8,kz,y0,o,x,v4,ve,y]
   ·rcases h.cash67 with l|⟨l,o⟩;exact g0 Yf 0 u3 l;rcases h.uCases with j|⟨j,u5,v5,y4,y5⟩;obtain x|x:=ubS v3 (by decide) 63;exact FQ.f6 Yh 0 t ez kwz tf x;obtain y|y:=h.byT74 0;linarith only[u3,j,y];linarith only[ζ,m,n,s,v2,u7,h.b0,h.so,h.cz,u6,kwz,y0,u9,j,x,y];obtain x|x:=ubS v3 (by decide) 63;exact FQ.f6 Yh 0 t ez kwz tf x;obtain y|y:=step53 T 10;obtain u8|u8:=step53 w 0;linarith only[ζ,m,n,s,u7,h.b0,h.cz,uk,tf,y0,u9,o,j,v5,x,y,u8];linarith only[ζ,m,n,s,v2,h.b0,h.cz,u6,uk,ez,tf,y0,u9,o,j,v5,u8];rcases h.neg hz with u8|⟨u8,y6⟩;obtain v6|v6:=h.byT74 2;linarith only[um,y,v6];linarith only[ζ,m,n,s,v2,u7,h.b0,h.cz,u6,um,uk,y0,u9,x,u8,v6];linarith only[ζ,m,n,s,v2,u7,h.b0,h.cz,u6,um,kwz,y0,u9,o,v5,x,u8]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨m,j⟩|⟨m,j⟩;rcases hf with l|l;linarith only[ζ,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.cz,h.pay.pos,h.pay.floor,um,ut,av,uk,cm,hg,j,l];linarith only[ζ,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,m,j,l];linarith only[ζ,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,j]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.pay.pos
  have n:=h.q.he.2
  have s:=h.q.hi
  have d:=h.q.hc
  have u3:=h.pay.pole.1
  have u4:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with j|j;linarith only[ζ,d,n,s,h.q.ha,h.b0,h.cz,l,u3,un,av,hg,hk,hs,hL,hX,wax0,wax1,j];linarith only[ζ,d,n,s,u4,h.b0,h.cz,l,ut,uv,hg,hk,hs,hL,hX,wax0,wax1,j]
   ·rcases nu with j|j;linarith only[ζ,d,n,s,h.q.ha,h.b0,h.cz,l,u3,un,av,hg,hk,hs,wax0,wax1,wax2,wax3,j];linarith only[ζ,d,n,s,u4,h.b0,h.cz,l,ut,uv,hg,hk,hs,wax0,wax1,wax2,wax3,j]
   ·rcases nu with j|j;linarith only[ζ,d,n,s,h.q.ha,h.b0,h.cz,l,u3,un,av,hg,hk,hs,wax0,wax1,wax2,wax3,j];linarith only[ζ,d,n,s,u4,h.b0,h.cz,l,ut,uv,hg,hk,hs,wax0,wax1,wax2,wax3,j]
   ·rcases h.vCases with j|⟨j,v1,v2,v3,v4,u6⟩
    ·rcases h.cash67 with m|⟨m,u0⟩;linarith only[ζ,d,s,h.q.hr,h.q.hs,h.b0,h.cz,l,re,ut,hk,g0x0,wax0,wax1,wax2,j,m];rcases h.uCases with x|⟨x,o,u7,v5,v6⟩;linarith only[ζ,d,h.q.hr,h.q.hs,h.b0,h.cz,l,re,ue,hk,g0x0,wax0,wax1,wax2,j,m,x];linarith only[ζ,d,n,u4,h.b0,h.cz,l,uk,ur,hk,g0x0,wax0,wax1,wax2,j,u0,x,u7]
    ·have vr:=hv j
     obtain m|m:=h.byR74 0;linarith only[n,vr,m];linarith only[ζ,d,s,h.b0,h.cz,l,u3,ie,hk,hs,g0x0,wax0,wax1,wax2,j,u6,m]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j
   ·linarith only[ζ,n,s,h.q.ha,h.b0,h.cz,l,u3,un,av,cm,hk,hs,hX,lmu,xmu,g0x0,y,j]
   ·rcases uca nuq with m|⟨m,u0⟩
    ·linarith only[ζ,n,s,u4,h.b0,h.cz,l,ut,uv,cm,hk,hs,lmu,xmu,g0x0,y,j,m]
    ·rcases h.bucket hg with x|⟨x,o⟩|⟨x,o⟩|⟨x,o⟩
     ·exact g0 Yf 2 g0x0 x
     ·rcases h.vCases with u2|⟨u2,v7,v8,v9,y0,u8⟩
      ·rcases h.cash67 with u1|⟨u1,u9⟩;linarith only[ζ,s,h.q.hr,h.q.hs,h.b0,h.cz,l,re,ut,hk,xmu,g0x0,y,m,u0,o,u2,u1];rcases h.uCases with u5|⟨u5,y1,v0,y2,y3⟩;linarith only[ζ,h.q.hr,h.q.hs,h.b0,h.cz,l,re,ue,hk,xmu,g0x0,y,m,u0,o,u2,u1,u5];linarith only[ζ,n,u4,h.b0,h.cz,l,uk,ur,hk,xmu,g0x0,y,m,u0,o,u2,u9,u5,v0]
      ·have vr:=hv u2
       obtain u1|u1:=h.byR74 0;linarith only[n,vr,u1];linarith only[ζ,s,h.b0,h.cz,l,u3,ie,hk,hs,xmu,g0x0,y,m,u0,o,u2,u8,u1]
     ·linarith only[ζ,n,s,h.b0,h.cz,l,ut,uv,ue,hk,hs,rv,xmu,y,m,u0,x,o]
     ·linarith only[ζ,n,s,h.b0,h.cz,l,ut,uv,ue,hk,hs,rv,xmu,y,m,u0,x,o]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have m:=h.q.he.2
  have s:=h.q.hX
  have t:=h.q.hv.2
  have o:=h.q.hc
  have d:=h.q.hL
  have u2:=h.q.hv.1
  have u5:=h.q.ha
  have u7:=high.w2
  have u8:=h.pay.pole.1
  have u9:=h.pay.pos
  have v1:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun ζ=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact FQ.f8 Yi 1 u2 t u5 h.b0 h.so hg hw l wax0
   ·exact FQ.f8 Yi 2 u2 t u5 h.b0 h.so hg hw l wax0
   ·linarith only[ζ,o,s,m,t,u5,h.b0,h.cz,u9,u8,un,av,hg,la,l,wax0,wax1,wax2]
   ·linarith only[ζ,o,d,s,m,t,u5,h.b0,h.cz,u9,u8,un,av,hg,la,l,wax0,wax1]
   ·linarith only[ζ,o,m,t,u5,h.b0,h.cz,u9,u8,un,av,hg,la,l,wax0,wax1,wax2,wax3]
   ·obtain j|j:=h.byR74 178;linarith only[m,u2,t,u5,h.b0,h.so,hg,l,wax0,j];rcases h.vCases with n|⟨n,u3,v0,u6,v3,v5⟩;rcases h.uCases with u0|⟨u0,v2,v6,v8,v9⟩;linarith only[ζ,o,d,h.q.hi,u5,h.b0,h.cz,u9,u8,la,l,g0x0,wax0,wax1,wax2,j,n,u0];linarith only[ζ,o,d,m,h.q.hi,h.b0,h.so,h.cz,u9,um,hg,l,wax0,wax1,wax2,n,v2,v6];obtain u0|u0:=h.byR74 179;exact FQ.f6 Yh 1 m hg l wax0 u3 u6 u0;linarith only[ζ,o,d,h.q.hi,h.b0,h.cz,u8,v1,ie,l,g0x0,wax0,wax1,wax2,n,u3,v5,u0]
   ·rcases h.ubv high with ⟨j,x⟩|⟨j,x,u4,u1⟩|⟨j,x,u4,u1⟩|⟨j,x,u4,u1,v4⟩|⟨j,x,u4,u1,v4⟩;rcases h.cash67 with n|⟨n,u3⟩;exact g0 Yf 0 j n;obtain u0|u0:=h.byT74 174;rcases h.vCases with v7|⟨v7,y2,y3,y4,y0,y5⟩;linarith only[ζ,o,s,t,h.b0,h.cz,v1,av,ie,lm,l,g0x0,wax0,wax1,wax2,u3,u0,v7];exact g0 Yf 0 j y0;linarith only[ζ,o,s,m,u2,t,h.b0,h.cz,v1,av,lm,l,u7,g0x0,wax0,wax1,wax2,u0];obtain n|n:=step53 p 1653;linarith only[ζ,o,s,u2,t,h.b0,h.cz,ut,l,g0x0,wax0,wax1,wax2,j,x,u4,u1,n];rcases h.vCases with u0|⟨u0,v2,v6,v8,v9,y1⟩;linarith only[ζ,o,s,m,u5,h.b0,h.cz,ut,hg,lm,l,wax0,wax1,wax2,j,u4,n,u0];linarith only[ζ,o,s,m,t,h.b0,h.cz,u8,l,u7,g0x0,wax0,wax1,wax2,u1,u0,v2,y1];rcases h.vCases with n|⟨n,u3,v0,u6,v3,v5⟩;linarith only[ζ,o,s,m,h.b0,h.cz,ut,lm,l,high.w5,g0x0,wax0,wax1,wax2,j,x,u1,n];exact FQ.f6 Yh 2 m h.q.hi u7 u4 n u3;linarith only[ζ,o,s,u2,t,h.b0,h.cz,ut,ie,lm,l,g0x0,wax0,wax1,wax2,j,x,u1];linarith only[ζ,o,s,m,u2,h.b0,h.cz,ut,ie,lm,l,g0x0,wax0,wax1,wax2,j,x,u1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨j,x⟩|⟨j,x,u4,u1⟩|⟨j,x,u4,u1⟩|⟨j,x,u4,u1,v4⟩|⟨j,x,u4,u1,v4⟩;linarith only[ζ,o,d,s,m,u2,t,u5,h.b0,h.cz,v1,av,lm,l,g0x0,wax0,y7,x];linarith only[ζ,o,d,s,m,u2,t,h.b0,h.cz,ut,l,u7,g0x0,wax0,y7,j,u4,u1];linarith only[ζ,o,d,s,m,h.b0,h.cz,ut,ie,lm,l,u7,high.w5,g0x0,wax0,y7,j,u1];linarith only[ζ,o,d,s,u2,t,h.b0,h.cz,ut,ie,lm,l,g0x0,wax0,y7,j,x,u1];linarith only[ζ,o,d,s,m,u2,h.b0,h.cz,ut,ie,lm,l,g0x0,wax0,y7,j,x,u1]
    ·linarith only[ζ,o,d,s,m,u2,t,h.b0,h.cz,v1,ut,av,lm,l,u7,g0x0,wax1,ge8]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 g0x0 with j|⟨j,x⟩|j;linarith only[ζ,d,s,m,t,u5,h.b0,h.cz,u9,u8,un,av,la,l,g0x0,g0x1,y,j];linarith only[ζ,s,m,t,u5,h.b0,h.cz,u9,u8,un,av,la,l,g0x0,g0x1,y,j,x];rcases h.ubv high with ⟨n,u3⟩|⟨n,u3,v0,u6⟩|⟨n,u3,v0,u6⟩|⟨n,u3,v0,u6,v3⟩|⟨n,u3,v0,u6,v3⟩;rcases h.cash67 with u0|⟨u0,v2⟩;exact g0 Yf 0 n u0;linarith only[ζ,d,s,m,u2,t,h.b0,h.cz,v1,av,lm,l,u7,g0x0,g0x1,y,j,v2];linarith only[ζ,d,s,m,u2,t,h.b0,h.cz,ut,l,u7,g0x0,g0x1,y,j,n,v0,u6];linarith only[ζ,d,s,m,h.b0,h.cz,ut,ie,lm,l,u7,high.w5,g0x0,g0x1,y,j,n,u6];linarith only[ζ,d,s,u2,t,h.b0,h.cz,ut,ie,lm,l,g0x0,g0x1,y,j,n,u3,u6];linarith only[ζ,d,s,m,u2,h.b0,h.cz,ut,ie,lm,l,g0x0,g0x1,y,j,n,u3,u6]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 g0x0 with j|⟨j,x,u4⟩|j;linarith only[ζ,d,s,m,t,u5,h.b0,h.cz,u9,u8,un,av,la,l,g0x0,g0x1,y,j];linarith only[ζ,m,h.b0,h.cz,u9,u8,un,av,lm,la,l,u7,g0x0,g0x1,y,j,x,u4];linarith only[ζ,d,s,m,u2,t,h.b0,h.cz,v1,ut,av,lm,l,u7,g0x0,g0x1,y,j]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,d,s,m,h.q.hi,h.b0,h.cz,u9,u8,v1,un,av,lm,l,u7,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay71PriceProofF12863x223
