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
open ProximityPrize.SubmissionBinaryLower.LPR

section ProofsLocalPay71ScoreCaseP32x60x824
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
theorem uCgo:Rules53 .p 32 ⟨21154794155,5577398577,-24570021570,6091435566,6193592719,-3125109000,-3668396288,0,321572142,5000,0,6000,-3268964386,1482053253,267738187,50818005,340927270⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have o:=h.q.hL
  have d:=h.q.he.1
  have u0:=h.q.hX
  have u1:=h.pay.pole.1
  have u4:=h.q.hv.2
  have v1:=h.q.hv.1
  have v2:=h.q.hr
  have v5:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨l,j,t,u2⟩|⟨l,j,t,u2,v9⟩|⟨l,j⟩|⟨l,j,t⟩|⟨l,j⟩|⟨l,j,t⟩|⟨l,j,t⟩|⟨l,j⟩
  ·rcases h.ucJ with ⟨n,u3⟩|⟨n,u3⟩|⟨n,u3,u6,v0⟩|⟨n,u3,u6,v0⟩|⟨n,u3,u6,v0⟩|⟨n,u3,u6,v0⟩|⟨n,u3,u6,v0⟩
   ·obtain s|s:=h.byT74 0
    ·linarith only[ζ,m,d,v1,u4,h.bi,h.so,h.cz,ezr,l,j,t,u2,n,s]
    ·obtain x|x:=step53 k (-1)
     ·linarith only[ζ,m,v1,u4,v2,h.so,h.cz,re,ezr,l,j,t,u2,s,x]
     ·rcases h.vCases with y|⟨y,v6,y0,y1,v7,y5⟩
      ·linarith only[ζ,m,d,v2,h.bi,h.cz,uk,ezr,erz,j,t,u2,s,x,y]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y
       exact FQ.f1 Yv 0 n v7
   ·obtain s|s:=step53 k (-1)
    ·linarith only[ζ,m,v1,u4,v2,h.so,h.cz,u1,un,ezr,l,j,t,u2,s]
    ·rcases h.vCases with x|⟨x,y2,y6,y7,y8,y3⟩
     ·linarith only[ζ,m,d,h.q.hi,v2,h.bi,h.cz,ut,erz,j,t,u2,n,s,x]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv x
      linarith only[ζ,m,h.q.hi,h.bi,h.cz,u1,l,j,t,u2,u3,x,y2,y3,ve,vr]
   ·linarith only[ζ,m,d,u4,h.bi,h.so,h.cz,u1,un,ezr,l,j,t,u2,u3,u6]
   ·linarith only[ζ,m,d,u4,h.bi,h.so,h.cz,u1,un,ezr,l,j,t,u2,u3,u6]
   ·linarith only[ζ,m,d,u4,h.bi,h.so,h.cz,u1,un,ezr,l,j,t,u2,u3,u6]
   ·linarith only[ζ,m,d,u4,h.bi,h.so,h.cz,u1,un,ezr,l,j,t,u2,u3,u6]
   ·linarith only[ζ,m,d,u4,h.bi,h.so,h.cz,u1,un,ezr,l,j,t,u2,u3,u6]
  ·linarith only[ζ,m,d,v2,h.bi,h.so,un,ut,ez,ezr,l,j,t,u2,v9]
  ·linarith only[ζ,m,o,u0,d,h.bi,h.cz,un,ut,ez,ezr,erz,hz.hw,l,j]
  ·linarith only[ζ,m,o,u0,d,h.bi,un,ut,ez,ezr,erz,hz.hw,l,j,t]
  ·linarith only[ζ,m,o,u0,d,v1,v2,h.bi,h.cz,ut,ez,ezr,erz,l,j]
  ·linarith only[ζ,m,o,d,h.bi,h.cz,ut,uv,uk,ez,kz,kwz,l,j,t]
  ·linarith only[ζ,m,o,u0,d,h.bi,ut,uv,uk,ez,kz,kwz,l,j,t]
  ·rcases h.vCases with n|⟨n,u3,u6,v0,y9,v8⟩
   ·obtain s|s:=h.byR74 7;linarith only[v1,ez,kwz,l,s];obtain x|x:=ubV hb0 (by decide) (-3);linarith only[ζ,m,o,u0,u4,h.bi,h.so,h.cz,ut,uk,ez,kwz,j,n,x];rcases h.uCases with y|⟨y,v6,y0,y1,v7⟩;rcases h.ucJ with ⟨u9,u5⟩|⟨u9,u5⟩|⟨u9,u5,u7,v3⟩|⟨u9,u5,u7,v3⟩|⟨u9,u5,u7,v3⟩|⟨u9,u5,u7,v3⟩|⟨u9,u5,u7,v3⟩;obtain u8|u8:=h.byT74 0;linarith only[y,u9,u8];obtain v4|v4:=step53 k (-1);linarith only[ζ,m,o,u0,d,v1,u4,h.so,h.cz,j,s,x,y,u8,v4];linarith only[ζ,m,o,u0,h.q.hi,h.bi,h.so,h.cz,l,j,n,s,y,u8,v4];obtain u8|u8:=step53 k (-1);linarith only[ζ,m,o,u0,d,v1,u4,h.so,h.cz,u1,j,s,x,y,u8];linarith only[ζ,m,o,u0,h.q.hi,h.bi,h.so,h.cz,u1,l,j,n,s,y,u8];linarith only[ζ,m,o,u0,v5,h.bi,h.so,h.cz,u1,ez,l,j,n,y,u5,u7];linarith only[ζ,m,o,u0,v5,h.bi,h.so,h.cz,u1,ez,l,j,n,y,u5,u7];linarith only[ζ,m,o,u0,v5,h.bi,h.so,h.cz,u1,ez,l,j,n,y,u5,u7];linarith only[ζ,m,o,u0,v5,h.bi,h.so,h.cz,u1,ez,l,j,n,y,u5,u7];linarith only[ζ,m,o,u0,v5,h.bi,h.so,h.cz,u1,ez,l,j,n,y,u5,u7];linarith only[ζ,m,o,u0,u4,h.bi,h.cz,uk,ez,l,j,n,s,y,v6]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv n
    rcases h.neg hz with s|⟨s,y4⟩;linarith only[ζ,m,o,u0,h.q.hi,h.bi,h.cz,u1,l,j,n,v0,v8,ve,s];obtain x|x:=h.byR74 8;linarith only[l,n,ve,y4,x];linarith only[ζ,m,o,u0,d,u4,h.bi,h.cz,u1,kz,j,n,v8,s,x]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hX
  have t:=h.q.he.2
  have x:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases ucN cost hp with ⟨m,l⟩|⟨m,l,n⟩|⟨m,l,n⟩|⟨m,l⟩;rcases hf with j|j;linarith only[ζ,h.q.hL,s,t,h.q.hi,x,h.bi,h.so,h.cz,un,ut,uk,cm,hg,l,j];linarith only[ζ,h.q.hL,s,t,h.q.hi,x,h.bi,h.so,h.cz,un,ut,av,cm,hg,m,l,j];rcases hf with j|j;linarith only[ζ,h.q.hL,s,t,x,h.b0,h.bi,h.so,h.cz,ut,uv,cm,hg,l,n,j];linarith only[ζ,h.q.hL,s,t,x,h.bi,h.so,h.cz,un,ut,uv,av,cm,hg,l,n,j];rcases hf with j|j;linarith only[ζ,s,t,x,h.b0,h.bi,h.so,h.cz,ut,uv,cm,hg,m,l,n,j];obtain y|y:=step53 r 33;rcases h.vCases with o|⟨o,d,u1,u0,u2,u3⟩;linarith only[ζ,s,h.q.ha,h.bi,h.cz,ut,av,cm,ie,ef,her,hw,m,l,n,j,o];linarith only[hg,m,j,y,d,u0];linarith only[ζ,s,t,h.q.hi,x,h.bi,h.so,h.cz,un,ut,av,cm,m,l,n,j,y];linarith only[ζ,h.q.hL,s,t,h.q.hi,x,h.bi,h.cz,ut,uv,cm,ef,gr,hw,m,l]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.he.2
  have m:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with j|j;linarith only[ζ,m,l,h.bi,h.so,h.cz,un,ut,uv,av,hg,ie,hk,hL,hX,wax0,wax1,j];linarith only[ζ,m,l,h.bi,h.so,h.cz,un,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,j]
   ·rcases nu with j|j;linarith only[ζ,m,l,h.bi,h.so,h.cz,un,ut,uv,av,hg,ie,hk,wax0,wax1,wax2,wax3,j];linarith only[ζ,m,l,h.bi,h.so,h.cz,un,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,j]
   ·rcases nu with j|j;linarith only[ζ,m,l,h.bi,h.so,h.cz,un,ut,uv,av,hg,ie,hk,wax0,wax1,wax2,wax3,j];linarith only[ζ,m,l,h.bi,h.so,h.cz,un,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,j]
   ·rcases h.vCases with j|⟨j,x,o,d,u0,s⟩
    ·linarith only[ζ,m,h.bi,h.so,h.cz,re,ut,uk,ie,hk,hs,g0x0,wax0,wax1,wax2,j]
    ·have vr:=hv j
     obtain n|n:=h.byR74 0;linarith only[l,vr,n];linarith only[ζ,m,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ie,hk,g0x0,wax0,wax1,wax2,j,s,n]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j;linarith only[ζ,l,h.q.hv.2,h.b0,h.bi,h.so,h.cz,un,ut,av,cm,hk,hL,hX,lmu,g0x0,y,j];linarith only[ζ,l,h.q.hv.2,h.bi,h.so,h.cz,ut,uv,ue,cm,hk,rv,lmu,xmu,g0x0,y,j]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have n:=h.q.hv.2
  have s:=h.q.he.2
  have x:=h.q.hL
  have d:=h.q.hX
  have u0:=h.pay.pole.1
  have u2:=h.q.hc
  have u3:=h.q.hv.1
  have u9:=high.w2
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
   ·exact FQ.f8 Y2 0 u3 n h.q.ha h.b0 h.so hg hw m wax0
   ·exact FQ.f8 Y2 1 u3 n h.q.ha h.b0 h.so hg hw m wax0
   ·linarith only[ζ,u2,d,u3,n,h.so,h.cz,ut,av,hg,ie,la,hw,m,wax0,wax1,wax2]
   ·linarith only[ζ,u2,x,d,s,n,h.b0,h.bi,h.so,h.cz,ut,av,hg,la,m,wax0,wax1]
   ·linarith only[ζ,u2,s,n,h.b0,h.bi,h.so,h.cz,ut,av,hg,la,m,wax0,wax1,wax2,wax3]
   ·obtain j|j:=h.byR74 11;rcases h.vCases with t|⟨t,u4,v1,v3,v9,y0⟩;rcases h.uCases with l|⟨l,v0,v4,y2,y3⟩;obtain u5|u5:=step53 r 22;linarith only[ζ,u2,x,u3,n,h.q.ha,h.cz,u0,hg,ie,la,m,wax0,wax1,wax2,l,u5];rcases h.ueM high with ⟨o,v5⟩|o|⟨o,v5,y1,y4⟩|⟨o,v5,y1,y4⟩;obtain u7|u7:=h.byT74 0;linarith only[l,o,u7];obtain v6|v6:=ubS (ubj a) (by decide) 0;linarith only[ζ,u2,x,s,h.q.hi,h.bi,h.cz,ay,m,g0x0,wax0,wax1,wax2,t,l,u5,u7,v6];linarith only[ζ,u2,x,s,u3,n,h.so,h.cz,ya,hg,m,wax0,wax1,wax2,j,l,u7,v6];linarith only[ζ,u2,x,s,h.q.hi,h.bi,h.cz,u0,m,g0x0,wax0,wax1,wax2,t,l,u5,o];linarith only[ζ,u2,x,s,u3,n,h.so,h.cz,u0,hg,m,wax0,wax1,wax2,j,l,v5];linarith only[s,u3,h.b0,h.so,hg,m,wax0,j,y1];linarith only[s,u3,n,h.b0,h.so,hg,m,wax0,j,v4];linarith only[s,hg,m,wax0,j,u4,v3];linarith only[ζ,u2,x,h.q.hi,h.bi,h.so,h.cz,un,ut,uv,ie,g0x0,wax0,wax1,wax2,j]
   ·linarith only[ζ,u2,d,s,n,h.b0,h.bi,h.cz,ut,uv,u9,high.w5,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with j|⟨j,u1,u6,y5,y6,v2⟩;linarith only[ζ,u2,x,d,n,h.bi,h.cz,ut,av,ie,lm,m,u9,g0x0,wax0,wax1,j];linarith only[ζ,u2,x,d,s,n,h.bi,h.cz,u0,m,u9,g0x0,wax0,wax1,j,u1,v2]
    ·linarith only[ζ,u2,x,d,s,n,h.b0,h.bi,h.cz,ut,uv,u9,high.w5,g0x0,wax1,ge8]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases h.vCases with j|⟨j,u1,u6,y5,y6,v2⟩;rcases h.uCases with t|⟨t,u4,v1,v3,v9⟩;rcases hb2 g0x0 with l|⟨l,v0⟩|l;linarith only[ζ,x,d,n,h.bi,h.so,h.cz,u0,ie,la,m,g0x0,g0x1,y,j,t,l];linarith only[ζ,d,n,h.bi,h.so,h.cz,u0,ie,la,m,g0x0,g0x1,y,j,t,l,v0];linarith only[ζ,x,d,s,n,h.bi,h.cz,u0,lm,m,u9,g0x0,g0x1,y,j,t,l];rcases hb2 g0x0 with l|⟨l,v0⟩|l;linarith only[ζ,x,d,s,n,h.bi,h.so,h.cz,um,m,g0x0,g0x1,y,j,u4,v1,l];linarith only[ζ,d,s,n,h.bi,h.so,h.cz,um,m,g0x0,g0x1,y,j,u4,v1,l,v0];linarith only[ζ,x,d,n,h.bi,h.cz,um,ie,lm,m,g0x0,g0x1,y,j,u4,v1,l];rcases hb2 g0x0 with t|⟨t,u4⟩|t;linarith only[ζ,x,d,s,n,h.bi,h.so,h.cz,u0,m,g0x0,g0x1,y,j,u1,v2,t];linarith only[ζ,d,s,n,h.bi,h.so,h.cz,u0,m,g0x0,g0x1,y,j,u1,v2,t,u4];linarith only[ζ,x,d,s,n,h.bi,h.cz,u0,m,u9,g0x0,g0x1,y,j,u1,v2,t]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 g0x0 with j|⟨j,u1,u6⟩|j;linarith only[ζ,x,d,s,n,h.b0,h.bi,h.so,h.cz,ut,av,la,m,g0x0,g0x1,y,j];rcases h.vCases with t|⟨t,u4,v1,v3,v9,y0⟩;rcases h.uCases with l|⟨l,v0,v4,y2,y3⟩;rcases h.ubv high with ⟨u5,u8⟩|⟨u5,u8,v7,v8⟩|⟨u5,u8,v7,v8⟩|⟨u5,u8,v7,v8,y8⟩|⟨u5,u8,v7,v8,y8⟩;obtain o|o:=h.byT74 0;linarith only[l,u5,o];obtain u7|u7:=h.byR74 31;linarith only[s,u3,n,h.q.ha,lm,g0x0,u7];linarith only[ζ,h.q.he.1,h.bi,h.so,h.cz,ie,g0x0,g0x1,y,j,u1,u6,t,l,o,u7];obtain o|o:=h.byR74 31;linarith only[s,u3,n,h.q.ha,lm,g0x0,o];linarith only[ζ,h.q.he.1,h.bi,h.so,h.cz,u0,ie,g0x0,g0x1,y,j,u1,u6,t,l,o];obtain o|o:=step53 b 0;linarith only[ζ,h.q.hi,h.cz,u0,lm,la,m,g0x0,g0x1,y,j,u1,u6,t,l,u8,o];exact FQ.f4 Yc 0 s h.bi t u8 o;linarith only[ζ,u3,n,h.bi,h.so,h.cz,u0,ie,m,g0x0,g0x1,y,j,u1,u6,l,u8];linarith only[ζ,u3,n,h.bi,h.so,h.cz,u0,ie,m,g0x0,g0x1,y,j,u1,u6,l,u8];linarith only[ζ,s,n,h.bi,h.so,h.cz,um,m,g0x0,g0x1,y,j,u1,u6,t,v0,v4];obtain l|l:=h.byR74 32;linarith only[s,n,m,u9,g0x0,t,u4,l];linarith only[ζ,h.q.hi,h.bi,h.cz,u0,ie,m,g0x0,g0x1,y,j,u1,u6,t,u4,y0,l];linarith only[ζ,x,d,s,n,h.b0,h.bi,h.cz,ut,uv,u9,high.w5,g0x0,g0x1,y,j]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,x,d,s,n,h.bi,h.so,h.cz,ut,av,lm,la,m,u9,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay71ScoreCaseP32x60x824
