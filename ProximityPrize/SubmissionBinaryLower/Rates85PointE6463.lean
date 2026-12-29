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
section ProofsLocalPay71ScoreCaseF32x60x1109p0r0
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
theorem uCgn:Rules53 .f 32 ⟨11601606892,799835369,-10142051567,2499618374,2571409309,6642918915,-1117701023,785945816,682660580,120,0,200,-1919878594,10,195527790,0,37925588⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=h.q.hc
  have l:=h.q.he.1
  have m:=h.q.hv.2
  have n:=h.pay.pole.1
  have o:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -32 ∨ 0≤4*(k-r+w):=by omega
  refine LB fun ζ=>?_
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·rcases h.ucJ with ⟨t,x⟩|⟨t,x⟩|⟨t,x,u0,u4⟩|⟨t,x,u0,u4⟩|⟨t,x,u0,u4⟩|⟨t,x,u0,u4⟩|⟨t,x,u0,u4⟩
   ·linarith only[ζ,j,l,m,h.q.hr,h.bi,h.so,h.cz,un,yn,ezr,t0,l0,y0,t]
   ·obtain u1|u1:=step53 k (-1)
    ·linarith only[ζ,j,l,h.q.hv.1,m,h.q.hr,h.so,h.cz,n,ut,yn,t0,l0,y0,u1]
    ·rcases h.vCases with d|⟨d,u6,v1,v2,v3,u8⟩
     ·linarith only[ζ,j,l,h.q.hr,h.bi,h.cz,n,ut,yn,erz,t0,l0,y0,u1,d]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d
      linarith only[ζ,j,l,h.q.hi,h.bi,h.cz,n,yn,t0,l0,y0,x,d,u6,u8,vr]
   ·linarith only[ζ,j,l,m,h.bi,h.cz,n,ut,yn,ezr,erz,t0,l0,y0,x,u0]
   ·linarith only[ζ,j,l,m,h.bi,h.cz,n,ut,yn,ezr,erz,t0,l0,y0,x,u0]
   ·linarith only[ζ,j,l,m,h.bi,h.cz,n,ut,yn,ezr,erz,t0,l0,y0,x,u0]
   ·linarith only[ζ,j,l,m,h.bi,h.cz,n,ut,yn,ezr,erz,t0,l0,y0,x,u0]
   ·linarith only[ζ,j,l,m,h.bi,h.cz,n,ut,yn,ezr,erz,t0,l0,y0,x,u0]
  ·linarith only[ζ,j,o,l,m,h.q.hr,h.bi,h.cz,un,ut,yn,ezr,erz,t0,y0]
  ·have tf:4*(k-r+w)≤ -32:=by clear ζ;omega
   obtain t|t:=h.byR74 3
   ·linarith only[h.q.hv.1,ez,kwz,tf,t]
   ·obtain u1|u1:=ubV hb0 (by decide) (-2)
    ·linarith only[ζ,j,o,l,m,h.bi,h.cz,un,ut,uk,yn,kz,kwz,y0,u1]
    ·rcases h.neg hz with d|⟨d,u6⟩
     ·rcases h.vCases with s|⟨s,v4,v5,u9,v6,v0⟩
      ·rcases h.ucJ with ⟨u3,y⟩|⟨u3,y⟩|⟨u3,y,u2,u5⟩|⟨u3,y,u2,u5⟩|⟨u3,y,u2,u5⟩|⟨u3,y,u2,u5⟩|⟨u3,y,u2,u5⟩;linarith only[ζ,j,o,l,m,h.bi,h.so,h.cz,uk,yn,y0,t,u1,s,u3];obtain u7|u7:=step53 k (-1);linarith only[ζ,j,o,l,h.q.hv.1,m,h.so,h.cz,n,ut,ay,y0,t,u1,y,u7];linarith only[ζ,j,o,l,h.q.hi,h.bi,h.cz,n,ut,yn,y0,t,d,s,u7];linarith only[ζ,j,o,l,m,h.bi,h.so,h.cz,n,ut,ay,tf,y0,s,y,u2];linarith only[ζ,j,o,l,m,h.bi,h.so,h.cz,n,ut,ay,tf,y0,s,y,u2];linarith only[ζ,j,o,l,m,h.bi,h.so,h.cz,n,ut,ay,tf,y0,s,y,u2];linarith only[ζ,j,o,l,m,h.bi,h.so,h.cz,n,ut,ay,tf,y0,s,y,u2];linarith only[ζ,j,o,l,m,h.bi,h.so,h.cz,n,ut,ay,tf,y0,s,y,u2]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv s
       linarith only[ζ,j,o,l,h.q.hi,h.bi,h.cz,n,yn,tf,y0,d,s,u9,v0]
     ·obtain s|s:=h.byR74 4;linarith only[ζ,j,o,l,h.bi,h.cz,un,ut,yn,kwz,tf,y0,d,u6,s];linarith only[ζ,j,o,l,h.q.hi,h.bi,h.cz,un,ut,uv,yn,y0,u1,d,s]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hL
  have t:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨n,j⟩|⟨n,j⟩;rcases hf with m|m;rcases more (by clear ζ;omega) with l|l;linarith only[ζ,s,t,h.q.hv.1,h.bi,h.so,h.cz,un,ut,av,yn,cm,hg,ie,j,m,l];linarith only[ζ,s,t,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,cm,hg,ie,n,j,l];rcases more (by clear ζ;omega) with l|l;linarith only[ζ,s,t,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,cm,hg,ie,n,j,l];linarith only[ζ,s,t,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,cm,hg,ie,n,j,l];rcases hf with m|m;linarith only[ζ,s,t,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,cm,hg,ie,n,j,m];linarith only[ζ,s,t,h.q.hi,h.bi,h.so,h.cz,un,ut,av,yn,cm,hg,ie,ef,j,m]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.he.1
  have s:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with j|j;linarith only[ζ,s,l,h.q.ha,h.bi,h.so,h.cz,un,ut,av,yn,hg,ie,hk,hL,wax0,wax1,j];linarith only[ζ,s,l,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,hg,ie,hk,hL,wax0,wax1,j];rcases nu with j|j;linarith only[ζ,s,l,h.q.ha,h.bi,h.so,h.cz,un,ut,av,yn,hg,ie,hk,wax0,wax1,wax3,j];linarith only[ζ,s,l,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,hg,ie,hk,wax0,wax1,wax3,j];rcases nu with j|j;linarith only[ζ,s,l,h.q.ha,h.bi,h.so,h.cz,un,ut,av,yn,hg,ie,hk,wax0,wax1,wax3,j];linarith only[ζ,s,l,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,hg,ie,hk,wax0,wax1,wax3,j];linarith only[ζ,s,l,h.q.hs,h.bi,h.so,h.cz,un,ut,yn,ie,hk,rv,g0x0,wax0,wax2]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j;linarith only[ζ,l,h.q.ha,h.q.hs,h.bi,h.so,h.cz,un,ut,yn,cm,ie,hs,rv,lmu,g0x0,y,j];rcases h.bucket hg with m|⟨m,n⟩|⟨m,n⟩|⟨m,n⟩;linarith only[g0x0,m];linarith only[ζ,l,h.q.hi,h.q.hr,h.bi,h.so,h.cz,un,ut,yn,ie,hk,lmu,g0x0,y,j,n];rcases uca nuq with x|⟨x,o⟩;linarith only[ζ,h.q.hv.1,h.b0,h.bi,h.so,h.cz,un,ut,yn,ie,hk,lmu,y,j,m,n,x];linarith only[ζ,l,h.q.hs,h.bi,h.so,h.cz,un,ut,yn,ie,hk,rv,y,m,n,x,o];linarith only[ζ,l,h.q.hr,h.bi,h.so,h.cz,un,ut,yn,cm,ie,hk,rv,lmu,y,j,n]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have m:=h.q.hc
  have n:=h.q.hL
  have x:=h.q.he.1
  have o:=h.q.hi
  have u0:=h.q.hv.1
  have u2:=high.w2
  have u3:=h.pay.pole.1
  have u4:=h.q.ha
  have u6:=h.q.he.2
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
   ·exact FQ.f8 Y2 0 u0 h.q.hv.2 u4 h.b0 h.so hg hw j wax0
   ·exact FQ.f8 Y2 1 u0 h.q.hv.2 u4 h.b0 h.so hg hw j wax0
   ·linarith only[ζ,m,u6,u0,h.so,h.cz,un,ut,yn,hg,ie,la,hw,j,wax0,wax1,wax2]
   ·obtain s|s:=h.byR74 14;obtain l|l:=step53 k 17;linarith only[ζ,m,n,u0,h.bi,h.so,h.cz,un,ut,yn,hg,ie,la,j,wax0,wax1,l];linarith only[ζ,m,n,u6,h.bi,h.cz,un,ut,av,yn,hg,la,j,wax0,wax1,s,l];obtain l|l:=ubS (ubj a) (by decide) 0;linarith only[ζ,m,n,x,o,h.bi,h.cz,un,ut,ay,ie,j,g0x0,wax0,wax1,s,l];linarith only[ζ,m,n,x,o,h.bi,h.so,h.cz,un,ut,ya,hg,ie,j,wax0,wax1,l]
   ·linarith only[ζ,m,x,u4,h.bi,h.so,h.cz,un,ut,av,yn,hg,ie,j,wax0,wax1,wax3]
   ·obtain s|s:=step53 r 22;linarith only[ζ,m,n,u0,h.so,h.cz,un,ut,av,yn,hg,ie,la,j,wax0,wax2,s];obtain l|l:=h.byR74 11;rcases h.vCases with d|⟨d,u7,v3,v0,v4,v1⟩;rcases h.ueM high with ⟨t,u8⟩|t|⟨t,u8,v2,v5⟩|⟨t,u8,v2,v5⟩;linarith only[ζ,m,n,h.bi,h.so,h.cz,av,ay,ie,j,g0x0,wax0,wax2,s,l,d,t];linarith only[ζ,m,n,o,h.bi,h.cz,un,ut,yn,j,g0x0,wax0,wax2,s,l,d,t];linarith only[ζ,m,n,u6,u0,h.so,h.cz,u3,ut,ay,hg,ie,j,wax0,wax2,l,u8];linarith only[u6,u0,h.b0,h.so,hg,j,wax0,l,v2];linarith only[u6,hg,j,wax0,l,u7,v0];obtain d|d:=step53 w 42;obtain t|t:=ubS (ubj a) (by decide) 0;linarith only[ζ,m,n,x,o,h.bi,h.cz,un,ut,ay,ie,j,g0x0,wax0,wax2,l,t];linarith only[ζ,m,n,x,o,h.bi,h.cz,un,ut,ie,g0x0,wax0,wax2,l,d,t];obtain t|t:=step53 k 21;linarith only[ζ,m,n,u0,h.bi,h.so,h.cz,un,ut,ay,ie,j,g0x0,wax0,wax2,l,t];linarith only[ζ,m,n,o,h.bi,h.so,h.cz,un,ut,ay,ie,j,g0x0,wax0,wax2,d,t]
   ·rcases h.ubv high with ⟨s,u1⟩|⟨s,u1,u5,u9⟩|⟨s,u1,u5,u9⟩|⟨s,u1,u5,u9,v6⟩|⟨s,u1,u5,u9,v6⟩;linarith only[ζ,m,h.b0,h.bi,h.cz,av,yn,ay,ie,lm,j,u2,g0x0,wax0,wax1,wax2,s];obtain l|l:=h.byR74 10;linarith only[ζ,m,u0,u4,h.bi,h.cz,u3,ut,yn,ie,j,u2,g0x0,wax0,wax1,wax2,l];rcases h.vCases with d|⟨d,u7,v3,v0,v4,v1⟩;linarith only[ζ,m,x,o,h.bi,h.cz,u3,ut,yn,j,g0x0,wax0,wax1,wax2,u1,l,d];linarith only[ζ,m,o,h.bi,h.cz,u3,yn,ie,j,g0x0,wax0,wax1,wax2,l,d,u7,v1];linarith only[ζ,m,o,h.bi,h.cz,u3,ut,ay,ie,j,u2,g0x0,wax0,wax1,wax2,u1,u5];linarith only[ζ,m,x,o,h.bi,h.cz,u3,ut,ay,ie,lm,j,g0x0,wax0,wax1,wax2,u1];linarith only[ζ,m,x,o,h.bi,h.cz,u3,ut,ay,ie,lm,j,g0x0,wax0,wax1,wax2,u1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[ζ,m,n,x,o,h.bi,h.cz,un,ut,yn,ie,lm,j,u2,g0x0,wax0,y7]
    ·linarith only[ζ,m,n,x,o,h.bi,h.cz,un,ut,yn,ie,lm,j,u2,g0x0,wax1,ge8]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,n,x,u0,u4,h.bi,h.so,h.cz,un,ut,yn,ie,j,u2,g0x0,g0x1,y]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,n,x,u0,u4,h.bi,h.so,h.cz,un,ut,yn,ie,j,u2,g0x0,g0x1,y]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,n,x,u0,h.bi,h.so,h.cz,un,ut,yn,cm,ie,la,j,u2,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay71ScoreCaseF32x60x1109p0r0
