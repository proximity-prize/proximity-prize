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
open ProximityPrize.SubmissionBinaryLower.FQ renaming f7 → f0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f6 → g0
open ProximityPrize.SubmissionBinaryLower.LPR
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
theorem uCgk {P:ℤ} (hp0:256≤P):Rules53 .g P ⟨5062281047,4530750429,-4448158303,1579597192,2014714323,-3594311115,-974329748,0,65587260,2296515264,0,200,-1067524241,10,102286362,0,73153222⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:256≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have s:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨j,l,t,n⟩|⟨j,l⟩|⟨j,l⟩|⟨j,l⟩|⟨j,l⟩;linarith only[ζ,h.q.hc,h.q.hi,m,h.bi,h.cz,re,ut,uk,ezr,erz,j,l,n];linarith only[ζ,h.q.hc,h.q.hL,h.q.hi,m,h.q.hr,h.bi,h.cz,re,ut,hmin,ezr,erz,j,l];linarith only[ζ,h.q.hc,h.q.hL,h.q.hi,m,h.q.hr,h.bi,h.cz,ut,ue,hmin,erz,j,l];linarith only[ζ,h.q.hc,h.q.hL,h.q.hi,m,h.q.hr,h.bi,h.cz,ut,ue,hmin,erz,j,l];linarith only[ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,ut,uk,hmin,ez,kz,kwz,j,l]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:256≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.he.2
  have s:=h.q.hL
  have t:=h.q.ha
  have x:=h.q.hi
  have y:=h.q.hv.1
  have o:=h.q.hc
  have u3:=h.q.hp
  have u5:=h.q.hv.2
  have w9:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=u3;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨j,n⟩|⟨j,n⟩|⟨j,n,u6⟩|⟨j,n,u6⟩|⟨j,n⟩
  ·rcases hf with l|l;linarith only[ζ,o,s,m,x,h.bi,h.so,h.cz,un,ut,uv,uk,hmin,hg,n,l];linarith only[ζ,o,s,m,x,y,t,h.b0,h.so,h.cz,ut,av,hmin,hg,j,n,l]
  ·rcases hf with l|l
   ·linarith only[ζ,o,s,m,x,h.b0,h.so,h.cz,un,ut,uv,hmin,hg,j,n,l]
   ·rcases h.far1 hg more j with w6|w6
    ·obtain u8|u8:=ubV hwke (by decide) 172
     ·linarith only[ζ,o,s,m,y,t,h.b0,h.so,h.cz,ut,av,hmin,hg,j,n,l,u8]
     ·obtain u4|u4:=h.byH74 16
      ·linarith only[ζ,s,m,x,t,h.b0,h.so,h.cz,un,ut,av,cm,j,n,l,u8,u4]
      ·obtain u9|u9:=step53 k 122
       ·obtain d|d:=step53 i 0;linarith only[y,t,h.b0,h.so,hg,j,l,u4,u9,d];linarith only[ζ,o,s,m,y,t,h.b0,h.so,h.cz,ut,av,hg,j,n,l,u4,d]
       ·obtain d|d:=h.byH74 17;rcases h.vCases with u0|⟨u0,w7,k6,k7,k8,w8⟩;linarith only[ζ,s,m,x,t,h.bi,h.cz,ut,av,cm,hg,j,n,l,u9,d,u0];linarith only[ζ,s,m,x,h.b0,h.so,h.cz,w9,cm,hg,j,n,l,u4,u0,w7,w8];obtain u0|u0:=step53 k 129;linarith only[ζ,o,s,m,y,t,h.b0,h.so,h.cz,ut,av,hg,j,n,l,d,u0];obtain v0|v0:=h.byH74 18;rcases h.vCases with u1|⟨u1,k0,k9,l0,l1,k1⟩;linarith only[ζ,s,m,x,t,h.bi,h.cz,ut,av,cm,hg,j,n,l,u0,v0,u1];linarith only[ζ,s,m,x,h.b0,h.so,h.cz,w9,cm,hg,j,n,l,d,u1,k0,k1];obtain u1|u1:=ubS u3 (by decide) 166;linarith only[m,y,u5,t,h.b0,h.so,hg,j,l,v0,u1];obtain v1|v1:=h.byH74 19;linarith only[ζ,s,m,x,t,h.b0,h.so,h.cz,un,ut,av,cm,j,n,l,u1,v1];obtain v2|v2:=ubV hwke (by decide) 215;linarith only[m,y,u5,t,h.b0,h.so,hg,j,l,v1,v2];obtain v3|v3:=h.byH74 20;linarith only[ζ,s,m,x,t,h.b0,h.so,h.cz,un,ut,av,cm,j,n,l,v2,v3];obtain v4|v4:=ubS u3 (by decide) 184;linarith only[ζ,o,s,m,y,t,h.b0,h.so,h.cz,ut,av,hg,j,n,l,v3,v4];obtain v5|v5:=h.byH74 21;linarith only[ζ,s,m,x,t,h.b0,h.so,h.cz,un,ut,av,cm,j,n,l,v4,v5];obtain v6|v6:=step53 k 158;linarith only[ζ,o,s,m,y,t,h.b0,h.so,h.cz,ut,av,hg,j,n,l,v5,v6];obtain u7|u7:=h.byH74 22;linarith only[ζ,s,m,x,h.b0,h.so,h.cz,un,ut,av,cm,hg,j,n,l,v6,u7];obtain v7|v7:=step53 k 165;linarith only[ζ,o,s,m,y,t,h.b0,h.so,h.cz,ut,av,hg,j,n,l,u7,v7];obtain v8|v8:=h.byH74 23;rcases h.vCases with u2|⟨u2,k2,l2,l3,l4,k3⟩;linarith only[ζ,s,m,x,t,h.bi,h.cz,ut,av,cm,hg,j,n,l,v7,v8,u2];linarith only[ζ,s,m,x,h.b0,h.so,h.cz,w9,cm,hg,j,n,l,u7,u2,k2,k3];obtain u2|u2:=ubS u3 (by decide) 210;linarith only[m,y,u5,t,h.b0,h.so,hg,j,l,v8,u2];obtain v9|v9:=h.byH74 24;linarith only[ζ,s,m,x,t,h.b0,h.so,h.cz,un,ut,av,cm,j,n,l,u2,v9];obtain y0|y0:=ubV hwke (by decide) 269;linarith only[m,y,u5,t,h.b0,h.so,hg,j,l,v9,y0];obtain y1|y1:=h.byH74 25;linarith only[ζ,s,m,x,t,h.b0,h.so,h.cz,un,ut,av,cm,j,n,l,y0,y1];obtain y2|y2:=ubS u3 (by decide) 228;linarith only[ζ,o,s,m,y,t,h.b0,h.so,h.cz,ut,av,hg,j,n,l,y1,y2];obtain y3|y3:=h.byH74 26;linarith only[ζ,s,m,x,t,h.b0,h.so,h.cz,un,ut,av,cm,j,n,l,y2,y3];obtain y4|y4:=step53 k 194;linarith only[ζ,o,s,m,y,t,h.b0,h.so,h.cz,ut,av,hg,j,n,l,y3,y4];obtain y5|y5:=h.byH74 27;linarith only[ζ,s,m,x,h.b0,h.so,h.cz,un,ut,av,cm,hg,j,n,l,y4,y5];obtain y6|y6:=step53 k 201;linarith only[ζ,o,s,m,y,t,h.b0,h.so,h.cz,ut,av,hg,j,n,l,y5,y6];obtain y7|y7:=h.byH74 28;linarith only[ζ,s,m,x,h.b0,h.so,h.cz,un,ut,av,cm,hg,j,n,l,y6,y7];obtain y8|y8:=ubS u3 (by decide) 254;linarith only[m,y,u5,t,h.b0,h.so,hg,j,l,y7,y8];obtain y9|y9:=h.byH74 29;linarith only[ζ,s,m,x,t,h.b0,h.so,h.cz,un,ut,av,cm,j,n,l,y8,y9];obtain w0|w0:=ubV hwke (by decide) 323;linarith only[m,y,u5,t,h.b0,h.so,hg,j,l,y9,w0];obtain w1|w1:=h.byH74 30;linarith only[ζ,s,m,x,t,h.b0,h.so,h.cz,un,ut,av,cm,j,n,l,w0,w1];obtain w2|w2:=ubS u3 (by decide) 272;linarith only[ζ,o,s,m,y,t,h.b0,h.so,h.cz,ut,av,hg,j,n,l,w1,w2];obtain w3|w3:=h.byH74 31;linarith only[ζ,s,m,x,t,h.b0,h.so,h.cz,un,ut,av,cm,j,n,l,w2,w3];obtain w4|w4:=step53 k 230;linarith only[ζ,o,s,m,y,t,h.b0,h.so,h.cz,ut,av,hg,j,n,l,w3,w4];obtain w5|w5:=h.byH74 32;linarith only[ζ,s,m,x,h.b0,h.so,h.cz,un,ut,av,cm,hg,j,n,l,w4,w5];linarith only[ζ,o,s,m,x,y,t,h.b0,h.so,h.cz,ut,av,hg,j,n,l,w5]
    ·linarith only[ζ,s,m,x,y,t,h.b0,h.so,h.cz,ut,av,cm,hmin,j,n,l,w6]
  ·rcases id hp with l|⟨l,k4⟩|l;exact FQ.f4 Y1w 0 hmin j l;linarith only[ζ,m,x,h.b0,h.so,h.cz,un,ut,uv,cm,hmin,gr,her,j,u6,k4];linarith only[ζ,s,m,x,h.bi,h.cz,un,ut,uv,cm,hmin,gr,her,hw,u6,l]
  ·linarith only[ζ,s,m,x,h.bi,h.cz,un,ut,uv,cm,hmin,gr,her,hw,j,u6]
  ·linarith only[ζ,s,m,x,u5,h.bi,h.cz,ut,uv,cm,hmin,gr,her,hw,j,n]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:256≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.hi
  have m:=h.q.he.2
  have n:=h.q.hc
  have s:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with j|j;linarith only[ζ,n,m,l,s,h.q.ha,h.b0,h.so,h.cz,ut,av,hmin,hg,hk,hL,wax0,wax1,j];linarith only[ζ,n,m,l,h.b0,h.so,h.cz,un,ut,uv,hmin,hg,hk,hL,wax0,wax1,j];rcases nu with j|j;linarith only[ζ,n,m,l,s,h.q.ha,h.b0,h.so,h.cz,ut,av,hmin,hg,hk,wax0,wax1,wax3,j];linarith only[ζ,n,m,l,h.q.hv.2,h.b0,h.so,h.cz,ut,uv,hmin,hg,hk,wax0,wax1,wax3,j];rcases nu with j|j;linarith only[ζ,n,m,l,s,h.q.ha,h.b0,h.so,h.cz,ut,av,hmin,hg,hk,lmu,wax0,wax3,j];linarith only[ζ,n,m,l,h.b0,h.so,h.cz,un,ut,uv,hmin,hg,hk,lmu,wax0,wax3,j];linarith only[ζ,n,l,h.b0,h.so,h.cz,re,ut,ur,ue,hmin,hk,rv,g0x0,wax0,wax2]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j;linarith only[ζ,m,l,s,h.q.ha,h.b0,h.so,h.cz,ut,av,cm,hmin,hk,hL,lmu,g0x0,y,j];linarith only[ζ,m,l,h.b0,h.so,h.cz,ut,uv,ue,cm,hmin,hk,rv,lmu,g0x0,y,j]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:256≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have l:=h.q.hi
  have t:=h.q.he.2
  have x:=h.q.hc
  have o:=h.q.hL
  have v5:=h.q.ha
  have w0:=high.w5
  have w9:=high.w2
  have k0:=h.q.hv.1
  have k9:=h.pay.pole.1
  have l7:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=j;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun ζ=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[k0,l7,v5,h.b0,h.so,hmin,hg,hw,j,wax0]
   ·linarith only[k0,l7,v5,h.b0,h.so,hmin,hg,hw,j,wax0]
   ·linarith only[ζ,x,t,k0,h.b0,h.so,h.cz,ut,av,hmin,hg,la,hw,j,wax0,wax1,wax2]
   ·rcases h.uCases with s|⟨s,v4,k1,k5,l1⟩;linarith only[ζ,x,o,t,l,k0,h.b0,h.so,h.cz,k9,hmin,hg,la,j,wax0,wax1,s];linarith only[ζ,x,o,t,l,k0,h.b0,h.so,h.cz,um,hmin,hg,j,wax0,wax1,v4,k1]
   ·linarith only[ζ,x,t,l,k0,h.b0,h.so,h.cz,ut,av,hmin,hg,la,j,wax0,wax1,wax3]
   ·rcases h.uCases with s|⟨s,v4,k1,k5,l1⟩;obtain m|m:=ubV hgap (by decide) 38;linarith only[ζ,x,o,l,h.b0,h.so,h.cz,k9,uv,hmin,hg,ie,j,wax0,wax2,s,m];obtain n|n:=h.byH74 16;linarith only[ζ,x,o,t,k0,h.b0,h.so,h.cz,k9,la,j,g0x0,wax0,wax2,s,m,n];linarith only[ζ,x,o,t,l,k0,h.b0,h.so,h.cz,k9,hg,la,j,wax0,wax2,s,n];linarith only[ζ,x,o,t,l,k0,h.b0,h.so,h.cz,um,hmin,hg,j,wax0,wax2,v4,k1]
   ·rcases h.ubv high with ⟨s,v4⟩|⟨s,v4,k1,k5⟩|⟨s,v4,k1,k5⟩|⟨s,v4,k1,k5,l1⟩|⟨s,v4,k1,k5,l1⟩
    ·rcases h.vCases with m|⟨m,y5,k2,k6,k7,k8⟩
     ·obtain n|n:=h.byT74 0
      ·linarith only[ζ,x,t,l,h.bi,h.cz,av,hmin,lm,w0,g0x0,wax0,wax1,wax2,s,m,n]
      ·rcases h.cash67 with u5|⟨u5,y4⟩
       ·exact FQ.f1 Yv 0 s u5
       ·obtain u0|u0:=ubV hgre (by decide) 1
        ·obtain d|d:=step53 e 0
         ·linarith only[ζ,x,l,h.bi,h.cz,av,hmin,lm,j,w9,g0x0,wax0,wax1,wax2,m,n,d]
         ·rcases h.uCases with u1|⟨u1,l8,l4,l9,m0⟩
          ·obtain u2|u2:=step53 p 1682
           ·obtain u3|u3:=step53 w 341;linarith only[ζ,x,t,l,h.bi,h.cz,yn,ya,hmin,hg,j,wax0,wax1,wax2,m,y4,u1,u2,u3];obtain u4|u4:=h.byH74 16;linarith only[ζ,x,t,l,h.bi,h.cz,lm,j,g0x0,wax0,wax1,wax2,m,n,u1,u3,u4];obtain w1|w1:=ubV hrp (by decide) (-46);obtain w3|w3:=h.byH74 17;exact g0 Y1x 0 j g0x0 u0 w1 w3;obtain y8|y8:=ubV hrp (by decide) (-49);obtain w4|w4:=ubV hkpe (by decide) 61;exact f0 Y1y 0 j g0x0 wax0 u0 d y8 w4;obtain y9|y9:=h.byH74 18;exact f0 Y1y 1 t j wax0 y8 w4 y9;obtain v6|v6:=step53 k 253;linarith only[ζ,x,h.bi,h.cz,lm,j,g0x0,wax0,wax1,wax2,m,y4,u0,d,u1,u2,y9,v6];obtain u6|u6:=h.byH74 19;linarith only[ζ,x,t,l,v5,h.bi,h.cz,j,g0x0,wax0,wax1,wax2,m,y4,u1,u2,v6,u6];obtain y1|y1:=ubV hkpe (by decide) 67;exact f0 Y1y 2 j g0x0 wax0 u0 d u6 y1;obtain y2|y2:=h.byH74 20;linarith only[ζ,x,t,l,h.bi,h.cz,j,w0,g0x0,wax0,wax1,wax2,m,y4,u1,u2,y1,y2];obtain v9|v9:=ubV hrp (by decide) (-57);obtain v7|v7:=ubV hkpe (by decide) 71;exact f0 Y1y 3 j g0x0 wax0 u0 d v9 v7;obtain y3|y3:=h.byH74 21;exact f0 Y1y 4 t j wax0 v9 v7 y3;obtain y0|y0:=step53 k 293;linarith only[ζ,x,h.bi,h.cz,lm,j,g0x0,wax0,wax1,wax2,m,y4,u0,d,u1,u2,y3,y0];obtain u8|u8:=h.byH74 22;linarith only[ζ,x,t,l,v5,h.bi,h.cz,j,g0x0,wax0,wax1,wax2,m,y4,u1,u2,y0,u8];obtain v1|v1:=ubV hkpe (by decide) 77;exact f0 Y1y 5 j g0x0 wax0 u0 d u8 v1;obtain v2|v2:=h.byH74 23;linarith only[ζ,x,t,l,h.bi,h.cz,j,w0,g0x0,wax0,wax1,wax2,m,y4,u1,u2,v1,v2];obtain u9|u9:=ubV hgap (by decide) 64;linarith only[ζ,x,l,h.bi,h.cz,lm,j,g0x0,wax0,wax1,wax2,m,y4,d,u1,u2,v2,u9];obtain v0|v0:=ubV hkpe (by decide) 81;exact f0 Y1y 6 j g0x0 wax0 u0 d u9 v0;obtain u7|u7:=h.byH74 24;exact g0 Y1x 1 t wax0 u9 v0 u7;obtain v8|v8:=step53 w 533;linarith only[ζ,x,t,l,v5,h.bi,h.cz,hg,j,wax0,wax1,wax2,m,y4,u1,u2,u7,v8];obtain v3|v3:=h.byH74 25;linarith only[ζ,x,t,l,h.bi,h.cz,lm,j,g0x0,wax0,wax1,wax2,m,y4,u1,u2,v8,v3];obtain y6|y6:=ubV hkpe (by decide) 87;exact f0 Y1y 7 j g0x0 wax0 u0 d v3 y6;obtain w6|w6:=h.byH74 26;linarith only[ζ,x,t,l,h.bi,h.cz,lm,w0,g0x0,wax0,wax1,wax2,m,y4,u1,u2,y6,w6];obtain w7|w7:=ubV hkpe (by decide) 90;exact f0 Y1y 8 j g0x0 wax0 u0 d w6 w7;linarith only[ζ,x,l,h.bi,h.cz,lm,j,g0x0,wax0,wax1,wax2,m,y4,u0,d,u1,u2,w7];linarith only[ζ,x,l,h.bi,h.cz,lm,j,g0x0,wax0,wax1,wax2,m,y4,d,u1,u2,y2,v9];linarith only[ζ,x,l,h.bi,h.cz,lm,j,g0x0,wax0,wax1,wax2,m,y4,d,u1,u2,w3,y8];linarith only[ζ,x,l,h.bi,h.cz,j,w0,g0x0,wax0,wax1,wax2,m,y4,d,u1,u2,u4,w1]
           ·obtain u3|u3:=step53 w 341
            ·linarith only[ζ,x,t,l,v5,h.bi,h.cz,hmin,hg,j,wax0,wax1,wax2,m,n,u1,u3]
            ·obtain u4|u4:=h.byH74 16
             ·linarith only[ζ,x,t,l,h.bi,h.cz,lm,j,g0x0,wax0,wax1,wax2,m,n,u1,u3,u4]
             ·obtain w1|w1:=ubV hrp (by decide) (-46)
              ·obtain w3|w3:=h.byH74 17
               ·exact g0 Y1x 0 j g0x0 u0 w1 w3
               ·obtain y8|y8:=ubV hrp (by decide) (-49)
                ·obtain w4|w4:=ubV hkpe (by decide) 61
                 ·exact f0 Y1y 0 j g0x0 wax0 u0 d y8 w4
                 ·obtain y9|y9:=h.byH74 18
                  ·exact f0 Y1y 1 t j wax0 y8 w4 y9
                  ·obtain v6|v6:=step53 p 2002
                   ·obtain u6|u6:=step53 k 253;linarith only[ζ,x,h.bi,h.cz,lm,j,g0x0,wax0,wax1,wax2,m,n,u0,d,u1,y9,u6];obtain y1|y1:=h.byH74 19;linarith only[ζ,x,t,l,v5,h.bi,h.cz,j,g0x0,wax0,wax1,wax2,m,y4,u1,v6,u6,y1];obtain y2|y2:=ubV hkpe (by decide) 67;exact f0 Y1y 2 j g0x0 wax0 u0 d y1 y2;obtain v9|v9:=h.byH74 20;linarith only[ζ,x,t,l,h.bi,h.cz,j,w0,g0x0,wax0,wax1,wax2,m,y4,u1,v6,y2,v9];obtain v7|v7:=ubV hrp (by decide) (-57);obtain y3|y3:=ubV hkpe (by decide) 71;exact f0 Y1y 3 j g0x0 wax0 u0 d v7 y3;obtain y0|y0:=h.byH74 21;exact f0 Y1y 4 t j wax0 v7 y3 y0;obtain u8|u8:=step53 k 293;linarith only[ζ,x,h.bi,h.cz,lm,j,g0x0,wax0,wax1,wax2,m,y4,u0,d,u1,v6,y0,u8];obtain v1|v1:=h.byH74 22;linarith only[ζ,x,t,l,v5,h.bi,h.cz,j,g0x0,wax0,wax1,wax2,m,y4,u1,v6,u8,v1];obtain v2|v2:=ubV hkpe (by decide) 77;exact f0 Y1y 5 j g0x0 wax0 u0 d v1 v2;obtain u9|u9:=h.byH74 23;linarith only[ζ,x,t,l,h.bi,h.cz,j,w0,g0x0,wax0,wax1,wax2,m,y4,u1,v6,v2,u9];obtain v0|v0:=ubV hgap (by decide) 64;linarith only[ζ,x,l,h.bi,h.cz,lm,j,g0x0,wax0,wax1,wax2,m,y4,d,u1,v6,u9,v0];obtain u7|u7:=ubV hkpe (by decide) 81;exact f0 Y1y 6 j g0x0 wax0 u0 d v0 u7;obtain v8|v8:=h.byH74 24;exact g0 Y1x 1 t wax0 v0 u7 v8;obtain v3|v3:=step53 w 533;linarith only[ζ,x,t,l,v5,h.bi,h.cz,hg,j,wax0,wax1,wax2,m,y4,u1,v6,v8,v3];obtain y6|y6:=h.byH74 25;linarith only[ζ,x,t,l,h.bi,h.cz,lm,j,g0x0,wax0,wax1,wax2,m,y4,u1,v6,v3,y6];obtain w6|w6:=ubV hkpe (by decide) 87;exact f0 Y1y 7 j g0x0 wax0 u0 d y6 w6;obtain w7|w7:=h.byH74 26;linarith only[ζ,x,t,l,h.bi,h.cz,lm,w0,g0x0,wax0,wax1,wax2,m,y4,u1,v6,w6,w7];obtain w8|w8:=ubV hkpe (by decide) 90;exact f0 Y1y 8 j g0x0 wax0 u0 d w7 w8;linarith only[ζ,x,l,h.bi,h.cz,lm,j,g0x0,wax0,wax1,wax2,m,y4,u0,d,u1,v6,w8];linarith only[ζ,x,l,h.bi,h.cz,lm,j,g0x0,wax0,wax1,wax2,m,y4,d,u1,v6,v9,v7]
                   ·obtain u6|u6:=step53 k 253;linarith only[ζ,x,h.bi,h.cz,lm,j,g0x0,wax0,wax1,wax2,m,n,u0,d,u1,y9,u6];obtain y1|y1:=h.byH74 19;linarith only[ζ,x,t,l,v5,h.bi,h.cz,j,g0x0,wax0,wax1,wax2,m,n,u1,u6,y1];obtain y2|y2:=ubV hkpe (by decide) 67;exact f0 Y1y 2 j g0x0 wax0 u0 d y1 y2;obtain v9|v9:=h.byH74 20;linarith only[ζ,x,t,l,h.bi,h.cz,lm,w0,g0x0,wax0,wax1,wax2,m,n,u1,y2,v9];obtain v7|v7:=ubV hrp (by decide) (-57);obtain y3|y3:=ubV hkpe (by decide) 71;exact f0 Y1y 3 j g0x0 wax0 u0 d v7 y3;obtain y0|y0:=h.byH74 21;exact f0 Y1y 4 t j wax0 v7 y3 y0;obtain u8|u8:=step53 p 2322;obtain v1|v1:=step53 k 293;linarith only[ζ,x,h.bi,h.cz,lm,j,g0x0,wax0,wax1,wax2,m,n,u0,d,u1,y0,v1];obtain v2|v2:=h.byH74 22;linarith only[ζ,x,t,l,v5,h.bi,h.cz,j,g0x0,wax0,wax1,wax2,m,y4,u1,u8,v1,v2];obtain u9|u9:=ubV hkpe (by decide) 77;exact f0 Y1y 5 j g0x0 wax0 u0 d v2 u9;obtain v0|v0:=h.byH74 23;linarith only[ζ,x,t,l,h.bi,h.cz,j,w0,g0x0,wax0,wax1,wax2,m,y4,u1,u8,u9,v0];obtain u7|u7:=ubV hgap (by decide) 64;linarith only[ζ,x,l,h.bi,h.cz,lm,j,g0x0,wax0,wax1,wax2,m,y4,d,u1,u8,v0,u7];obtain v8|v8:=ubV hkpe (by decide) 81;exact f0 Y1y 6 j g0x0 wax0 u0 d u7 v8;obtain v3|v3:=h.byH74 24;exact g0 Y1x 1 t wax0 u7 v8 v3;obtain y6|y6:=step53 w 533;linarith only[ζ,x,t,l,v5,h.bi,h.cz,hg,j,wax0,wax1,wax2,m,y4,u1,u8,v3,y6];obtain w6|w6:=h.byH74 25;linarith only[ζ,x,t,l,h.bi,h.cz,lm,j,g0x0,wax0,wax1,wax2,m,y4,u1,u8,y6,w6];obtain w7|w7:=ubV hkpe (by decide) 87;exact f0 Y1y 7 j g0x0 wax0 u0 d w6 w7;obtain w8|w8:=h.byH74 26;linarith only[ζ,x,t,l,h.bi,h.cz,lm,w0,g0x0,wax0,wax1,wax2,m,y4,u1,u8,w7,w8];obtain k4|k4:=ubV hkpe (by decide) 90;exact f0 Y1y 8 j g0x0 wax0 u0 d w8 k4;linarith only[ζ,x,l,h.bi,h.cz,lm,j,g0x0,wax0,wax1,wax2,m,y4,u0,d,u1,u8,k4];obtain v1|v1:=step53 k 293;linarith only[ζ,x,h.bi,h.cz,lm,j,g0x0,wax0,wax1,wax2,m,n,u0,d,u1,y0,v1];obtain v2|v2:=h.byH74 22;linarith only[ζ,x,t,l,v5,h.bi,h.cz,j,g0x0,wax0,wax1,wax2,m,n,u1,v1,v2];obtain u9|u9:=ubV hkpe (by decide) 77;exact f0 Y1y 5 j g0x0 wax0 u0 d v2 u9;obtain v0|v0:=h.byH74 23;linarith only[ζ,x,t,l,h.bi,h.cz,lm,w0,g0x0,wax0,wax1,wax2,m,n,u1,u9,v0];obtain u7|u7:=ubV hgap (by decide) 64;linarith only[ζ,x,l,h.bi,h.cz,lm,j,g0x0,wax0,wax1,wax2,m,n,d,u1,v0,u7];obtain v8|v8:=ubV hkpe (by decide) 81;exact f0 Y1y 6 j g0x0 wax0 u0 d u7 v8;obtain v3|v3:=h.byH74 24;exact g0 Y1x 1 t wax0 u7 v8 v3;obtain y6|y6:=step53 w 533;linarith only[ζ,x,t,l,v5,h.bi,h.cz,hg,j,wax0,wax1,wax2,m,n,u1,v3,y6];obtain w6|w6:=h.byH74 25;linarith only[ζ,x,t,l,h.bi,h.cz,lm,j,g0x0,wax0,wax1,wax2,m,n,u1,y6,w6];obtain w7|w7:=ubV hkpe (by decide) 87;exact f0 Y1y 7 j g0x0 wax0 u0 d w6 w7;obtain w8|w8:=h.byH74 26;linarith only[ζ,x,t,l,h.bi,h.cz,lm,w0,g0x0,wax0,wax1,wax2,m,n,u1,w7,w8];obtain k4|k4:=ubV hkpe (by decide) 90;exact f0 Y1y 8 j g0x0 wax0 u0 d w8 k4;linarith only[ζ,x,l,h.bi,h.cz,lm,j,g0x0,wax0,wax1,wax2,m,n,u0,d,u1,k4];linarith only[ζ,x,l,h.bi,h.cz,lm,j,g0x0,wax0,wax1,wax2,m,n,d,u1,v9,v7]
                ·linarith only[ζ,x,l,h.bi,h.cz,lm,j,g0x0,wax0,wax1,wax2,m,n,d,u1,w3,y8]
              ·linarith only[ζ,x,l,h.bi,h.cz,w0,g0x0,wax0,wax1,wax2,m,n,d,u1,u4,w1]
          ·linarith only[ζ,x,t,l,h.bi,h.cz,um,hmin,lm,j,g0x0,wax0,wax1,wax2,m,n,l4]
        ·linarith only[ζ,x,t,k0,v5,h.bi,h.cz,av,hmin,j,w9,g0x0,wax0,wax1,wax2,n,u0]
     ·exact FQ.f1 Yv 0 s k7
    ·rcases h.vCases with m|⟨m,y5,k2,k6,k7,k8⟩;obtain n|n:=step53 e 0;linarith only[ζ,x,l,k0,h.bi,h.cz,ut,hmin,j,w9,g0x0,wax0,wax1,wax2,s,v4,n];linarith only[ζ,x,l,v5,h.bi,h.cz,ut,hmin,j,g0x0,wax0,wax1,wax2,s,k1,m,n];linarith only[ζ,x,t,l,h.bi,h.cz,k9,hmin,j,w9,g0x0,wax0,wax1,wax2,m,y5,k8]
    ·rcases h.vCases with m|⟨m,y5,k2,k6,k7,k8⟩;obtain n|n:=ubV hgre (by decide) 1;obtain u5|u5:=step53 p 828;obtain u0|u0:=step53 k 213;linarith only[t,hmin,lm,j,g0x0,wax0,v4,m,u0];obtain d|d:=h.byH74 16;linarith only[ζ,x,t,l,h.bi,h.cz,ut,j,g0x0,wax0,wax1,wax2,s,k5,m,u5,u0,d];linarith only[ζ,x,t,h.bi,h.cz,ut,j,w0,g0x0,wax0,wax1,wax2,s,v4,k5,m,u5,d];obtain u0|u0:=step53 e 0;exact FQ.f3 Yw 0 l v4 m u0;obtain d|d:=step53 w 341;linarith only[ζ,x,t,l,v5,h.bi,h.cz,ut,hmin,hg,j,wax0,wax1,wax2,s,m,d];obtain u1|u1:=h.byH74 16;linarith only[ζ,x,t,l,h.bi,h.cz,ut,lm,j,g0x0,wax0,wax1,wax2,s,m,d,u1];obtain u2|u2:=ubV hrp (by decide) (-46);obtain u3|u3:=h.byH74 17;exact g0 Y1x 0 j g0x0 n u2 u3;obtain u4|u4:=ubV hrp (by decide) (-49);obtain w1|w1:=ubV hkpe (by decide) 61;exact f0 Y1y 0 j g0x0 wax0 n u0 u4 w1;obtain w3|w3:=h.byH74 18;exact f0 Y1y 1 t j wax0 u4 w1 w3;obtain y8|y8:=step53 k 253;linarith only[t,lm,j,g0x0,wax0,v4,m,w3,y8];obtain w4|w4:=h.byH74 19;linarith only[ζ,x,t,l,v5,h.bi,h.cz,ut,j,g0x0,wax0,wax1,wax2,s,m,y8,w4];obtain y9|y9:=ubV hkpe (by decide) 67;exact f0 Y1y 2 j g0x0 wax0 n u0 w4 y9;obtain v6|v6:=h.byH74 20;linarith only[ζ,x,t,l,h.bi,h.cz,ut,lm,w0,g0x0,wax0,wax1,wax2,s,m,y9,v6];obtain u6|u6:=ubV hrp (by decide) (-57);obtain y1|y1:=ubV hkpe (by decide) 71;exact f0 Y1y 3 j g0x0 wax0 n u0 u6 y1;obtain y2|y2:=h.byH74 21;exact f0 Y1y 4 t j wax0 u6 y1 y2;obtain v9|v9:=step53 k 293;linarith only[t,lm,j,g0x0,wax0,v4,m,y2,v9];obtain v7|v7:=h.byH74 22;linarith only[ζ,x,t,l,v5,h.bi,h.cz,ut,j,g0x0,wax0,wax1,wax2,s,m,v9,v7];obtain y3|y3:=ubV hkpe (by decide) 77;exact f0 Y1y 5 j g0x0 wax0 n u0 v7 y3;obtain y0|y0:=h.byH74 23;linarith only[ζ,x,t,l,h.bi,h.cz,ut,lm,w0,g0x0,wax0,wax1,wax2,s,m,y3,y0];obtain u8|u8:=ubV hgap (by decide) 64;linarith only[ζ,x,l,h.bi,h.cz,ut,lm,j,g0x0,wax0,wax1,wax2,s,m,u0,y0,u8];obtain v1|v1:=ubV hkpe (by decide) 81;exact f0 Y1y 6 j g0x0 wax0 n u0 u8 v1;obtain v2|v2:=h.byH74 24;exact g0 Y1x 1 t wax0 u8 v1 v2;obtain u9|u9:=step53 w 533;linarith only[ζ,x,t,l,v5,h.bi,h.cz,ut,hg,j,wax0,wax1,wax2,s,m,v2,u9];obtain v0|v0:=h.byH74 25;linarith only[ζ,x,t,l,h.bi,h.cz,ut,lm,j,g0x0,wax0,wax1,wax2,s,m,u9,v0];obtain u7|u7:=ubV hkpe (by decide) 87;exact f0 Y1y 7 j g0x0 wax0 n u0 v0 u7;obtain v8|v8:=h.byH74 26;linarith only[ζ,x,t,l,h.bi,h.cz,ut,lm,w0,g0x0,wax0,wax1,wax2,s,m,u7,v8];obtain v3|v3:=ubV hkpe (by decide) 90;exact f0 Y1y 8 j g0x0 wax0 n u0 v8 v3;linarith only[ζ,x,l,h.bi,h.cz,ut,lm,j,g0x0,wax0,wax1,wax2,s,m,n,u0,v3];linarith only[ζ,x,l,h.bi,h.cz,ut,lm,j,g0x0,wax0,wax1,wax2,s,m,u0,v6,u6];linarith only[ζ,x,l,h.bi,h.cz,ut,lm,j,g0x0,wax0,wax1,wax2,s,m,u0,u3,u4];linarith only[ζ,x,l,h.bi,h.cz,ut,w0,g0x0,wax0,wax1,wax2,s,m,u0,u1,u2];exact f0 Y1y 9 t v5 lm j w9 v4 n;exact g0 Y1x 2 t l w9 k1 m y5
    ·linarith only[ζ,x,l,h.bi,h.cz,ut,hmin,ie,lm,j,g0x0,wax0,wax1,wax2,s,v4,k1]
    ·linarith only[ζ,x,l,h.bi,h.cz,ut,hmin,ie,lm,j,g0x0,wax0,wax1,wax2,s,v4,k1]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.ubv high with ⟨s,v4⟩|⟨s,v4,k1,k5⟩|⟨s,v4,k1,k5⟩|⟨s,v4,k1,k5,l1⟩|⟨s,v4,k1,k5,l1⟩
     ·rcases h.vCases with m|⟨m,y5,k2,k6,k7,k8⟩;obtain n|n:=h.byT74 0;linarith only[ζ,x,o,l,h.bi,h.cz,av,hmin,lm,j,w0,g0x0,wax0,y7,s,m,n];rcases h.cash67 with u5|⟨u5,y4⟩;exact FQ.f1 Yv 0 s u5;obtain u0|u0:=ubV hgre (by decide) 1;obtain d|d:=step53 e 0;linarith only[ζ,x,o,l,h.bi,h.cz,av,hmin,lm,j,w9,g0x0,wax0,y7,m,n,d];rcases h.uCases with u1|⟨u1,l8,l4,l9,m0⟩;obtain u2|u2:=step53 w 341;linarith only[ζ,x,o,t,l,v5,h.bi,h.cz,hmin,hg,j,wax0,y7,m,n,u1,u2];obtain u3|u3:=h.byH74 16;linarith only[ζ,x,o,t,l,h.bi,h.cz,lm,j,g0x0,wax0,y7,m,n,u1,u2,u3];obtain u4|u4:=ubV hkpe (by decide) 74;exact f0 Y1y 10 j g0x0 wax0 u0 d u3 u4;obtain w1|w1:=h.byH74 17;linarith only[ζ,x,o,t,l,h.bi,h.cz,lm,j,g0x0,wax0,y7,m,n,u1,u4,w1];obtain w3|w3:=ubV hrp (by decide) (-49);obtain y8|y8:=h.byH74 18;exact g0 Y1x 3 j g0x0 u0 w3 y8;obtain w4|w4:=step53 w 405;linarith only[ζ,x,o,t,l,v5,h.bi,h.cz,hg,j,wax0,y7,m,n,u1,y8,w4];obtain y9|y9:=h.byH74 19;linarith only[ζ,x,o,t,l,h.bi,h.cz,lm,j,g0x0,wax0,y7,m,n,u1,w4,y9];obtain v6|v6:=ubV hrp (by decide) (-54);obtain u6|u6:=h.byH74 20;exact g0 Y1x 4 j g0x0 u0 v6 u6;obtain y1|y1:=ubV hkpe (by decide) 91;exact f0 Y1y 11 j g0x0 wax0 u0 d u6 y1;obtain y2|y2:=ubV hgap (by decide) 56;linarith only[ζ,x,o,t,l,h.bi,h.cz,lm,j,g0x0,wax0,y7,m,n,u1,y1,y2];obtain v9|v9:=h.byH74 21;exact g0 Y1x 5 j g0x0 u0 y2 v9;obtain v7|v7:=step53 k 381;linarith only[ζ,x,o,h.bi,h.cz,lm,j,g0x0,wax0,y7,m,n,u0,d,u1,v9,v7];obtain y3|y3:=h.byH74 22;linarith only[ζ,x,o,t,l,v5,h.bi,h.cz,j,g0x0,eq7,y7,m,n,u1,v7,y3];obtain y0|y0:=ubV hkpe (by decide) 100;exact f0 Y1y 12 j g0x0 wax0 u0 d y3 y0;obtain u8|u8:=h.byH74 23;linarith only[ζ,x,o,t,l,h.bi,h.cz,lm,w0,g0x0,wax0,y7,m,n,u1,y0,u8];obtain v1|v1:=ubV hgap (by decide) 64;linarith only[ζ,x,o,l,h.bi,h.cz,lm,j,g0x0,wax0,y7,m,n,d,u1,u8,v1];obtain v2|v2:=h.byH74 24;exact g0 Y1x 6 j g0x0 u0 v1 v2;obtain u9|u9:=step53 k 433;linarith only[ζ,x,o,h.bi,h.cz,lm,j,g0x0,wax0,y7,m,n,u0,d,u1,v2,u9];obtain v0|v0:=h.byH74 25;linarith only[ζ,x,o,t,l,v5,h.bi,h.cz,j,g0x0,eq7,y7,m,n,u1,u9,v0];obtain u7|u7:=ubV hkpe (by decide) 113;exact f0 Y1y 13 j g0x0 wax0 u0 d v0 u7;obtain v8|v8:=h.byH74 26;linarith only[ζ,x,o,t,l,h.bi,h.cz,lm,w0,g0x0,wax0,y7,m,n,u1,u7,v8];obtain v3|v3:=ubV hgap (by decide) 72;linarith only[ζ,x,o,l,h.bi,h.cz,lm,j,g0x0,wax0,y7,m,n,d,u1,v8,v3];linarith only[ζ,x,o,l,h.bi,h.cz,lm,j,g0x0,wax0,y7,m,n,u0,d,u1,v3];linarith only[ζ,x,o,l,h.bi,h.cz,w0,g0x0,wax0,y7,m,n,d,u1,y9,v6];linarith only[ζ,x,o,l,h.bi,h.cz,lm,j,g0x0,wax0,y7,m,n,d,u1,w1,w3];linarith only[ζ,x,o,t,l,h.bi,h.cz,um,hmin,lm,j,g0x0,wax0,y7,m,n,l4];linarith only[ζ,x,o,t,k0,v5,h.bi,h.cz,av,hmin,j,w9,g0x0,wax0,y7,n,u0];exact FQ.f1 Yv 0 s k7
     ·rcases h.vCases with m|⟨m,y5,k2,k6,k7,k8⟩;obtain n|n:=step53 e 0;linarith only[ζ,x,o,l,k0,h.bi,h.cz,ut,hmin,j,w9,g0x0,wax0,y7,s,v4,n];linarith only[ζ,x,o,l,v5,h.bi,h.cz,ut,hmin,j,g0x0,wax0,y7,s,k1,m,n];linarith only[ζ,o,t,l,h.bi,h.cz,k9,cm,hmin,j,w9,g0x0,wax0,y7,m,y5,k8]
     ·rcases h.vCases with m|⟨m,y5,k2,k6,k7,k8⟩;obtain n|n:=ubV hgre (by decide) 1;obtain u5|u5:=step53 p 2108;obtain u0|u0:=step53 k 277;linarith only[t,hmin,lm,j,g0x0,wax0,v4,m,u0];obtain d|d:=h.byH74 16;linarith only[ζ,x,o,t,l,h.bi,h.cz,ut,j,g0x0,eq7,y7,s,k5,m,u5,u0,d];linarith only[ζ,x,o,t,h.bi,h.cz,ut,j,w0,g0x0,wax0,y7,s,v4,k5,m,u5,d];obtain u0|u0:=step53 e 0;exact FQ.f3 Yw 0 l v4 m u0;obtain d|d:=step53 k 277;linarith only[t,hmin,lm,j,g0x0,wax0,v4,m,d];obtain u1|u1:=h.byH74 16;linarith only[ζ,x,o,t,l,v5,h.bi,h.cz,ut,j,g0x0,eq7,y7,s,m,d,u1];obtain u2|u2:=ubV hkpe (by decide) 74;exact f0 Y1y 10 j g0x0 wax0 n u0 u1 u2;obtain u3|u3:=h.byH74 17;linarith only[ζ,x,o,t,l,h.bi,h.cz,ut,lm,j,g0x0,wax0,y7,s,m,u2,u3];obtain u4|u4:=ubV hrp (by decide) (-49);obtain w1|w1:=h.byH74 18;exact g0 Y1x 3 j g0x0 n u4 w1;obtain w3|w3:=step53 w 405;linarith only[ζ,x,o,t,l,v5,h.bi,h.cz,ut,hg,j,wax0,y7,s,m,w1,w3];obtain y8|y8:=h.byH74 19;linarith only[ζ,x,o,t,l,h.bi,h.cz,ut,lm,j,g0x0,wax0,y7,s,m,w3,y8];obtain w4|w4:=ubV hrp (by decide) (-54);obtain y9|y9:=h.byH74 20;exact g0 Y1x 4 j g0x0 n w4 y9;obtain v6|v6:=ubV hkpe (by decide) 91;exact f0 Y1y 11 j g0x0 wax0 n u0 y9 v6;obtain u6|u6:=ubV hgap (by decide) 56;linarith only[ζ,x,o,t,l,h.bi,h.cz,ut,lm,j,g0x0,wax0,y7,s,m,v6,u6];obtain y1|y1:=h.byH74 21;exact g0 Y1x 5 j g0x0 n u6 y1;obtain y2|y2:=step53 k 381;linarith only[t,lm,j,g0x0,wax0,v4,m,y1,y2];obtain v9|v9:=h.byH74 22;linarith only[ζ,x,o,t,l,v5,h.bi,h.cz,ut,j,g0x0,eq7,y7,s,m,y2,v9];obtain v7|v7:=ubV hkpe (by decide) 100;exact f0 Y1y 12 j g0x0 wax0 n u0 v9 v7;obtain y3|y3:=h.byH74 23;linarith only[ζ,x,o,t,l,h.bi,h.cz,ut,lm,w0,g0x0,wax0,y7,s,m,v7,y3];obtain y0|y0:=ubV hgap (by decide) 64;linarith only[ζ,x,o,l,h.bi,h.cz,ut,lm,j,g0x0,wax0,y7,s,m,u0,y3,y0];obtain u8|u8:=h.byH74 24;exact g0 Y1x 6 j g0x0 n y0 u8;obtain v1|v1:=step53 k 433;linarith only[t,lm,j,g0x0,wax0,v4,m,u8,v1];obtain v2|v2:=h.byH74 25;linarith only[ζ,x,o,t,l,v5,h.bi,h.cz,ut,j,g0x0,eq7,y7,s,m,v1,v2];obtain u9|u9:=ubV hkpe (by decide) 113;exact f0 Y1y 13 j g0x0 wax0 n u0 v2 u9;obtain v0|v0:=h.byH74 26;linarith only[ζ,x,o,t,l,h.bi,h.cz,ut,lm,w0,g0x0,wax0,y7,s,m,u9,v0];obtain u7|u7:=ubV hgap (by decide) 72;linarith only[ζ,x,o,l,h.bi,h.cz,ut,lm,j,g0x0,wax0,y7,s,m,u0,v0,u7];linarith only[ζ,x,o,l,h.bi,h.cz,ut,lm,j,g0x0,wax0,y7,s,m,n,u0,u7];linarith only[ζ,x,o,l,h.bi,h.cz,ut,w0,g0x0,wax0,y7,s,m,u0,y8,w4];linarith only[ζ,x,o,l,h.bi,h.cz,ut,lm,j,g0x0,wax0,y7,s,m,u0,u3,u4];exact f0 Y1y 9 t v5 lm j w9 v4 n;exact g0 Y1x 2 t l w9 k1 m y5
     ·linarith only[ζ,x,o,l,h.bi,h.cz,ut,hmin,ie,lm,j,g0x0,wax0,y7,s,v4,k1]
     ·linarith only[ζ,x,o,l,h.bi,h.cz,ut,hmin,ie,lm,j,g0x0,wax0,y7,s,v4,k1]
    ·linarith only[ζ,x,o,t,l,h.bi,h.cz,ut,uv,av,hmin,lm,j,w9,g0x0,wax1,ge8]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 g0x0 with s|⟨s,v4⟩|s
   ·linarith only[ζ,o,t,l,k0,h.b0,h.so,h.cz,ut,av,hmin,la,j,g0x0,g0x1,y,s]
   ·linarith only[ζ,t,l,k0,h.b0,h.so,h.cz,ut,av,hmin,la,j,g0x0,g0x1,y,s,v4]
   ·rcases h.ubv high with ⟨m,y5⟩|⟨m,y5,k2,k6⟩|⟨m,y5,k2,k6⟩|⟨m,y5,k2,k6,k7⟩|⟨m,y5,k2,k6,k7⟩
    ·rcases h.vCases with n|⟨n,l0,l2,l5,l3,l6⟩
     ·obtain u5|u5:=h.byT74 0
      ·linarith only[ζ,o,l,h.bi,h.cz,av,hmin,lm,j,w0,g0x0,g0x1,y,s,m,n,u5]
      ·rcases h.cash67 with u0|⟨u0,k3⟩
       ·exact FQ.f1 Yv 0 m u0
       ·obtain d|d:=step53 r 341
        ·linarith only[ζ,o,t,k0,h.bi,h.cz,un,av,hmin,lm,w9,g0x0,g0x1,y,s,u5,d]
        ·obtain u1|u1:=h.byH74 16
         ·rcases h.uCases with u2|⟨u2,m5,m1,m6,m7⟩;linarith only[ζ,o,t,l,h.bi,h.cz,lm,j,g0x0,g0x1,y,s,n,u5,d,u1,u2];linarith only[ζ,o,t,l,h.bi,h.cz,um,hmin,lm,w0,g0x0,g0x1,y,s,n,u5,m1]
         ·obtain u2|u2:=ubV hgre (by decide) 1
          ·obtain u3|u3:=step53 e 0
           ·linarith only[ζ,o,l,h.bi,h.cz,av,lm,j,w9,g0x0,g0x1,y,s,n,u5,u1,u3]
           ·rcases h.uCases with u4|⟨u4,m8,m2,m9,n0⟩
            ·obtain w1|w1:=step53 k 385
             ·linarith only[ζ,o,h.bi,h.cz,lm,j,g0x0,g0x1,y,s,n,u5,u1,u2,u3,u4,w1]
             ·obtain w3|w3:=h.byH74 17
              ·linarith only[ζ,o,l,h.bi,h.cz,lm,j,g0x0,g0x1,y,n,u5,u2,u3,u4,w1,w3]
              ·obtain y8|y8:=ubV hgap (by decide) 96
               ·linarith only[ζ,o,l,h.bi,h.cz,lm,j,g0x0,g0x1,y,s,n,u5,u3,u4,w3,y8]
               ·obtain w4|w4:=h.byH74 18
                ·exact g0 Y1x 7 j g0x0 u2 y8 w4
                ·obtain y9|y9:=ubV hgap (by decide) 101
                 ·linarith only[ζ,o,l,h.bi,h.cz,lm,j,g0x0,g0x1,y,s,n,u5,u3,u4,w4,y9]
                 ·obtain v6|v6:=h.byH74 19
                  ·exact g0 Y1x 8 j g0x0 u2 y9 v6
                  ·obtain u6|u6:=step53 p 1042
                   ·obtain y1|y1:=step53 k 453;linarith only[ζ,o,h.bi,h.cz,lm,j,g0x0,g0x1,y,s,n,u5,u2,u3,u4,v6,y1];obtain y2|y2:=h.byH74 20;linarith only[ζ,o,l,h.bi,h.cz,lm,j,g0x0,g0x1,y,n,k3,u2,u3,u4,u6,y1,y2];obtain v9|v9:=ubV hkpe (by decide) 119;exact f0 Y1y 14 j g0x0 s u2 u3 y2 v9;obtain v7|v7:=h.byH74 21;linarith only[ζ,o,t,l,h.bi,h.cz,lm,j,g0x0,g0x1,y,s,n,k3,u4,u6,v9,v7];obtain y3|y3:=ubV hgap (by decide) 117;linarith only[ζ,o,l,h.bi,h.cz,lm,j,g0x0,g0x1,y,s,n,k3,u3,u4,u6,v7,y3];obtain y0|y0:=h.byH74 22;exact g0 Y1x 9 j g0x0 u2 y3 y0;obtain u8|u8:=step53 k 521;linarith only[ζ,o,h.bi,h.cz,lm,j,g0x0,g0x1,y,s,n,k3,u2,u3,u4,u6,y0,u8];obtain v1|v1:=h.byH74 23;linarith only[ζ,o,l,h.bi,h.cz,lm,j,g0x0,g0x1,y,n,k3,u2,u3,u4,u6,u8,v1];obtain v2|v2:=ubV hkpe (by decide) 136;exact f0 Y1y 15 j g0x0 s u2 u3 v1 v2;obtain u9|u9:=h.byH74 24;linarith only[ζ,o,t,l,h.bi,h.cz,lm,j,g0x0,g0x1,y,s,n,k3,u4,u6,v2,u9];obtain v0|v0:=ubV hrp (by decide) (-134);obtain u7|u7:=h.byH74 25;exact g0 Y1x 10 j g0x0 u2 v0 u7;obtain v8|v8:=step53 k 589;linarith only[ζ,o,h.bi,h.cz,lm,j,g0x0,g0x1,y,s,n,k3,u2,u3,u4,u6,u7,v8];obtain v3|v3:=h.byH74 26;linarith only[ζ,o,l,h.bi,h.cz,lm,j,g0x0,g0x1,y,n,k3,u2,u3,u4,u6,v8,v3];obtain y6|y6:=ubV hrp (by decide) (-145);obtain w6|w6:=h.byH74 27;exact g0 Y1x 11 j g0x0 u2 y6 w6;obtain w7|w7:=ubV hrp (by decide) (-150);obtain w8|w8:=h.byH74 28;exact g0 Y1x 12 j g0x0 u2 w7 w8;linarith only[ζ,o,l,h.bi,h.cz,lm,j,g0x0,g0x1,y,s,n,k3,u2,u3,u4,u6,w8];linarith only[ζ,o,l,h.bi,h.cz,lm,j,g0x0,g0x1,y,s,n,k3,u3,u4,u6,w6,w7];linarith only[ζ,o,l,h.bi,h.cz,lm,j,g0x0,g0x1,y,s,n,k3,u3,u4,u6,v3,y6];linarith only[ζ,o,l,h.bi,h.cz,lm,j,g0x0,g0x1,y,s,n,k3,u3,u4,u6,u9,v0]
                   ·obtain y1|y1:=step53 k 453;linarith only[ζ,o,h.bi,h.cz,lm,j,g0x0,g0x1,y,s,n,u5,u2,u3,u4,v6,y1];obtain y2|y2:=h.byH74 20;linarith only[ζ,o,l,h.bi,h.cz,lm,j,g0x0,g0x1,y,n,u5,u2,u3,u4,y1,y2];obtain v9|v9:=ubV hkpe (by decide) 119;exact f0 Y1y 14 j g0x0 s u2 u3 y2 v9;obtain v7|v7:=h.byH74 21;linarith only[ζ,o,t,l,h.bi,h.cz,lm,j,g0x0,g0x1,y,s,n,u5,u4,v9,v7];obtain y3|y3:=ubV hgap (by decide) 117;linarith only[ζ,o,l,h.bi,h.cz,lm,j,g0x0,g0x1,y,s,n,u5,u3,u4,v7,y3];obtain y0|y0:=h.byH74 22;exact g0 Y1x 9 j g0x0 u2 y3 y0;obtain u8|u8:=step53 k 521;linarith only[ζ,o,h.bi,h.cz,lm,j,g0x0,g0x1,y,s,n,u5,u2,u3,u4,y0,u8];obtain v1|v1:=h.byH74 23;linarith only[ζ,o,l,h.bi,h.cz,lm,j,g0x0,g0x1,y,n,u5,u2,u3,u4,u8,v1];obtain v2|v2:=ubV hkpe (by decide) 136;exact f0 Y1y 15 j g0x0 s u2 u3 v1 v2;obtain u9|u9:=h.byH74 24;linarith only[ζ,o,t,l,h.bi,h.cz,lm,j,g0x0,g0x1,y,s,n,u5,u4,v2,u9];obtain v0|v0:=ubV hrp (by decide) (-134);obtain u7|u7:=h.byH74 25;exact g0 Y1x 10 j g0x0 u2 v0 u7;obtain v8|v8:=step53 p 1362;obtain v3|v3:=step53 k 589;linarith only[ζ,o,h.bi,h.cz,lm,j,g0x0,g0x1,y,s,n,u5,u2,u3,u4,u7,v3];obtain y6|y6:=h.byH74 26;linarith only[ζ,o,l,h.bi,h.cz,lm,j,g0x0,g0x1,y,n,k3,u2,u3,u4,v8,v3,y6];obtain w6|w6:=ubV hrp (by decide) (-145);obtain w7|w7:=h.byH74 27;exact g0 Y1x 11 j g0x0 u2 w6 w7;obtain w8|w8:=ubV hrp (by decide) (-150);obtain k4|k4:=h.byH74 28;exact g0 Y1x 12 j g0x0 u2 w8 k4;linarith only[ζ,o,l,h.bi,h.cz,lm,j,g0x0,g0x1,y,s,n,k3,u2,u3,u4,v8,k4];linarith only[ζ,o,l,h.bi,h.cz,lm,j,g0x0,g0x1,y,s,n,k3,u3,u4,v8,w7,w8];linarith only[ζ,o,l,h.bi,h.cz,lm,j,g0x0,g0x1,y,s,n,k3,u3,u4,v8,y6,w6];obtain v3|v3:=step53 k 589;linarith only[ζ,o,h.bi,h.cz,lm,j,g0x0,g0x1,y,s,n,u5,u2,u3,u4,u7,v3];obtain y6|y6:=h.byH74 26;linarith only[ζ,o,l,h.bi,h.cz,lm,j,g0x0,g0x1,y,n,u5,u2,u3,u4,v3,y6];obtain w6|w6:=ubV hrp (by decide) (-145);obtain w7|w7:=h.byH74 27;exact g0 Y1x 11 j g0x0 u2 w6 w7;obtain w8|w8:=ubV hrp (by decide) (-150);obtain k4|k4:=h.byH74 28;exact g0 Y1x 12 j g0x0 u2 w8 k4;linarith only[ζ,o,l,h.bi,h.cz,lm,j,g0x0,g0x1,y,s,n,u5,u2,u3,u4,k4];linarith only[ζ,o,l,h.bi,h.cz,lm,j,g0x0,g0x1,y,s,n,u5,u3,u4,w7,w8];linarith only[ζ,o,l,h.bi,h.cz,lm,j,g0x0,g0x1,y,s,n,u5,u3,u4,y6,w6];linarith only[ζ,o,l,h.bi,h.cz,lm,j,g0x0,g0x1,y,s,n,u5,u3,u4,u9,v0]
            ·linarith only[ζ,o,t,l,h.bi,h.cz,um,lm,j,g0x0,g0x1,y,s,n,u5,u1,m2]
          ·linarith only[ζ,o,t,v5,h.bi,h.cz,av,lm,j,g0x0,g0x1,y,s,n,u5,u1,u2]
     ·exact FQ.f1 Yv 0 m l3
    ·rcases h.vCases with n|⟨n,l0,l2,l5,l3,l6⟩;obtain u5|u5:=ubV hrp (by decide) (-86);obtain u0|u0:=ubV hkpe (by decide) 91;linarith only[ζ,o,t,k0,v5,h.bi,h.cz,ut,lm,w9,g0x0,g0x1,y,s,m,u5,u0];obtain d|d:=ubV hrp (by decide) (-87);obtain u1|u1:=ubV hkpe (by decide) 92;linarith only[t,k0,l7,v5,lm,g0x0,s,y5,d,u1];obtain u2|u2:=ubV hrp (by decide) (-88);obtain u3|u3:=h.byH74 16;exact f0 Y1z 0 t k0 l7 v5 lm g0x0 u2 u3;obtain u4|u4:=step53 e 0;linarith only[ζ,o,l,k0,h.bi,h.cz,ut,j,w9,g0x0,g0x1,y,s,m,y5,u3,u4];linarith only[ζ,o,l,v5,h.bi,h.cz,ut,j,g0x0,g0x1,y,s,m,k2,n,u3,u4];linarith only[ζ,o,l,h.bi,h.cz,ut,j,g0x0,g0x1,y,s,m,y5,k2,n,u1,u2];linarith only[ζ,o,l,h.bi,h.cz,ut,j,g0x0,g0x1,y,s,m,y5,k2,n,u0,d];linarith only[ζ,o,l,h.bi,h.cz,ut,hmin,j,g0x0,g0x1,y,s,m,y5,k2,n,u5];linarith only[ζ,o,t,l,h.bi,h.cz,k9,hmin,j,w9,g0x0,g0x1,y,s,n,l0,l6]
    ·rcases h.vCases with n|⟨n,l0,l2,l5,l3,l6⟩;obtain u5|u5:=step53 r 341;exact f0 Y1z 1 t v5 hmin lm g0x0 y5 n u5;obtain u0|u0:=h.byH74 16;linarith only[ζ,o,t,l,h.bi,h.cz,ut,lm,j,g0x0,g0x1,y,s,m,n,u5,u0];obtain d|d:=ubV hgre (by decide) 1;obtain u1|u1:=step53 p 428;obtain u2|u2:=step53 k 385;linarith only[t,lm,j,g0x0,s,y5,n,u0,u2];obtain u3|u3:=h.byH74 17;linarith only[ζ,o,t,l,h.bi,h.cz,ut,lm,j,g0x0,g0x1,y,m,k6,n,u1,u2,u3];linarith only[ζ,o,t,l,h.bi,h.cz,ut,lm,j,g0x0,g0x1,y,s,m,k6,n,u1,u3];obtain u2|u2:=step53 e 0;exact FQ.f3 Yw 0 l y5 n u2;obtain u3|u3:=step53 k 385;linarith only[t,lm,j,g0x0,s,y5,n,u0,u3];obtain u4|u4:=h.byH74 17;linarith only[ζ,o,l,h.bi,h.cz,ut,lm,j,g0x0,g0x1,y,m,n,d,u2,u3,u4];obtain w1|w1:=ubV hgap (by decide) 96;linarith only[ζ,o,l,h.bi,h.cz,ut,lm,j,g0x0,g0x1,y,s,m,n,u2,u4,w1];obtain w3|w3:=h.byH74 18;exact g0 Y1x 7 j g0x0 d w1 w3;obtain y8|y8:=ubV hgap (by decide) 101;linarith only[ζ,o,l,h.bi,h.cz,ut,lm,j,g0x0,g0x1,y,s,m,n,u2,w3,y8];obtain w4|w4:=h.byH74 19;exact g0 Y1x 8 j g0x0 d y8 w4;obtain y9|y9:=step53 k 453;linarith only[t,lm,j,g0x0,s,y5,n,w4,y9];obtain v6|v6:=h.byH74 20;linarith only[ζ,o,l,h.bi,h.cz,ut,lm,j,g0x0,g0x1,y,m,n,d,u2,y9,v6];obtain u6|u6:=ubV hkpe (by decide) 119;exact f0 Y1y 14 j g0x0 s d u2 v6 u6;obtain y1|y1:=h.byH74 21;linarith only[ζ,o,t,l,h.bi,h.cz,ut,lm,j,g0x0,g0x1,y,s,m,n,u6,y1];obtain y2|y2:=ubV hgap (by decide) 117;linarith only[ζ,o,l,h.bi,h.cz,ut,lm,j,g0x0,g0x1,y,s,m,n,u2,y1,y2];obtain v9|v9:=h.byH74 22;exact g0 Y1x 9 j g0x0 d y2 v9;obtain v7|v7:=step53 k 521;linarith only[t,lm,j,g0x0,s,y5,n,v9,v7];obtain y3|y3:=h.byH74 23;linarith only[ζ,o,l,h.bi,h.cz,ut,lm,j,g0x0,g0x1,y,m,n,d,u2,v7,y3];obtain y0|y0:=ubV hkpe (by decide) 136;exact f0 Y1y 15 j g0x0 s d u2 y3 y0;obtain u8|u8:=h.byH74 24;linarith only[ζ,o,t,l,h.bi,h.cz,ut,lm,j,g0x0,g0x1,y,s,m,n,y0,u8];obtain v1|v1:=ubV hrp (by decide) (-134);obtain v2|v2:=h.byH74 25;exact g0 Y1x 10 j g0x0 d v1 v2;obtain u9|u9:=step53 k 589;linarith only[t,lm,j,g0x0,s,y5,n,v2,u9];obtain v0|v0:=h.byH74 26;linarith only[ζ,o,l,h.bi,h.cz,ut,lm,j,g0x0,g0x1,y,m,n,d,u2,u9,v0];obtain u7|u7:=ubV hrp (by decide) (-145);obtain v8|v8:=h.byH74 27;exact g0 Y1x 11 j g0x0 d u7 v8;obtain v3|v3:=ubV hrp (by decide) (-150);obtain y6|y6:=h.byH74 28;exact g0 Y1x 12 j g0x0 d v3 y6;linarith only[ζ,o,l,h.bi,h.cz,ut,lm,j,g0x0,g0x1,y,s,m,n,d,u2,y6];linarith only[ζ,o,l,h.bi,h.cz,ut,lm,j,g0x0,g0x1,y,s,m,n,u2,v8,v3];linarith only[ζ,o,l,h.bi,h.cz,ut,lm,j,g0x0,g0x1,y,s,m,n,u2,v0,u7];linarith only[ζ,o,l,h.bi,h.cz,ut,lm,j,g0x0,g0x1,y,s,m,n,u2,u8,v1];exact f0 Y1y 9 t v5 lm j w9 y5 d;exact g0 Y1x 2 t l w9 k2 n l0
    ·linarith only[ζ,o,l,h.bi,h.cz,ut,hmin,ie,lm,j,g0x0,g0x1,y,s,m,y5,k2]
    ·linarith only[ζ,o,l,h.bi,h.cz,ut,hmin,ie,lm,j,g0x0,g0x1,y,s,m,y5,k2]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 g0x0 with s|⟨s,v4,k1⟩|s;linarith only[ζ,o,t,l,k0,h.b0,h.so,h.cz,ut,av,cm,hmin,la,j,g0x0,y,s];rcases h.vCases with m|⟨m,y5,k2,k6,k7,k8⟩;rcases h.uCases with n|⟨n,l0,l2,l5,l3⟩;linarith only[ζ,t,l,h.b0,h.cz,k9,cm,hmin,lm,la,j,g0x0,y,s,v4,m,n];linarith only[ζ,t,l,k0,h.b0,h.so,h.cz,um,cm,hmin,j,g0x0,y,s,v4,l0,l2];linarith only[ζ,t,l,h.bi,h.cz,k9,cm,hmin,j,w9,g0x0,y,s,v4,m,y5,k8];linarith only[ζ,o,t,l,h.bi,h.cz,ut,uv,av,cm,hmin,lm,j,w9,g0x0,y,s]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,o,t,l,h.b0,h.so,h.cz,ut,av,hmin,lm,la,j,w9,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
