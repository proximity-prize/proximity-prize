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
section ProofsLocalPay71PriceProofF12863x49gen71s0r13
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
theorem uCgf {P:ℤ} (hp0:128≤P):Rules53 .f P ⟨5377524355,4688302098,-4494790355,1685645624,2000109753,-1225241017,-628599599,0,642997997,120,0,200,-1471312558,10,99912358,0,35722111⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have n:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -H ∨ 0≤4*(k-r+w):=by simpa using ubV hb0 (by omega) (-1)
  refine LB fun ζ=>?_
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[ζ,h.q.hc,h.q.hi,h.q.hr,h.q.hs,h.so,h.cz,re,un,ut,ezr,kwz,l0,y0]
  ·linarith only[ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ue,hmin,erz,t0,y0]
  ·have tf:4*(k-r+w)≤ -H:=by clear ζ;omega
   rcases h.vCases with j|⟨j,s,t,x,y,m⟩
   ·obtain l|l:=ubV hwke (by decide) (-1);exact FQ.f5 Yn 0 h.q.hv.1 ez kwz l;linarith only[ζ,h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.bi,h.cz,ut,uk,hmin,kwz,tf,y0,j,l]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
    linarith only[ζ,h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,hmin,kz,kwz,tf,y0,j,m,ve]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have t:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨m,l⟩|⟨m,l⟩;rcases hf with n|n;rcases more (by clear ζ;omega) with j|j;linarith only[ζ,h.q.hc,h.q.hL,s,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,un,ut,av,hmin,hg,l,n,j];linarith only[ζ,h.q.hc,h.q.hL,s,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,ut,uv,hmin,hg,m,l,j];rcases more (by clear ζ;omega) with j|j;linarith only[ζ,h.q.hc,h.q.hL,s,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hmin,hg,m,l,j];linarith only[ζ,h.q.hc,h.q.hL,s,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hmin,hg,m,l,j];linarith only[ζ,h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,ut,uv,cm,hmin,ie,gr,her,m,l]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.hi
  have m:=h.q.hc
  have n:=h.q.he.2
  have d:=h.q.he.1
  have u7:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with j|j;linarith only[ζ,m,n,l,u7,h.q.ha,h.b0,h.so,h.cz,ut,av,hmin,hg,hk,hL,wax0,wax1,j];linarith only[ζ,m,n,l,h.b0,h.so,h.cz,un,ut,uv,hmin,hg,hk,hL,wax0,wax1,j];rcases nu with j|j;linarith only[ζ,m,n,l,u7,h.q.ha,h.b0,h.so,h.cz,ut,av,hmin,hg,hk,wax0,wax1,wax3,j];linarith only[ζ,m,n,l,h.q.hv.2,h.b0,h.so,h.cz,ut,uv,hmin,hg,hk,wax0,wax1,wax3,j];rcases nu with j|j;linarith only[ζ,m,n,l,u7,h.q.ha,h.b0,h.so,h.cz,ut,av,hmin,hg,hk,lmu,wax0,wax3,j];obtain s|s:=h.byR74 31;linarith only[ζ,m,n,h.q.hv.2,h.b0,h.so,h.cz,ut,uv,hmin,hg,hk,lmu,wax0,wax3,j,s];obtain x|x:=h.byH74 8;linarith only[ζ,m,d,l,h.b0,h.so,h.cz,ut,uv,ie,hk,g0x0,wax1,wax3,s,x];obtain u0|u0:=h.byR74 35;linarith only[ζ,m,n,h.b0,h.so,h.cz,um,ut,hg,ie,hk,lmu,wax0,wax3,j,x,u0];obtain u1|u1:=h.byH74 9;linarith only[ζ,m,d,l,h.b0,h.so,h.cz,ut,uv,ie,hk,g0x0,wax1,wax3,u0,u1];obtain u2|u2:=h.byR74 39;linarith only[ζ,m,n,h.b0,h.so,h.cz,um,ut,hg,ie,hk,lmu,wax0,wax3,j,u1,u2];obtain u3|u3:=h.byH74 10;linarith only[ζ,m,d,l,h.b0,h.so,h.cz,ut,uv,ie,hk,g0x0,wax1,wax3,u2,u3];obtain u4|u4:=h.byR74 43;linarith only[ζ,m,n,h.b0,h.so,h.cz,um,ut,hg,ie,hk,lmu,wax0,wax3,j,u3,u4];obtain u5|u5:=h.byH74 11;linarith only[ζ,m,d,l,h.b0,h.so,h.cz,ut,uv,ie,hk,g0x0,wax1,wax3,u4,u5];linarith only[ζ,m,n,l,h.b0,h.so,h.cz,ut,uv,hg,ie,hk,lmu,wax0,wax3,j,u5];linarith only[ζ,m,d,l,h.q.hr,h.b0,h.so,h.cz,ut,ue,hmin,hk,rv,g0x0,wax0,wax2]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j;linarith only[ζ,n,l,u7,h.q.ha,h.b0,h.so,h.cz,re,ut,av,cm,hmin,hk,lmu,g0x0,y,j];rcases uca nuq with s|⟨s,u6⟩;linarith only[ζ,n,l,h.b0,h.so,h.cz,un,ut,uv,cm,hmin,hk,lmu,g0x0,y,j,s];rcases h.bucket hg with x|⟨x,o⟩|⟨x,o⟩|⟨x,o⟩;linarith only[hmin,g0x0,x];linarith only[ζ,l,h.b0,h.so,h.cz,ut,ue,hmin,ie,hk,rv,g0x0,y,j,s,u6,o];linarith only[ζ,l,h.b0,h.so,h.cz,ut,ue,cm,hmin,ie,hk,rv,y,j,s,u6,x];linarith only[ζ,l,h.b0,h.so,h.cz,ut,ue,cm,hmin,ie,hk,rv,y,j,s,u6,o]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have l:=h.q.hc
  have n:=h.q.hi
  have t:=h.q.he.2
  have o:=h.q.ha
  have u0:=h.q.hv.1
  have u2:=h.q.hL
  have u9:=high.w2
  have v1:=h.pay.pole.1
  have v7:=h.q.hv.2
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
   ·linarith only[u0,v7,o,h.b0,h.so,hmin,hg,hw,j,wax0]
   ·linarith only[u0,v7,o,h.b0,h.so,hmin,hg,hw,j,wax0]
   ·linarith only[ζ,l,t,u0,h.b0,h.so,h.cz,ut,av,hmin,hg,la,hw,j,wax0,wax1,wax2]
   ·rcases h.uCases with m|⟨m,d,u8,v2,v4⟩;obtain s|s:=ubV hgre (by decide) (-44);obtain x|x:=h.byH74 8;linarith only[ζ,l,u2,n,u0,o,h.b0,h.cz,v1,la,j,g0x0,wax0,wax1,m,s,x];obtain u5|u5:=ubV hgap (by decide) 7;linarith only[ζ,l,u2,n,h.b0,h.so,h.cz,v1,uv,hg,ie,j,wax0,wax1,m,x,u5];obtain u6|u6:=ubV hkpe (by decide) 21;linarith only[ζ,l,u2,t,u0,o,h.b0,h.cz,v1,hg,la,j,wax0,wax1,m,u5,u6];obtain u3|u3:=h.byH74 9;linarith only[t,wax0,u5,u6,u3];obtain u4|u4:=ubV hgap (by decide) 8;linarith only[ζ,l,u2,n,h.b0,h.so,h.cz,v1,av,hg,la,j,wax0,wax1,m,u3,u4];obtain u1|u1:=h.byH74 10;linarith only[t,u0,v7,o,h.b0,h.so,hg,j,wax0,u4,u1];obtain u7|u7:=ubV hgre (by decide) (-61);obtain v0|v0:=h.byH74 11;linarith only[ζ,l,u2,n,u0,o,h.b0,h.cz,v1,la,j,g0x0,wax0,wax1,m,u7,v0];linarith only[ζ,l,u2,t,n,u0,o,h.b0,h.cz,v1,hg,la,j,wax0,wax1,m,v0];linarith only[ζ,l,u2,t,u0,o,h.b0,h.cz,v1,hg,la,j,wax0,wax1,m,u1,u7];linarith only[ζ,l,u2,t,u0,o,h.b0,h.cz,v1,hmin,hg,la,j,wax0,wax1,m,s];linarith only[ζ,l,u2,t,n,u0,h.b0,h.so,h.cz,um,hmin,hg,j,wax0,wax1,d,u8]
   ·linarith only[ζ,l,t,n,u0,h.b0,h.so,h.cz,ut,av,hmin,hg,la,j,wax0,wax1,wax3]
   ·rcases h.uCases with m|⟨m,d,u8,v2,v4⟩;obtain s|s:=ubV hkpe (by decide) 21;linarith only[ζ,l,u2,n,u0,o,h.b0,h.cz,v1,hmin,hg,la,j,wax0,wax2,m,s];obtain x|x:=h.byH74 8;linarith only[ζ,l,u2,t,n,h.b0,h.so,h.cz,v1,un,uv,j,g0x0,wax0,wax2,s,x];linarith only[ζ,l,u2,t,n,u0,o,h.b0,h.cz,v1,hg,la,j,wax0,wax2,m,x];linarith only[ζ,l,u2,t,n,u0,h.b0,h.so,h.cz,um,hmin,hg,j,wax0,wax2,d,u8]
   ·rcases h.ubv high with ⟨m,d⟩|⟨m,d,u8,v2⟩|⟨m,d,u8,v2⟩|⟨m,d,u8,v2,v4⟩|⟨m,d,u8,v2,v4⟩;rcases h.vCases with s|⟨s,v3,v8,v9,v5,v6⟩;obtain x|x:=h.byT74 0;linarith only[ζ,l,n,h.bi,h.cz,av,hmin,lm,j,high.w5,g0x0,wax0,wax1,wax2,m,s,x];rcases h.cash67 with u5|⟨u5,y4⟩;exact FQ.f1 Yv 0 m u5;obtain u6|u6:=step53 r 85;linarith only[ζ,l,t,u0,o,h.bi,h.cz,av,hmin,hg,lm,u9,wax0,wax1,wax2,x,u6];obtain u3|u3:=h.byH74 8;linarith only[ζ,l,t,n,h.bi,h.cz,av,lm,j,g0x0,wax0,wax1,wax2,s,x,u6,u3];obtain u4|u4:=ubV hrp (by decide) (-25);obtain u1|u1:=h.byH74 9;linarith only[t,u0,v7,o,lm,g0x0,u4,u1];obtain u7|u7:=ubV hgre (by decide) 1;obtain v0|v0:=step53 e 0;linarith only[ζ,l,n,o,h.bi,h.cz,av,lm,j,g0x0,wax0,wax1,wax2,s,x,u1,v0];rcases h.uCases with y0|⟨y0,y5,y1,y6,y8⟩;linarith only[ζ,l,n,h.bi,h.cz,lm,j,g0x0,wax0,wax1,wax2,s,x,u1,u7,v0,y0];linarith only[ζ,l,t,n,h.bi,h.cz,um,lm,j,g0x0,wax0,wax1,wax2,s,x,u1,y1];linarith only[ζ,l,t,o,h.bi,h.cz,av,lm,j,g0x0,wax0,wax1,wax2,s,x,u1,u7];linarith only[ζ,l,n,h.bi,h.cz,av,lm,j,u9,g0x0,wax0,wax1,wax2,s,x,u3,u4];exact FQ.f1 Yv 0 m v5;rcases h.vCases with s|⟨s,v3,v8,v9,v5,v6⟩;obtain x|x:=ubV hgap (by decide) 21;linarith only[ζ,l,h.q.he.1,n,h.bi,h.cz,ut,hmin,j,g0x0,wax0,wax1,wax2,m,d,s,x];obtain u5|u5:=ubV hkpe (by decide) 27;linarith only[ζ,l,t,u0,o,h.bi,h.cz,ut,j,u9,g0x0,wax0,wax1,wax2,m,x,u5];obtain u6|u6:=h.byH74 8;linarith only[t,wax0,x,u5,u6];obtain u3|u3:=ubV hkpe (by decide) 30;linarith only[ζ,l,n,u0,o,h.bi,h.cz,ut,j,u9,g0x0,wax0,wax1,wax2,m,u6,u3];obtain u4|u4:=h.byH74 9;linarith only[ζ,l,t,n,h.bi,h.cz,ut,j,g0x0,wax0,wax1,wax2,m,u8,s,u3,u4];obtain u1|u1:=step53 e 0;linarith only[ζ,l,n,u0,h.bi,h.cz,ut,j,u9,g0x0,wax0,wax1,wax2,m,d,u4,u1];linarith only[ζ,l,n,o,h.bi,h.cz,ut,j,g0x0,wax0,wax1,wax2,m,u8,s,u4,u1];linarith only[ζ,l,t,n,h.bi,h.cz,v1,hmin,j,u9,g0x0,wax0,wax1,wax2,s,v3,v6];rcases h.vCases with s|⟨s,v3,v8,v9,v5,v6⟩;obtain x|x:=step53 r 85;linarith only[t,o,hmin,hg,lm,d,s,x];obtain u5|u5:=h.byH74 8;linarith only[ζ,l,t,n,h.bi,h.cz,ut,lm,j,g0x0,wax0,wax1,wax2,m,s,x,u5];obtain u6|u6:=ubV hrp (by decide) (-25);obtain u3|u3:=h.byH74 9;linarith only[t,o,lm,j,u9,g0x0,d,u6,u3];obtain u4|u4:=ubV hgre (by decide) 1;obtain u1|u1:=step53 p 508;obtain u7|u7:=step53 k 133;linarith only[t,lm,j,g0x0,wax0,d,s,u3,u7];obtain v0|v0:=h.byH74 10;linarith only[ζ,l,t,n,h.bi,h.cz,ut,j,g0x0,wax0,wax1,wax2,m,v2,s,u1,u7,v0];linarith only[ζ,l,t,h.bi,h.cz,ut,j,high.w5,g0x0,wax0,wax1,wax2,m,d,v2,s,u1,v0];obtain u7|u7:=step53 e 0;exact FQ.f3 Yw 0 n d s u7;linarith only[ζ,l,n,h.bi,h.cz,ut,lm,j,g0x0,wax0,wax1,wax2,m,s,u3,u4,u7];linarith only[t,o,lm,j,u9,d,u4];linarith only[ζ,l,n,h.bi,h.cz,ut,lm,j,g0x0,wax0,wax1,wax2,m,d,s,u5,u6];linarith only[t,n,u9,u8,s,v3];linarith only[ζ,l,n,h.bi,h.cz,ut,hmin,ie,lm,j,g0x0,wax0,wax1,wax2,m,d,u8];linarith only[ζ,l,n,h.bi,h.cz,ut,hmin,ie,lm,j,g0x0,wax0,wax1,wax2,m,d,u8]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith only[ζ,l,u2,t,n,h.bi,h.cz,ut,uv,av,hmin,lm,j,u9,g0x0,wax0,y7]
    ·linarith only[ζ,l,u2,t,n,h.bi,h.cz,ut,uv,av,hmin,lm,j,u9,g0x0,wax1,ge8]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,u2,t,n,h.b0,h.so,h.cz,ut,av,hmin,lm,la,j,u9,g0x0,g0x1,y]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,u2,t,n,h.b0,h.so,h.cz,ut,av,cm,hmin,lm,la,j,u9,g0x0,y]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,u2,t,n,h.b0,h.so,h.cz,ut,av,hmin,lm,la,j,u9,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay71PriceProofF12863x49gen71s0r13
