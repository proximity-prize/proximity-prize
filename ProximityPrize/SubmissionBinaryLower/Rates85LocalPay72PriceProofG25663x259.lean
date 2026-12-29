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


section ProofsLocalPay71ScoreCaseF128x60x445gen71s0r1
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
theorem uAjo {P:ℤ} (hp0:128≤P):Rules53 .f P ⟨4233361094,8692877693,-13484026484,3083557330,3658457812,-6742014742,-1149800964,0,1175932804,9093880470,0,418109641,-2691579329,10,182922881,0,65329600⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have n:=h.q.hL
  have t:=h.q.hi
  have o:=h.pay.pole.1
  have u2:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -H ∨ 0≤4*(k-r+w):=by simpa using ubV hb0 (by omega) (-1)
  refine LB fun ζ=>?_
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[ζ,m,t,h.q.hs,h.b0,h.cz,un,ut,ue,ezr,erz,t0,l0,y0]
  ·linarith only[ζ,m,n,t,h.b0,h.cz,h.oddLimit,re,un,ut,yn,hmin,ezr,erz,t0,y0]
  ·have tf:4*(k-r+w)≤ -H:=by clear ζ;omega
   rcases h.vCases with l|⟨l,u9,v0,u5,v1,u4⟩
   ·obtain x|x:=ubV hwke (by decide) (-1);exact FQ.f5 Yn 0 h.q.hv.1 ez kwz x;rcases h.uCases with j|⟨j,u6,v2,v3,v4⟩;rcases h.ucJ with ⟨d,s⟩|⟨d,s⟩|⟨d,s,y,u3⟩|⟨d,s,y,u3⟩|⟨d,s,y,u3⟩|⟨d,s,y,u3⟩|⟨d,s,y,u3⟩;obtain u1|u1:=h.byT74 0;linarith only[j,d,u1];linarith only[ζ,m,n,u2,t,h.b0,h.so,h.cz,hmin,tf,y0,l,x,j,u1];obtain u1|u1:=ubS (ubj a) (by decide) 0;obtain u0|u0:=step53 e 0;linarith only[ζ,m,n,h.q.hK,h.b0,h.cz,o,hmin,kwz,tf,y0,l,x,j,u0];linarith only[ζ,m,n,t,h.b0,h.cz,o,ay,hmin,tf,y0,l,x,j,s,u1,u0];obtain u0|u0:=step53 w 0;linarith only[ζ,m,n,t,h.b0,h.cz,o,hmin,kwz,tf,y0,l,x,j,u0];linarith only[ζ,m,n,u2,h.q.hv.1,h.b0,h.so,h.cz,o,hmin,ez,tf,y0,j,u0];linarith only[ζ,m,n,u2,t,h.b0,h.so,h.cz,o,hmin,tf,y0,l,j,s,y];linarith only[ζ,m,n,u2,t,h.b0,h.so,h.cz,o,hmin,tf,y0,l,j,s,y];linarith only[ζ,m,n,u2,t,h.b0,h.so,h.cz,o,hmin,tf,y0,l,j,s,y];linarith only[ζ,m,n,u2,t,h.b0,h.so,h.cz,o,hmin,tf,y0,l,j,s,y];linarith only[ζ,m,n,u2,t,h.b0,h.so,h.cz,o,hmin,tf,y0,l,j,s,y];linarith only[ζ,m,n,u2,t,h.b0,h.cz,uk,hmin,tf,y0,l,x,j,u6]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv l
    rcases h.neg hz with x|⟨x,u7⟩;linarith only[ζ,m,n,t,h.b0,h.cz,o,hmin,tf,y0,l,u5,u4,ve,x];obtain j|j:=ubV hwke (by decide) 0;exact FQ.f4 Y2b 0 l ve u7 j;linarith only[ζ,m,n,h.q.he.1,t,h.b0,h.cz,o,hmin,tf,y0,l,u4,x,j]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have s:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨m,l⟩|⟨m,l⟩;rcases hf with n|n;rcases more (by clear ζ;omega) with j|j;linarith only[ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,av,hmin,hg,ie,l,n,j];linarith only[ζ,h.q.hc,h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,ut,uv,hmin,hg,ie,m,l,j];rcases more (by clear ζ;omega) with j|j;linarith only[ζ,h.q.hc,h.q.hL,h.q.hi,h.q.ha,h.b0,h.so,h.cz,un,ut,av,hmin,hg,ie,m,l,j];linarith only[ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,uv,hmin,hg,ie,m,l,j];linarith only[ζ,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,uv,cm,hmin,ie,gr,her,m,l]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.hc
  have m:=h.q.hi
  have x:=h.q.hv.2
  have o:=h.q.hp
  have d:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with j|j;linarith only[ζ,l,m,h.q.ha,h.b0,h.so,h.cz,un,ut,av,hmin,hg,ie,hk,lmu,wax0,wax1,j];linarith only[ζ,l,x,h.b0,h.so,h.cz,un,ut,uv,hmin,hg,ie,hk,lmu,wax0,wax1,j];rcases nu with j|j;linarith only[ζ,l,m,h.q.ha,h.b0,h.so,h.cz,un,ut,av,hmin,hg,ie,hk,wax0,wax1,wax3,j];linarith only[ζ,l,m,x,h.b0,h.so,h.cz,ut,uv,hmin,hg,ie,hk,wax0,wax1,wax3,j];rcases nu with j|j;linarith only[ζ,l,m,h.q.ha,h.b0,h.so,h.cz,un,ut,av,hmin,hg,ie,hk,lmu,wax0,wax3,j];obtain n|n:=ubS o (by decide) 31;linarith only[ζ,l,d,x,h.b0,h.so,h.cz,um,ut,hmin,hg,hk,lmu,wax0,wax3,j,n];obtain s|s:=h.byH74 8;linarith only[ζ,l,m,h.b0,h.so,h.cz,um,ut,uv,ie,hk,g0x0,wax1,wax3,n,s];obtain u1|u1:=ubS o (by decide) 35;linarith only[ζ,l,d,x,h.b0,h.so,h.cz,um,ut,hg,hk,lmu,wax0,wax3,j,s,u1];obtain u2|u2:=h.byH74 9;linarith only[ζ,l,m,h.b0,h.so,h.cz,um,ut,uv,ie,hk,g0x0,wax1,wax3,u1,u2];obtain u3|u3:=ubS o (by decide) 39;linarith only[ζ,l,d,x,h.b0,h.so,h.cz,um,ut,hg,hk,lmu,wax0,wax3,j,u2,u3];obtain u4|u4:=h.byH74 10;linarith only[ζ,l,m,h.b0,h.so,h.cz,um,ut,uv,ie,hk,g0x0,wax1,wax3,u3,u4];obtain u5|u5:=ubS o (by decide) 43;linarith only[ζ,l,d,x,h.b0,h.so,h.cz,um,ut,hg,hk,lmu,wax0,wax3,j,u4,u5];obtain u6|u6:=h.byH74 11;linarith only[ζ,l,m,h.b0,h.so,h.cz,um,ut,uv,ie,hk,g0x0,wax1,wax3,u5,u6];obtain u7|u7:=ubS o (by decide) 47;linarith only[ζ,l,d,x,h.b0,h.so,h.cz,um,ut,hg,hk,lmu,wax0,wax3,j,u6,u7];obtain u8|u8:=h.byH74 12;linarith only[ζ,l,m,h.b0,h.so,h.cz,um,ut,uv,ie,hk,g0x0,wax1,wax3,u7,u8];obtain u9|u9:=ubS o (by decide) 51;linarith only[ζ,l,d,x,h.b0,h.so,h.cz,um,ut,hg,hk,lmu,wax0,wax3,j,u8,u9];linarith only[ζ,l,m,x,h.b0,h.so,h.cz,ut,uv,hg,ie,hk,lmu,wax0,wax3,j,u9];linarith only[ζ,l,m,h.b0,h.so,h.cz,ut,uk,ur,hmin,ie,hk,rv,g0x0,wax0,wax2]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j;linarith only[ζ,h.q.he.1,h.q.hs,h.b0,h.so,h.cz,un,ut,av,cm,hmin,ie,hk,rv,lmu,g0x0,y,j];rcases uca nuq with n|⟨n,v0⟩;linarith only[ζ,m,x,h.b0,h.so,h.cz,ut,uv,cm,hmin,ie,hk,lmu,g0x0,y,j,n];rcases h.bucket hg with s|⟨s,u0⟩|⟨s,u0⟩|⟨s,u0⟩;linarith only[hmin,g0x0,s];linarith only[ζ,m,h.b0,h.so,h.cz,ut,ur,hmin,ie,hk,rv,g0x0,y,j,n,v0,u0];linarith only[ζ,m,h.b0,h.so,h.cz,ut,ur,cm,hmin,ie,hk,rv,y,j,n,v0,s];linarith only[ζ,m,h.b0,h.so,h.cz,ut,ur,cm,hmin,ie,hk,rv,y,j,n,v0,u0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have m:=h.q.hc
  have s:=h.q.hi
  have o:=high.w2
  have d:=h.q.hL
  have u0:=h.q.he.1
  have u1:=h.q.hv.1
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
   ·linarith only[u1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,j,wax0]
   ·linarith only[u1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,j,wax0]
   ·linarith only[ζ,m,u1,h.b0,h.so,h.cz,un,ut,av,hmin,hg,ie,hw,j,wax0,wax1,wax2]
   ·linarith only[ζ,m,d,u0,u1,h.b0,h.so,h.cz,un,ut,av,hmin,hg,ie,j,wax0,wax1]
   ·linarith only[ζ,m,u0,u1,h.b0,h.so,h.cz,un,ut,av,hmin,hg,ie,j,wax0,wax1,wax3]
   ·linarith only[ζ,m,d,s,h.q.ha,h.b0,h.so,h.cz,un,ut,av,hmin,hg,ie,j,wax0,wax2]
   ·rcases h.ubv high with ⟨l,n⟩|⟨l,n,t,u2⟩|⟨l,n,t,u2⟩|⟨l,n,t,u2,u5⟩|⟨l,n,t,u2,u5⟩;rcases h.vCases with x|⟨x,u3,u6,u7,u4,u8⟩;linarith only[ζ,m,u0,h.b0,h.cz,av,hmin,ie,lm,j,o,g0x0,wax0,wax1,wax2,l,x];exact FQ.f1 Yv 0 l u4;linarith only[ζ,m,u0,s,h.b0,h.cz,ut,hmin,ie,j,o,g0x0,wax0,wax1,wax2,l,n];rcases h.vCases with x|⟨x,u3,u6,u7,u4,u8⟩;linarith only[ζ,m,s,h.q.ha,h.b0,h.cz,ut,hmin,lm,j,g0x0,wax0,wax1,wax2,l,n,x];exact FQ.f6 Yo 0 h.q.he.2 s o t x u3;linarith only[ζ,m,s,h.b0,h.cz,ut,hmin,ie,lm,j,g0x0,wax0,wax1,wax2,l,n,t];linarith only[ζ,m,s,h.b0,h.cz,ut,hmin,ie,lm,j,g0x0,wax0,wax1,wax2,l,n,t]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith only[ζ,m,d,s,h.b0,h.cz,ut,uv,av,hmin,ie,lm,j,o,g0x0,wax0,y7]
    ·linarith only[ζ,m,d,s,h.b0,h.cz,ut,uv,av,hmin,ie,lm,j,o,g0x0,wax1,ge8]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,d,u0,h.b0,h.so,h.cz,ut,av,hmin,ie,lm,la,j,o,g0x0,g0x1,y]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,d,u0,h.b0,h.so,h.cz,ut,av,cm,hmin,ie,lm,la,j,o,g0x0,y]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,d,u0,h.b0,h.so,h.cz,ut,av,hmin,ie,lm,la,j,o,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay71ScoreCaseF128x60x445gen71s0r1
