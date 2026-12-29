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
open ProximityPrize.SubmissionBinaryLower.FQ renaming f3 → p0
open ProximityPrize.SubmissionBinaryLower.LPR


section ProofsLocalPay72PriceProofP6463x236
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
theorem uChE {P:ℤ} (hp0:2048≤P):Rules53 .p P ⟨30000003000,3000,-29547674549,1745606342,30000008000,-30000000000,-6229440588,0,3097632815,30000005000,1467349263,1994124966,-13601422574,30000000100,431147447,835403219,1561771521⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have s:=h.q.hv.1
  have y:=h.q.hL
  have o:=h.q.hX
  have d:=h.q.hv.2
  have u2:=h.limit
  have u4:=h.q.he.1
  have u8:=h.pay.pos
  have u9:=hz.hw
  have v1:=h.q.hr
  have v6:=h.pay.floor
  have y2:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨l,m,u3,u7⟩|⟨l,m,u3,u7,y1⟩|⟨l,m⟩|⟨l,m,u3⟩|⟨l,m⟩|⟨l,m,u3⟩|⟨l,m,u3⟩|⟨l,m⟩
  ·rcases h.ucJ with ⟨x,u5⟩|⟨x,u5⟩|⟨x,u5,v0,v2⟩|⟨x,u5,v0,v2⟩|⟨x,u5,v0,v2⟩|⟨x,u5,v0,v2⟩|⟨x,u5,v0,v2⟩;obtain j|j:=h.byT74 0;linarith only[ζ,n,s,d,h.bi,h.so,h.cz,u8,ez,ezr,l,m,u3,u7,x,j];linarith only[ζ,n,s,v1,h.bi,h.so,h.cz,u8,re,ez,ezr,l,m,u3,u7,j];obtain j|j:=step53 k (-1);linarith only[ζ,n,u4,s,v1,h.so,h.cz,u8,ut,ez,l,m,u3,u7,x,j];obtain t|t:=step53 e 0;linarith only[ζ,n,v1,h.bi,h.cz,u8,y2,un,ezr,erz,l,m,u3,u7,j,t];linarith only[ζ,n,h.q.hi,h.bi,h.cz,u8,re,ut,ez,erz,l,m,u3,u7,x,t];linarith only[ζ,n,h.q.he.2,h.q.hi,h.bi,h.cz,u8,ut,ez,erz,l,m,u3,u7,x,u5,v0];linarith only[ζ,n,h.q.he.2,h.q.hi,h.bi,h.cz,u8,ut,ez,erz,l,m,u3,u7,x,u5,v0];linarith only[ζ,n,h.q.hi,s,h.bi,h.cz,u8,ut,ez,erz,l,m,u3,u7,x,u5,v0];linarith only[ζ,n,s,h.bi,h.cz,u8,ut,ez,erz,l,m,u3,u7,x,u5,v0,v2];linarith only[ζ,n,s,h.bi,h.so,h.cz,u8,ut,ez,l,m,u3,u7,x,u5,v0,v2]
  ·linarith only[ζ,n,s,d,h.bi,h.so,u8,y2,un,hmin,ez,ezr,l,m,u3,u7,y1]
  ·rcases h.noGPay with x|⟨x,u5⟩|x;linarith only[u4,s,d,h.b0,h.so,hmin,az,u9,l,x];rcases h.cash67 with j|⟨j,u0⟩;exact g0 Y8 0 x j;linarith only[ζ,n,y,o,s,d,h.bi,h.cz,v6,un,av,hmin,ez,ezr,u9,l,m,u0];rcases h.ucJ with ⟨j,u0⟩|⟨j,u0⟩|⟨j,u0,u6,u1⟩|⟨j,u0,u6,u1⟩|⟨j,u0,u6,u1⟩|⟨j,u0,u6,u1⟩|⟨j,u0,u6,u1⟩;rcases h.cash67 with t|⟨t,v3⟩;exact g0 Y8 0 j t;linarith only[ζ,n,y,o,s,d,h.bi,h.cz,um,hmin,ezr,erz,az,u9,l,m,x,v3];linarith only[ζ,n,y,o,s,d,h.bi,h.cz,u2,re,ut,hmin,ez,l,m,x,j,u0];rcases h.ucM with t|t|t|t|⟨t,v3⟩|t|t|t;exact g0 Y8 1 j t;exact p0 Y1 0 u0 t;linarith only[ζ,n,y,o,u4,d,h.bi,h.cz,y2,re,un,hmin,ezr,l,m,u6,u1,t];obtain v7|v7:=ubV hwke (by decide) 426;linarith only[ζ,n,y,o,u4,s,h.bi,h.cz,u2,ut,hmin,ez,erz,l,m,j,t,v7];obtain v4|v4:=h.byH74 128;linarith only[ζ,n,y,o,u4,s,d,h.bi,h.cz,v6,ut,erz,l,m,j,t,v7,v4];obtain y0|y0:=ubS (ubj a) (by decide) 344;linarith only[ζ,n,y,o,u4,s,h.bi,h.cz,u2,ut,ay,ez,erz,l,m,j,t,v4,y0];obtain v5|v5:=step53 a 690;linarith only[ζ,n,y,o,u4,s,h.bi,h.cz,u2,ut,ez,u9,l,m,j,t,v4,v5];obtain v8|v8:=ubV hwke (by decide) 430;linarith only[ζ,n,y,o,s,h.bi,h.cz,u2,ut,ez,erz,l,m,j,t,v4,v5,v8];obtain v9|v9:=h.byR74 172;linarith only[ζ,n,y,o,s,h.bi,h.cz,u2,ut,ez,erz,l,m,j,t,v5,v8,v9];linarith only[ζ,n,y,o,u4,s,h.bi,h.cz,u2,v6,ut,ez,erz,l,m,j,t,v9];linarith only[ζ,n,y,o,s,d,v1,h.bi,h.cz,u2,re,ut,hmin,l,m,j,t,v3];linarith only[ζ,n,y,o,u4,s,d,h.bi,h.cz,ut,hmin,erz,az,l,m,j,u6,t];linarith only[ζ,n,y,o,u4,s,d,v1,h.bi,h.cz,u2,ut,hmin,erz,l,m,j,t];linarith only[ζ,n,y,o,u4,s,d,v1,h.bi,h.cz,u2,ut,hmin,erz,l,m,j,t];linarith only[ζ,n,y,o,s,d,h.bi,h.cz,u2,re,ut,hmin,ez,l,m,x,j,u1];linarith only[ζ,n,y,o,s,d,h.bi,h.cz,ut,hmin,ez,az,u9,l,m,j,u6,u1];rcases h.zero67 with t|t|t|⟨t,v3⟩|t|t|t;exact g0 Y8 1 j t;exact p0 Y1 0 u0 t;linarith only[ζ,n,y,o,u4,s,h.bi,h.cz,u2,ut,hmin,ez,u9,l,m,j,u1,t];linarith only[ζ,n,y,o,s,d,v1,h.bi,h.cz,u2,ut,hmin,ezr,u9,l,m,j,v3];linarith only[ζ,n,y,o,u4,s,d,h.bi,h.cz,re,ut,hmin,u9,l,m,j,u1,t];linarith only[ζ,n,y,o,s,d,v1,h.bi,h.cz,u2,re,ut,hmin,u9,l,m,j,t];linarith only[ζ,n,y,o,s,d,v1,h.bi,h.cz,u2,re,ut,hmin,u9,l,m,j,t];linarith only[ζ,n,y,o,s,d,h.bi,h.cz,u2,re,ut,hmin,ez,l,m,x,j,u1]
  ·linarith only[ζ,n,y,o,u4,s,d,v1,h.q.ha,h.bi,v6,rb,hmin,ezr,erz,l,m,u3]
  ·rcases h.noGPay with x|⟨x,u5⟩|x;linarith only[u4,s,d,h.b0,h.so,hmin,az,u9,l,x];rcases h.cash67 with j|⟨j,u0⟩;exact g0 Y8 0 x j;linarith only[ζ,n,y,o,s,d,h.bi,h.cz,v6,un,av,hmin,ez,ezr,u9,l,m,u0];rcases h.ucJ with ⟨j,u0⟩|⟨j,u0⟩|⟨j,u0,u6,u1⟩|⟨j,u0,u6,u1⟩|⟨j,u0,u6,u1⟩|⟨j,u0,u6,u1⟩|⟨j,u0,u6,u1⟩;linarith only[ζ,n,y,o,s,d,h.bi,h.cz,um,hmin,ez,ezr,az,u9,l,m,x,u0];linarith only[ζ,n,y,o,s,d,h.bi,h.cz,u2,re,ut,hmin,ez,l,m,x,j,u0];linarith only[ζ,n,y,o,u4,s,d,h.bi,h.cz,u2,ut,hmin,erz,l,m,x,j,u1];linarith only[ζ,n,y,o,s,d,h.bi,h.cz,u2,re,ut,hmin,ez,l,m,x,j,u1];linarith only[ζ,n,y,o,s,d,h.bi,h.cz,ut,hmin,ez,az,u9,l,m,j,u6,u1];linarith only[ζ,n,y,o,s,d,h.bi,h.cz,u2,re,ut,hmin,ez,l,m,x,j,u1];linarith only[ζ,n,y,o,s,d,h.bi,h.cz,u2,re,ut,hmin,ez,l,m,x,j,u1]
  ·linarith only[ζ,n,y,s,d,h.bi,h.cz,u8,um,ut,uk,hmin,ez,kwz,l,m,u3]
  ·linarith only[ζ,n,y,o,s,d,h.bi,u8,um,ut,uk,hmin,ez,kwz,l,m,u3]
  ·linarith only[ζ,n,y,o,s,d,h.bi,h.cz,u8,um,ut,uk,hmin,ez,kwz,l,m]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hX
  have t:=h.pay.pos
  have x:=h.q.hv.1
  have y:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have o:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases ucN cost hp with ⟨l,j⟩|⟨l,j,n⟩|⟨l,j,n⟩|⟨l,j⟩;rcases hf with m|m;linarith only[ζ,h.q.hc,h.q.hL,s,x,y,h.bi,h.cz,t,h.pay.floor,um,ut,av,uk,hmin,hg,ie,j,m];linarith only[ζ,h.q.hc,h.q.hL,s,x,y,h.q.ha,h.bi,h.so,h.cz,t,ut,av,hmin,hg,ie,l,j,m];linarith only[ζ,h.q.hc,h.q.hL,s,h.bi,h.so,h.cz,t,um,ut,uv,hmin,hg,ie,gr,her,j,n];rcases hf with m|m;linarith only[ζ,h.q.hc,s,x,y,h.bi,h.so,h.cz,t,um,ut,hmin,hg,ie,l,j,n,m];linarith only[ζ,h.q.hc,s,h.bi,h.so,h.cz,t,un,ut,av,hmin,hg,ie,her,hw,l,j,n,m];linarith only[ζ,h.q.hL,s,x,y,h.bi,h.cz,h.pay.floor,um,ut,av,cm,hmin,ie,gr,her,hw,l,j]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.pay.pos
  have m:=h.q.hv.2
  have n:=h.q.hc
  have s:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with j|j;linarith only[ζ,n,s,m,h.q.ha,h.bi,h.so,h.cz,l,ut,av,hmin,hg,ie,hk,hL,hX,wax0,wax1,j];linarith only[ζ,n,s,m,h.bi,h.so,h.cz,l,um,ut,hmin,hg,ie,hk,hX,lmu,wax0,wax1,j];rcases nu with j|j;linarith only[ζ,n,s,m,h.q.ha,h.bi,h.so,h.cz,l,ut,av,hmin,hg,ie,hk,xmu,wax0,wax1,wax3,j];linarith only[ζ,n,s,m,h.bi,h.so,h.cz,l,um,ut,hmin,hg,ie,hk,xmu,wax0,wax1,wax3,j];rcases nu with j|j;linarith only[ζ,n,s,m,h.q.ha,h.bi,h.so,h.cz,l,ut,av,hmin,hg,ie,hk,wax0,wax1,wax2,wax3,j];linarith only[ζ,n,s,m,h.bi,h.so,h.cz,l,um,ut,hmin,hg,ie,hk,wax0,wax1,wax2,wax3,j];linarith only[ζ,n,h.bi,h.so,h.cz,l,re,ut,ur,ue,hmin,ie,hk,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j;linarith only[ζ,s,m,h.q.ha,h.bi,h.so,h.cz,l,ut,av,cm,hmin,ie,hk,hX,lmu,xmu,g0x0,y,j];linarith only[ζ,m,h.bi,h.so,h.cz,l,re,ut,uv,uk,cm,hmin,ie,hk,lmu,xmu,g0x0,y,j]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have m:=h.q.hv.1
  have n:=h.q.hv.2
  have t:=h.q.hc
  have x:=h.q.hL
  have d:=h.q.hX
  have u0:=h.pay.pos
  have u2:=h.q.ha
  have u4:=high.w2
  have u5:=h.q.he.2
  have u8:=h.q.hp
  have v7:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=u8;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=u8;have:=l;omega
  have htri:2∣3*r-2*G-e:=by have:=u8;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=u8;omega
  have hrp:2∣r-G-e:=by have:=u8;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun ζ=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[m,n,u2,h.b0,h.so,hmin,hg,hw,l,wax0]
   ·linarith only[m,n,u2,h.b0,h.so,hmin,hg,hw,l,wax0]
   ·linarith only[ζ,t,d,m,n,h.so,h.cz,u0,ut,av,hmin,hg,ie,la,hw,l,wax0,wax1,wax2]
   ·linarith only[ζ,t,x,d,m,n,u2,h.bi,h.cz,u0,ut,av,hmin,hg,ie,la,l,wax0,wax1]
   ·linarith only[ζ,t,m,n,u2,h.bi,h.cz,u0,ut,av,hmin,hg,ie,la,l,wax0,wax1,wax2,wax3]
   ·obtain j|j:=ubV hgre (by decide) (-101);obtain u3|u3:=ubV hkpe (by decide) 334;linarith only[ζ,t,x,m,n,h.bi,h.cz,u0,ut,av,hg,ie,la,l,wax0,wax1,wax2,j,u3];obtain u9|u9:=ubV hgap (by decide) 309;linarith only[ζ,t,x,m,n,h.bi,h.so,h.cz,u0,ut,av,hg,ie,l,wax0,wax1,wax2,u3,u9];obtain v0|v0:=ubV hkpe (by decide) 335;exact FQ.f8 Y21 0 m u2 h.b0 h.so ie j u9 v0;obtain u6|u6:=ubV hgre (by decide) (-102);obtain v1|v1:=ubV hwke (by decide) 2023;linarith only[ζ,t,x,m,n,h.bi,h.cz,u0,ut,av,hg,ie,la,l,wax0,wax1,wax2,u6,v1];obtain v2|v2:=step53 G 2076;linarith only[ζ,t,x,m,h.bi,h.so,h.cz,u0,ut,av,hg,ie,la,l,wax0,wax1,wax2,v1,v2];obtain v3|v3:=ubV hwke (by decide) 2024;linarith only[l,g0x0,wax0,u6,v2,v3];obtain v4|v4:=ubS u8 (by decide) 726;linarith only[hg,l,wax0,u6,v3,v4];obtain v5|v5:=ubV hgap (by decide) 312;linarith only[ζ,t,x,m,h.bi,h.so,h.cz,u0,ut,av,hg,ie,la,l,wax0,wax1,wax2,v4,v5];obtain v6|v6:=ubV htri (by decide) 103;linarith only[ζ,t,x,m,n,u2,h.cz,u0,ut,av,hg,ie,la,l,wax0,wax1,wax2,v5,v6];linarith only[ζ,t,x,m,n,u2,h.bi,h.cz,u0,ut,av,hg,ie,la,l,wax0,wax1,wax2,v6];linarith only[ζ,t,x,u5,m,n,u2,h.cz,u0,ut,av,hg,la,l,wax0,wax1,wax2,v0,u6];linarith only[ζ,t,x,u5,m,n,u2,h.cz,u0,ut,av,hmin,hg,la,l,wax0,wax1,wax2,j]
   ·rcases h.ubv high with ⟨j,s⟩|⟨j,s,u1,o⟩|⟨j,s,u1,o⟩|⟨j,s,u1,o,u7⟩|⟨j,s,u1,o,u7⟩;linarith only[ζ,t,d,m,n,h.bi,h.cz,v7,av,hmin,ie,lm,l,u4,g0x0,wax0,wax1,wax2,s];linarith only[ζ,t,d,u5,m,n,h.bi,h.cz,ut,hmin,l,u4,g0x0,wax0,wax1,wax2,j,s,o];linarith only[ζ,t,d,u5,n,h.bi,h.cz,ut,hmin,lm,l,high.w5,g0x0,wax0,wax1,wax2,j,s,o];linarith only[ζ,t,d,m,n,h.bi,h.cz,ut,hmin,ie,lm,l,g0x0,wax0,wax1,wax2,j,s,o];linarith only[ζ,t,d,m,n,h.bi,h.cz,ut,hmin,ie,lm,l,g0x0,wax0,wax1,wax2,j,s,o]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.ubv high with ⟨j,s⟩|⟨j,s,u1,o⟩|⟨j,s,u1,o⟩|⟨j,s,u1,o,u7⟩|⟨j,s,u1,o,u7⟩;rcases h.cash67 with u3|⟨u3,v8⟩;exact g0 Y8 0 j u3;linarith only[ζ,t,x,d,m,n,h.bi,h.cz,v7,av,hmin,ie,lm,l,u4,g0x0,wax0,wax1,v8];linarith only[ζ,t,x,d,u5,m,n,h.bi,h.cz,ut,hmin,l,u4,g0x0,wax0,wax1,j,s,o];linarith only[ζ,t,x,d,u5,n,h.bi,h.cz,ut,hmin,lm,l,high.w5,g0x0,wax0,wax1,j,s,o];linarith only[ζ,t,x,d,m,n,h.bi,h.cz,ut,hmin,ie,lm,l,g0x0,wax0,wax1,j,s,o];linarith only[ζ,t,x,d,m,n,h.bi,h.cz,ut,hmin,ie,lm,l,g0x0,wax0,wax1,j,s,o]
    ·rcases h.ubv high with ⟨j,s⟩|⟨j,s,u1,o⟩|⟨j,s,u1,o⟩|⟨j,s,u1,o,u7⟩|⟨j,s,u1,o,u7⟩;rcases h.cash67 with u3|⟨u3,v8⟩;exact g0 Y8 0 j u3;linarith only[ζ,t,x,d,m,n,h.bi,h.cz,v7,av,hmin,ie,lm,l,u4,g0x0,wax1,ge8,v8];linarith only[ζ,t,x,d,u5,m,n,h.bi,h.cz,ut,hmin,l,u4,g0x0,wax1,ge8,j,s,o];linarith only[ζ,t,x,d,u5,n,h.bi,h.cz,ut,hmin,lm,l,high.w5,g0x0,wax1,ge8,j,s,o];linarith only[ζ,t,x,d,m,n,h.bi,h.cz,ut,hmin,ie,lm,l,g0x0,wax1,ge8,j,s,o];linarith only[ζ,t,x,d,m,n,h.bi,h.cz,ut,hmin,ie,lm,l,g0x0,wax1,ge8,j,s,o]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 g0x0 with j|⟨j,s⟩|j;linarith only[ζ,x,d,m,n,u2,h.bi,h.cz,u0,ut,av,hmin,ie,la,l,g0x0,g0x1,y,j];linarith only[ζ,d,m,n,u2,h.bi,h.cz,u0,ut,av,hmin,ie,la,l,g0x0,g0x1,y,j,s];linarith only[ζ,x,d,m,n,h.bi,h.cz,v7,ut,av,hmin,ie,lm,l,u4,g0x0,g0x1,y,j]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 g0x0 with j|⟨j,s,u1⟩|j;linarith only[ζ,x,d,m,n,u2,h.bi,h.cz,u0,ut,av,cm,hmin,ie,la,l,g0x0,y,j];linarith only[ζ,m,n,u2,h.bi,h.cz,u0,ut,av,cm,hmin,ie,la,l,g0x0,y,j,s,u1];linarith only[ζ,x,d,m,n,h.bi,h.cz,v7,ut,av,cm,hmin,ie,lm,l,u4,g0x0,y,j]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,x,d,m,n,h.bi,h.cz,u0,ut,av,cm,hmin,ie,lm,la,l,u4,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay72PriceProofP6463x236
