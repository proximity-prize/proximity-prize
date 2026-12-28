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
section ProofsLocalPay72PriceProofA6463x266gen71br14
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
theorem uBAu {P:ℤ} (hp0:64≤P):Rules53 .a P ⟨7169639453,3000,-13478694416,3074580926,3664768182,-3131466363,-357860259,495001128,2304739433,120,52339180,200,-3480388627,1106274938,178675377,0,184379155⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:64≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have x:=h.q.hv.2
  have y:=h.q.he.1
  have o:=h.q.hL
  have u0:=h.pay.pos
  have u3:=h.pay.pole.1
  have u6:=h.q.hr
  have v3:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨j,n,u4,u1⟩|⟨j,n,u4,u1,v0⟩|⟨j,n⟩|⟨j,n,u4⟩|⟨j,n⟩|⟨j,n,u4⟩|⟨j,n,u4⟩|⟨j,n⟩
  ·rcases h.ucJ with ⟨t,d⟩|⟨t,d⟩|⟨t,d,u2,u5⟩|⟨t,d,u2,u5⟩|⟨t,d,u2,u5⟩|⟨t,d,u2,u5⟩|⟨t,d,u2,u5⟩
   ·obtain s|s:=h.byT74 0;linarith only[ζ,m,y,x,h.bi,h.so,h.cz,u0,uv,av,uk,ay,ezr,n,u1,t,s];linarith only[ζ,m,y,v3,x,h.bi,h.so,h.cz,u0,un,yn,ezr,j,n,u1,s]
   ·obtain s|s:=step53 k (-1)
    ·linarith only[ζ,m,v3,x,u6,h.so,h.cz,u0,ut,yn,ez,j,n,u1,t,s]
    ·rcases h.vCases with l|⟨l,v1,v8,y0,y1,v9⟩
     ·linarith only[ζ,m,u6,h.bi,h.cz,u0,re,ut,ue,yn,j,n,u1,t,s,l]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv l
      linarith only[ζ,m,h.q.hi,h.bi,h.cz,u0,u3,yn,j,n,u1,d,l,v1,v9,ve,vr]
   ·linarith only[ζ,m,x,h.bi,h.so,h.cz,u0,u3,un,av,yn,ezr,j,n,u1,d,u2]
   ·linarith only[ζ,m,y,x,h.bi,h.cz,u0,u3,ut,av,yn,erz,j,n,u1,d,u2]
   ·linarith only[ζ,m,y,x,h.bi,h.so,h.cz,u0,u3,un,yn,ezr,j,n,u1,d,u2]
   ·linarith only[ζ,m,y,x,h.bi,h.cz,ut,av,yn,erz,j,n,u1,t,d,u2,u5]
   ·linarith only[ζ,m,y,x,h.bi,h.so,h.cz,ut,yn,erz,j,n,u1,t,d,u2,u5]
  ·rcases h.ucJ with ⟨t,d⟩|⟨t,d⟩|⟨t,d,u2,u5⟩|⟨t,d,u2,u5⟩|⟨t,d,u2,u5⟩|⟨t,d,u2,u5⟩|⟨t,d,u2,u5⟩
   ·obtain s|s:=h.byT74 0;linarith only[ζ,m,y,x,h.bi,h.so,u0,uv,av,uk,ay,hmin,ezr,n,u1,v0,t,s];linarith only[ζ,m,y,v3,x,h.bi,h.so,u0,un,yn,hmin,ezr,j,n,u1,v0,s]
   ·obtain s|s:=step53 k (-1)
    ·linarith only[ζ,m,v3,x,u6,h.so,u0,ut,yn,hmin,ez,j,n,u1,v0,t,s]
    ·rcases h.vCases with l|⟨l,v1,v8,y0,y1,v9⟩
     ·linarith only[ζ,m,u6,h.bi,u0,re,ut,ue,yn,hmin,j,n,u1,v0,t,s,l]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv l
      linarith only[ζ,m,h.q.hi,h.bi,u0,u3,yn,hmin,j,n,u1,v0,d,l,v1,v9,ve,vr]
   ·linarith only[ζ,m,x,h.bi,h.so,u0,u3,un,av,yn,hmin,ezr,j,n,u1,v0,d,u2]
   ·linarith only[ζ,m,y,x,h.bi,u0,u3,ut,av,yn,hmin,erz,j,n,u1,v0,d,u2]
   ·linarith only[ζ,m,y,x,h.bi,h.so,u0,u3,un,yn,hmin,ezr,j,n,u1,v0,d,u2]
   ·linarith only[ζ,m,y,x,h.bi,ut,av,yn,hmin,erz,j,n,u1,v0,t,d,u2,u5]
   ·linarith only[ζ,m,y,x,h.bi,h.so,ut,yn,hmin,erz,j,n,u1,v0,t,d,u2,u5]
  ·rcases h.noGPay with t|⟨t,d⟩|t;linarith only[ζ,m,o,v3,x,h.bi,h.cz,u0,um,ut,ay,hmin,erz,az,hz.hw,j,n,t];linarith only[ζ,m,o,y,x,h.bi,h.cz,un,av,yn,hmin,ezr,erz,hz.hw,j,n,t,d];rcases h.ucJ with ⟨s,u9⟩|⟨s,u9⟩|⟨s,u9,v7,u7⟩|⟨s,u9,v7,u7⟩|⟨s,u9,v7,u7⟩|⟨s,u9,v7,u7⟩|⟨s,u9,v7,u7⟩;linarith only[ζ,m,o,y,x,h.bi,h.cz,un,av,yn,hmin,ezr,erz,hz.hw,j,n,s,u9];linarith only[ζ,m,o,y,x,h.bi,h.cz,h.limit,u3,un,uv,ay,hmin,ezr,j,n,t,u9];linarith only[ζ,m,o,y,v3,x,u6,h.bi,h.cz,ut,yn,ay,hmin,erz,j,n,s,u7];linarith only[ζ,m,o,y,x,u6,h.bi,h.cz,h.limit,u3,ut,ay,hmin,ezr,erz,j,n,u7];linarith only[ζ,m,o,y,x,u6,h.bi,h.cz,ut,yn,hmin,erz,hz.hw,j,n,s,v7,u7];rcases h.zero67 with l|l|l|⟨l,v1⟩|l|l|l;exact FQ.f1 Yx 0 s l;exact FQ.f3 Y1 0 u9 l;linarith only[ζ,m,o,y,v3,x,u6,h.bi,h.cz,ut,ay,hmin,erz,j,n,s,u7,l];linarith only[ζ,m,o,y,x,u6,h.bi,h.cz,ut,ay,hmin,ezr,erz,j,n,s,l,v1];linarith only[ζ,m,o,y,x,u6,h.bi,h.cz,ut,ay,hmin,ezr,erz,j,n,s,u7,l];linarith only[ζ,m,o,y,x,u6,h.bi,h.cz,ut,ay,hmin,ezr,erz,j,n,s,u7,l];linarith only[ζ,m,o,y,x,u6,h.bi,h.cz,ut,ay,hmin,ezr,erz,j,n,s,u7,l];rcases h.zero67 with l|l|l|⟨l,v1⟩|l|l|l;exact FQ.f1 Yx 0 s l;exact FQ.f3 Y1 0 u9 l;linarith only[ζ,m,o,y,v3,x,u6,h.bi,h.cz,ut,ay,hmin,erz,j,n,s,u7,l];linarith only[ζ,m,o,y,x,u6,h.bi,h.cz,ut,ay,hmin,ezr,erz,j,n,s,l,v1];linarith only[ζ,m,o,y,x,u6,h.bi,h.cz,ut,ay,hmin,ezr,erz,j,n,s,u7,l];linarith only[ζ,m,o,y,x,u6,h.bi,h.cz,ut,ay,hmin,ezr,erz,j,n,s,u7,l];linarith only[ζ,m,o,y,x,h.bi,h.cz,u3,un,ay,hmin,ezr,erz,hz.hw,j,n,u7,l]
  ·linarith only[ζ,m,o,y,v3,x,u6,h.bi,ut,yn,rb,hmin,ezr,erz,j,n,u4]
  ·linarith only[ζ,m,o,y,x,h.bi,h.cz,u3,un,yn,rb,hmin,ezr,erz,hz.hw,j,n]
  ·rcases h.vCases with t|⟨t,d,u2,u5,y4,y2⟩
   ·obtain s|s:=ubV hwke (by decide) (-1);exact FQ.f5 Yn 0 v3 ez kwz s;rcases h.uCases with l|⟨l,v1,v8,y0,y1⟩;rcases h.ucJ with ⟨v2,u8⟩|⟨v2,u8⟩|⟨v2,u8,v4,v5⟩|⟨v2,u8,v4,v5⟩|⟨v2,u8,v4,v5⟩|⟨v2,u8,v4,v5⟩|⟨v2,u8,v4,v5⟩;obtain v6|v6:=h.byT74 0;linarith only[l,v2,v6];linarith only[ζ,m,o,y,x,h.bi,h.so,h.cz,u0,yn,hmin,j,u4,t,s,l,v6];obtain v6|v6:=step53 k (-1);linarith only[ζ,m,o,y,v3,x,h.so,h.cz,u0,u3,yn,hmin,j,u4,s,l,v6];linarith only[ζ,m,o,y,h.bi,h.cz,u0,u3,yn,hmin,kwz,j,u4,t,s,l,v6];linarith only[ζ,m,o,h.q.he.2,h.bi,h.so,h.cz,u0,u3,ay,hmin,ez,j,u4,t,l,u8,v4];linarith only[ζ,m,o,h.bi,h.so,h.cz,u0,u3,ay,hmin,ez,j,u4,t,l,u8,v4,v5];linarith only[ζ,m,o,h.q.he.2,h.bi,h.so,h.cz,u0,u3,ay,hmin,ez,j,u4,t,l,u8,v4];linarith only[ζ,m,o,x,h.bi,h.so,h.cz,u3,ay,hmin,ez,j,u4,t,l,u8,v4,v5];linarith only[ζ,m,o,x,h.bi,h.so,h.cz,u3,ay,hmin,ez,j,u4,t,l,u8,v4,v5];rcases h.cash67 with v2|⟨v2,u8⟩;exact FQ.f1 Yx 1 v1 v2;linarith only[ζ,m,o,x,h.bi,h.cz,uk,ay,hmin,ez,j,u4,t,s,l,v1,v8,u8]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv t
    rcases h.neg hz with s|⟨s,u9⟩;linarith only[ζ,m,o,h.q.hi,h.bi,h.cz,u0,u3,yn,hmin,j,u4,t,u5,y2,ve,s];obtain l|l:=ubV hwke (by decide) 0;exact FQ.f4 Y2b 0 t ve u9 l;linarith only[ζ,m,o,y,h.q.hi,h.bi,h.cz,u0,u3,yn,hmin,j,u4,t,y2,s,l]
  ·linarith only[ζ,m,o,x,h.bi,u0,ut,uv,av,uk,ay,hmin,ez,kz,kwz,j,n,u4]
  ·linarith only[ζ,m,o,x,h.bi,h.cz,u0,ut,uv,av,uk,ay,hmin,ez,kz,kwz,j,n]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:64≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hv.2
  have t:=h.q.he.2
  have x:=h.pay.pos
  have y:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have o:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases ucN cost hp with ⟨l,j⟩|⟨l,j,n⟩|⟨l,j,n⟩|⟨l,j⟩;rcases hf with m|m;linarith only[ζ,h.q.hc,h.q.hL,t,h.q.hi,s,h.bi,h.so,h.cz,x,y,ut,uk,yn,hmin,hg,j,m];linarith only[ζ,h.q.hc,h.q.hL,t,h.q.hv.1,s,h.q.ha,h.bi,h.so,h.cz,x,y,av,yn,hmin,hg,l,j,m];rcases hf with m|m;linarith only[ζ,h.q.hc,h.q.hL,t,s,h.bi,h.so,h.cz,x,ut,uv,av,yn,ay,hmin,hg,l,n,m];linarith only[ζ,h.q.hc,h.q.hL,t,h.q.hv.1,s,h.bi,h.so,h.cz,x,y,un,av,yn,hmin,hg,j,n,m];linarith only[ζ,h.q.hi,s,h.bi,h.so,h.cz,x,ut,uv,av,ay,cm,hmin,ie,gr,her,l,j,n];linarith only[ζ,h.q.hL,t,h.q.hi,s,h.bi,h.cz,h.pay.floor,ut,uv,av,ay,cm,hmin,gr,her,hw,l,j]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:64≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.pay.pos
  have s:=h.q.he.2
  have x:=h.q.hv.2
  have o:=h.pay.pole.1
  have u1:=h.q.hc
  have u5:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with j|j;linarith only[ζ,u1,s,u5,x,h.q.ha,h.bi,h.so,h.cz,m,o,av,yn,hmin,hg,hk,lmu,wax0,wax1,j];linarith only[ζ,u1,s,x,h.bi,h.so,h.cz,m,ut,uv,av,yn,ay,hmin,hg,hk,lmu,wax0,wax1,j]
   ·rcases nu with j|j;linarith only[ζ,u1,s,u5,x,h.q.ha,h.bi,h.so,h.cz,m,o,av,yn,hmin,hg,hk,wax0,wax1,wax3,j];linarith only[ζ,u1,s,x,h.bi,h.so,h.cz,m,ut,uv,av,yn,ay,hmin,hg,hk,wax0,wax1,wax3,j]
   ·rcases nu with j|j;linarith only[ζ,u1,s,u5,x,h.q.ha,h.bi,h.so,h.cz,m,o,av,yn,hmin,hg,hk,lmu,wax0,wax3,j];linarith only[ζ,u1,s,x,h.bi,h.so,h.cz,m,ut,uv,av,yn,ay,hmin,hg,hk,lmu,wax0,wax3,j]
   ·rcases h.vCases with j|⟨j,v3,v4,v5,v6,u8⟩
    ·rcases h.uCases with l|⟨l,d,u9,v7,v8⟩;obtain n|n:=step53 w 1;obtain u0|u0:=step53 e 0;linarith only[ζ,u1,h.q.hr,h.q.hs,h.bi,h.cz,m,o,uk,yn,hmin,ie,g0x0,wax0,wax2,j,l,u0];linarith only[ζ,u1,h.bi,h.so,h.cz,m,o,re,yn,hmin,hk,g0x0,wax0,wax2,j,l,n,u0];linarith only[ζ,u1,s,u5,x,h.bi,h.so,h.cz,m,o,yn,hmin,hk,g0x0,wax0,wax2,l,n];rcases h.cash67 with n|⟨n,u3⟩;exact FQ.f1 Yx 1 d n;linarith only[ζ,u1,s,x,h.bi,h.cz,uk,ur,ay,hmin,hk,g0x0,wax0,wax2,j,l,d,u9,u3]
    ·have vr:=hv j
     obtain l|l:=h.byR74 0;linarith only[s,vr,l];linarith only[ζ,u1,x,h.bi,h.so,h.cz,m,o,yn,hmin,ie,hk,g0x0,wax0,wax2,j,u8,l]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j
   ·linarith only[ζ,s,x,h.bi,h.so,h.cz,m,o,re,un,av,yn,cm,hmin,hk,rv,lmu,g0x0,y,j]
   ·rcases uca nuq with l|⟨l,d⟩
    ·linarith only[ζ,s,x,h.bi,h.so,h.cz,m,ut,uv,av,yn,ay,cm,hmin,hk,lmu,g0x0,y,j,l]
    ·rcases h.bucket hg with n|⟨n,u3⟩|⟨n,u3⟩|⟨n,u3⟩
     ·linarith only[hmin,g0x0,n]
     ·linarith only[ζ,s,x,h.bi,h.so,h.cz,m,re,ut,av,ue,ay,hmin,hk,rv,g0x0,y,l,d,u3]
     ·rcases h.vCases with u0|⟨u0,v9,y0,y1,y2,v0⟩
      ·rcases h.uCases with u2|⟨u2,u7,v1,y3,y4⟩;obtain u4|u4:=step53 w 1;obtain u6|u6:=step53 e 0;linarith only[ζ,h.q.hr,h.q.hs,h.bi,h.cz,m,o,uk,yn,cm,hmin,ie,y,l,d,n,u0,u2,u6];linarith only[ζ,h.bi,h.so,h.cz,m,o,re,yn,cm,hmin,hk,y,l,d,n,u0,u2,u4,u6];linarith only[ζ,s,u5,x,h.bi,h.so,h.cz,m,o,yn,cm,hmin,hk,y,l,d,n,u2,u4];rcases h.cash67 with u4|⟨u4,v2⟩;exact FQ.f1 Yx 1 u7 u4;linarith only[ζ,s,x,h.bi,h.cz,uk,ur,ay,cm,hmin,hk,y,l,d,n,u0,u2,u7,v1,v2]
      ·have vr:=hv u0
       obtain u2|u2:=h.byR74 0;linarith only[s,vr,u2];linarith only[ζ,x,h.bi,h.so,h.cz,m,o,yn,cm,hmin,ie,hk,y,l,d,n,u0,v0,u2]
     ·linarith only[ζ,s,x,h.bi,h.so,h.cz,m,re,ut,av,ue,ay,cm,hmin,hk,rv,y,l,d,u3]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:64≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have l:=h.q.hv.2
  have m:=h.q.he.2
  have s:=h.q.hc
  have o:=h.q.hv.1
  have u1:=h.pay.pos
  have u2:=h.q.hL
  have u4:=high.w2
  have u6:=h.pay.pole.1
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
   ·linarith only[o,l,h.q.ha,h.b0,h.so,hmin,hg,hw,j,wax0]
   ·linarith only[o,l,h.q.ha,h.b0,h.so,hmin,hg,hw,j,wax0]
   ·linarith only[ζ,s,m,o,l,h.so,h.cz,u1,ut,av,yn,hmin,hg,la,hw,j,wax0,wax1,wax2]
   ·linarith only[ζ,s,u2,m,l,h.bi,h.so,h.cz,u1,u6,ut,av,yn,hmin,hg,la,j,wax0,wax1]
   ·linarith only[ζ,s,m,h.q.hi,l,h.bi,h.so,h.cz,u1,ut,av,yn,hmin,hg,la,j,wax0,wax1,wax3]
   ·obtain n|n:=ubV hkpe (by decide) 11;rcases h.vCases with t|⟨t,u7,v2,v0,v3,v4⟩;rcases h.uCases with x|⟨x,v5,v1,v6,v7⟩;obtain u5|u5:=ubV htri (by decide) 2;linarith only[ζ,s,u2,m,o,l,h.q.ha,h.cz,u1,u6,yn,hmin,hg,la,j,wax0,wax2,x,u5];linarith only[ζ,s,u2,m,l,h.bi,h.so,h.cz,u1,u6,yn,la,g0x0,wax0,wax2,n,t,x,u5];linarith only[h.q.he.1,o,h.b0,h.so,hmin,hg,ie,j,wax0,n,v1];linarith only[h.q.hi,hmin,hg,ie,j,wax0,n,t,u7,v0];obtain t|t:=h.byH74 4;linarith only[ζ,s,u2,m,h.q.hi,l,h.bi,h.so,h.cz,u1,ut,uv,ay,j,g0x0,wax0,wax2,n,t];obtain x|x:=ubV htri (by decide) 5;linarith only[ζ,s,u2,m,l,h.bi,h.cz,u1,u6,ut,av,yn,hg,la,j,wax0,wax2,t,x];linarith only[ζ,s,u2,m,h.q.hi,l,h.bi,h.so,h.cz,u1,u6,ut,av,yn,hg,j,wax0,wax2,x]
   ·rcases h.ubv high with ⟨n,d⟩|⟨n,d,u3,u0⟩|⟨n,d,u3,u0⟩|⟨n,d,u3,u0,v8⟩|⟨n,d,u3,u0,v8⟩;linarith only[ζ,s,m,l,h.bi,h.cz,uv,av,ay,hmin,lm,j,u4,g0x0,wax0,wax1,wax2,n,d];obtain t|t:=ubV hgap (by decide) 11;rcases h.vCases with x|⟨x,v5,v1,v6,v7,v9⟩;linarith only[ζ,s,h.bi,h.cz,ut,yn,hmin,ie,j,g0x0,wax0,wax1,wax2,n,d,u3,u0,t,x];linarith only[ζ,s,m,l,h.bi,h.cz,u6,yn,ay,hmin,j,u4,g0x0,wax0,wax1,wax2,u0,x,v9];obtain x|x:=ubV hkpe (by decide) 14;linarith only[m,h.q.ha,j,g0x0,wax0,d,t,x];obtain u5|u5:=h.byH74 4;linarith only[m,wax0,t,x,u5];obtain u8|u8:=step53 p 213;linarith only[ζ,s,o,l,h.bi,h.cz,ut,yn,ie,j,g0x0,wax0,wax1,wax2,n,u3,u0,u5,u8];obtain u9|u9:=h.byH74 5;linarith only[ζ,s,m,o,l,h.bi,h.cz,ut,yn,j,u4,g0x0,wax0,wax1,wax2,n,u3,u8,u9];linarith only[ζ,s,m,o,l,h.bi,h.cz,ut,yn,j,u4,g0x0,wax0,wax1,wax2,n,u3,u0,u9];rcases h.vCases with t|⟨t,u7,v2,v0,v3,v4⟩;linarith only[ζ,s,m,h.q.ha,h.bi,h.cz,ut,yn,hmin,lm,j,g0x0,wax0,wax1,wax2,n,d,u0,t];linarith only[m,h.q.hi,u4,u3,t,u7];linarith only[ζ,s,o,l,h.bi,h.cz,ut,ay,hmin,ie,lm,j,g0x0,wax0,wax1,wax2,n,d,u0];linarith only[ζ,s,o,l,h.bi,h.cz,ut,ay,hmin,ie,lm,j,g0x0,wax0,wax1,wax2,n,d,u0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith only[ζ,s,u2,m,o,l,h.bi,h.cz,h.pay.floor,ut,av,yn,hmin,lm,j,u4,g0x0,wax0,wax1]
    ·linarith only[ζ,s,u2,m,o,l,h.bi,h.cz,h.pay.floor,ut,av,yn,hmin,lm,j,u4,g0x0,wax1,ge8]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,u2,m,l,h.bi,h.so,h.cz,u1,ut,av,yn,hmin,lm,la,j,u4,g0x0,g0x1,y]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,u2,m,l,h.bi,h.so,h.cz,u1,ut,av,yn,cm,hmin,lm,la,j,u4,g0x0,y]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,u2,m,l,h.bi,h.so,h.cz,u1,ut,av,yn,hmin,lm,la,j,u4,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay72PriceProofA6463x266gen71br14

section ProofsLocalPay72PriceProofA6463x265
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
theorem uCgu {P:ℤ} (hp0:2048≤P):Rules53 .a P ⟨30000003000,3000,-29999997000,4154545576,18670232468,-22824762044,0,0,1608989591,30000005000,1054983481,1359852959,-13968809825,30000000100,1443237485,1838072189,178776621⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have s:=h.q.hv.2
  have t:=h.q.hv.1
  have y:=h.q.hL
  have o:=h.q.hX
  have d:=h.q.he.1
  have u1:=h.q.hr
  have u6:=h.pay.pos
  have u9:=h.limit
  have v0:=h.pay.floor
  have v1:=h.q.ha
  have y9:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨j,l,u2,u4⟩|⟨j,l,u2,u4,y8⟩|⟨j,l⟩|⟨j,l,u2⟩|⟨j,l⟩|⟨j,l,u2⟩|⟨j,l,u2⟩|⟨j,l⟩
  ·rcases h.ucJ with ⟨u0,u5⟩|⟨u0,u5⟩|⟨u0,u5,u8,v2⟩|⟨u0,u5,u8,v2⟩|⟨u0,u5,u8,v2⟩|⟨u0,u5,u8,v2⟩|⟨u0,u5,u8,v2⟩;obtain x|x:=h.byT74 0;linarith only[ζ,m,t,s,h.bi,h.so,h.cz,u6,ez,ezr,j,l,u2,u4,u0,x];linarith only[ζ,m,t,s,h.bi,h.so,h.cz,u6,un,ez,ezr,j,l,u2,u4,x];obtain x|x:=step53 k (-1);linarith only[ζ,m,t,s,u1,h.so,h.cz,u6,ut,ez,j,l,u2,u4,u0,x];obtain n|n:=step53 e 0;linarith only[ζ,m,u1,h.bi,h.cz,u6,y9,un,ezr,kz,l,u2,u4,x,n];linarith only[ζ,m,h.q.hi,h.bi,h.cz,u6,re,ut,ez,erz,j,l,u2,u4,u0,n];linarith only[ζ,m,h.q.hi,h.bi,h.cz,u6,ut,ez,ezr,erz,j,l,u2,u4,u0,u5,u8];linarith only[ζ,m,h.q.hi,h.bi,h.cz,u6,ut,ez,ezr,erz,j,l,u2,u4,u0,u5,u8];linarith only[ζ,m,h.q.hi,h.bi,h.cz,u6,ut,ez,ezr,erz,j,l,u2,u4,u0,u5,u8];linarith only[ζ,m,h.bi,h.so,h.cz,u6,ut,ez,erz,j,l,u2,u4,u0,u5,u8,v2];linarith only[ζ,m,t,h.bi,h.so,h.cz,u6,ut,ez,j,l,u2,u4,u0,u5,u8,v2]
  ·linarith only[ζ,m,s,h.bi,h.so,u6,y9,re,un,hmin,ez,ezr,j,l,u2,u4,y8]
  ·rcases h.noGPay with u0|⟨u0,u5⟩|u0;linarith only[d,t,s,h.b0,h.so,hmin,az,hz.hw,j,u0];rcases h.cash67 with x|⟨x,u3⟩;exact FQ.f1 Y8 0 u0 x;obtain n|n:=h.byT74 1026;linarith only[ζ,m,y,o,d,t,s,h.bi,h.cz,av,hmin,ezr,erz,az,j,l,u3,n];obtain v5|v5:=h.byH74 128;linarith only[ζ,m,y,o,d,t,s,u1,v1,h.bi,h.cz,v0,ezr,erz,j,l,n,v5];obtain v6|v6:=h.byT74 1034;linarith only[ζ,m,y,o,d,t,s,h.bi,h.cz,av,ezr,erz,az,j,l,u3,v5,v6];obtain v7|v7:=h.byH74 129;linarith only[ζ,m,y,o,d,t,s,u1,v1,h.bi,h.cz,v0,ezr,erz,j,l,v6,v7];obtain v8|v8:=h.byT74 1042;linarith only[ζ,m,y,o,d,t,s,h.bi,h.cz,av,ezr,erz,az,j,l,u3,v7,v8];obtain v9|v9:=h.byH74 130;linarith only[ζ,m,y,o,d,t,s,u1,v1,h.bi,h.cz,v0,ezr,erz,j,l,v8,v9];obtain y0|y0:=h.byT74 1050;linarith only[ζ,m,y,o,d,t,s,h.bi,h.cz,av,ezr,erz,az,j,l,u3,v9,y0];obtain y1|y1:=h.byH74 131;linarith only[ζ,m,y,o,d,t,s,u1,v1,h.bi,h.cz,v0,ezr,erz,j,l,y0,y1];obtain y2|y2:=h.byT74 1058;linarith only[ζ,m,y,o,d,t,s,h.bi,h.cz,av,ezr,erz,az,j,l,u3,y1,y2];obtain y3|y3:=h.byH74 132;linarith only[ζ,m,y,o,d,t,s,u1,v1,h.bi,h.cz,v0,ezr,erz,j,l,y2,y3];obtain y4|y4:=h.byT74 1066;linarith only[ζ,m,y,o,d,t,s,h.bi,h.cz,av,ezr,erz,az,j,l,u3,y3,y4];obtain y5|y5:=h.byH74 133;linarith only[ζ,m,y,o,d,t,s,u1,v1,h.bi,h.cz,v0,ezr,erz,j,l,y4,y5];obtain y6|y6:=h.byT74 1074;linarith only[ζ,m,y,o,d,t,s,h.bi,h.cz,av,ezr,erz,az,j,l,u3,y5,y6];obtain y7|y7:=h.byH74 134;linarith only[ζ,m,y,o,d,t,s,u1,v1,h.bi,h.cz,v0,ezr,erz,j,l,y6,y7];linarith only[ζ,m,y,o,d,t,s,u1,h.bi,h.cz,v0,av,ezr,erz,j,l,u3,y7];rcases h.ucJ with ⟨x,u3⟩|⟨x,u3⟩|⟨x,u3,v3,u7⟩|⟨x,u3,v3,u7⟩|⟨x,u3,v3,u7⟩|⟨x,u3,v3,u7⟩|⟨x,u3,v3,u7⟩;rcases h.cash67 with n|⟨n,v4⟩;exact FQ.f1 Y8 0 x n;linarith only[ζ,m,y,o,d,t,s,h.bi,h.cz,av,hmin,ezr,erz,az,j,l,u0,v4];linarith only[ζ,m,y,o,t,s,h.bi,h.cz,u9,y9,ut,hmin,ez,ezr,j,l,u0,u3];linarith only[ζ,m,y,o,t,s,h.bi,h.cz,u9,ut,hmin,ez,hz.hw,j,l,u0,x,u7];linarith only[ζ,m,y,o,t,s,u1,h.bi,h.cz,u9,ut,hmin,ez,j,l,u0,x,u7];linarith only[ζ,m,y,o,t,s,u1,h.bi,h.cz,ut,hmin,ez,erz,j,l,x,v3,u7];rcases h.zero67 with n|n|n|⟨n,v4⟩|n|n|n;exact FQ.f1 Y8 1 x n;exact FQ.f3 Y1 0 u3 n;linarith only[ζ,m,y,o,d,t,s,h.bi,h.cz,u9,ut,hmin,erz,j,l,x,u7,n];linarith only[ζ,m,y,o,t,s,u1,h.bi,h.cz,u9,ut,hmin,ez,j,l,x,n,v4];linarith only[ζ,m,y,o,d,t,s,u1,h.bi,h.cz,ut,hmin,erz,j,l,x,u7,n];linarith only[ζ,m,y,o,d,t,s,u1,h.bi,h.cz,u9,ut,hmin,erz,j,l,x,n];linarith only[ζ,m,y,o,d,t,s,u1,h.bi,h.cz,u9,ut,hmin,erz,j,l,x,n];rcases h.zero67 with n|n|n|⟨n,v4⟩|n|n|n;exact FQ.f1 Y8 1 x n;exact FQ.f3 Y1 0 u3 n;linarith only[ζ,m,y,o,d,t,s,h.bi,h.cz,u9,ut,hmin,erz,j,l,x,u7,n];linarith only[ζ,m,y,o,t,s,u1,h.bi,h.cz,u9,ut,hmin,ez,j,l,x,n,v4];linarith only[ζ,m,y,o,d,t,s,u1,h.bi,h.cz,ut,hmin,erz,j,l,x,u7,n];linarith only[ζ,m,y,o,d,t,s,u1,h.bi,h.cz,u9,ut,hmin,erz,j,l,x,n];linarith only[ζ,m,y,o,d,t,s,u1,h.bi,h.cz,u9,ut,hmin,erz,j,l,x,n]
  ·linarith only[ζ,m,y,o,d,t,u1,v1,h.bi,v0,rb,hmin,ez,ezr,erz,j,l,u2]
  ·linarith only[ζ,m,y,o,d,t,s,u1,v1,h.bi,h.cz,v0,rb,hmin,ezr,erz,j,l]
  ·linarith only[ζ,m,y,s,h.bi,h.cz,u6,um,ut,uv,uk,hmin,ez,kwz,j,l,u2]
  ·linarith only[ζ,m,y,o,s,h.bi,u6,um,ut,uv,uk,hmin,ez,kwz,j,l,u2]
  ·linarith only[ζ,m,y,o,s,h.bi,h.cz,u6,um,ut,uv,uk,hmin,ez,kwz,j,l]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hX
  have t:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have x:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases ucN cost hp with ⟨l,j⟩|⟨l,j,n⟩|⟨l,j,n⟩|⟨l,j⟩;rcases hf with m|m;linarith only[ζ,h.q.hc,h.q.hL,s,h.q.hv.2,h.bi,h.cz,t,um,ut,uv,uk,hmin,hg,ie,j,m];linarith only[ζ,h.q.hc,h.q.hL,s,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,t,h.pay.pole.1,av,hmin,hg,ie,l,j,m];rcases hf with m|m;linarith only[ζ,h.q.hc,h.q.hL,s,h.q.hv.2,h.bi,h.so,h.cz,t,um,ut,uv,hmin,hg,ie,l,n,m];linarith only[ζ,h.q.hc,h.q.hL,s,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.so,h.cz,t,h.pay.pole.1,av,hmin,hg,ie,j,n,m];linarith only[ζ,h.q.hc,s,h.q.hi,h.bi,h.cz,t,um,ut,uv,hmin,ie,ef,gr,her,l,j,n];linarith only[ζ,h.q.hL,s,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,um,ut,av,cm,hmin,ie,gr,her,hw,l,j]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.pay.pos
  have n:=h.q.hc
  have o:=h.q.he.2
  have d:=h.pay.pole.1
  have u1:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with j|j;linarith only[ζ,n,o,u1,h.q.ha,h.bi,h.so,h.cz,l,d,av,hmin,hg,ie,hk,hX,lmu,wax0,wax1,j];linarith only[ζ,n,o,h.bi,h.so,h.cz,l,um,ut,uv,hmin,hg,ie,hk,lmu,xmu,wax0,wax1,j];rcases nu with j|j;linarith only[ζ,n,u1,h.q.hv.2,h.q.ha,h.bi,h.so,h.cz,l,d,av,hmin,hg,ie,hk,xmu,wax0,wax1,wax3,j];linarith only[ζ,n,h.q.hv.2,h.bi,h.so,h.cz,l,um,ut,uv,hmin,hg,ie,hk,xmu,wax0,wax1,wax3,j];rcases nu with j|j;linarith only[ζ,n,o,u1,h.q.ha,h.bi,h.so,h.cz,l,d,av,hmin,hg,ie,hk,wax0,wax1,wax2,wax3,j];linarith only[ζ,n,o,h.bi,h.so,h.cz,l,um,ut,uv,hmin,hg,ie,hk,lmu,xmu,wax0,wax3,j];linarith only[ζ,n,h.bi,h.cz,l,d,re,ut,ur,hmin,ie,hk,hs,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j;linarith only[ζ,o,u1,h.q.ha,h.bi,h.so,h.cz,l,d,av,cm,hmin,ie,hk,hL,lmu,xmu,g0x0,y,j];rcases uca nuq with s|⟨s,u0⟩;linarith only[ζ,h.q.hv.2,h.bi,h.so,h.cz,l,um,ut,uv,cm,hmin,ie,hk,lmu,xmu,g0x0,y,j,s];rcases h.bucket hg with m|⟨m,x⟩|⟨m,x⟩|⟨m,x⟩;linarith only[hmin,g0x0,m];linarith only[ζ,h.bi,h.cz,l,re,ut,ur,hmin,ie,hk,hs,rv,xmu,g0x0,y,j,s,u0,x];linarith only[ζ,h.bi,h.cz,l,re,ut,ur,cm,hmin,ie,hk,hs,rv,xmu,y,j,s,u0,m];linarith only[ζ,h.bi,h.so,h.cz,l,re,ut,ur,hmin,ie,hk,rv,xmu,y,j,s,u0,m,x]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have m:=h.q.hv.1
  have n:=h.q.hX
  have t:=h.q.hv.2
  have x:=h.q.hc
  have d:=h.q.ha
  have u0:=h.pay.pos
  have u1:=h.q.hL
  have u2:=h.pay.pole.1
  have u4:=high.w2
  have u5:=h.q.he.1
  have u7:=h.pay.floor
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
   ·linarith only[m,t,d,h.b0,h.so,hmin,hg,hw,j,wax0]
   ·linarith only[m,t,d,h.b0,h.so,hmin,hg,hw,j,wax0]
   ·linarith only[ζ,x,n,h.q.he.2,m,h.so,h.cz,u0,ut,av,hmin,hg,ie,la,hw,j,wax0,wax1,wax2]
   ·linarith only[ζ,x,u1,n,u5,m,d,h.bi,h.cz,u0,u2,av,hmin,hg,ie,la,j,wax0,wax1]
   ·linarith only[ζ,x,m,d,h.bi,h.so,h.cz,u0,u2,av,hmin,hg,ie,la,j,wax0,wax1,wax2,wax3]
   ·linarith only[ζ,x,u1,u5,m,d,h.bi,h.cz,u0,u2,av,hmin,hg,ie,la,j,wax0,wax1,wax2]
   ·rcases h.ubv high with ⟨l,s⟩|⟨l,s,u3,o⟩|⟨l,s,u3,o⟩|⟨l,s,u3,o,u8⟩|⟨l,s,u3,o,u8⟩;rcases h.cash67 with u6|⟨u6,u9⟩;exact FQ.f1 Y8 0 l u6;linarith only[ζ,x,n,m,t,h.bi,h.cz,u7,av,hmin,ie,lm,j,u4,g0x0,wax0,wax1,wax2,u9];linarith only[ζ,x,n,h.q.he.2,t,d,h.bi,h.cz,ut,hmin,j,g0x0,wax0,wax1,wax2,l,s,u3,o];linarith only[ζ,x,n,h.q.he.2,h.bi,h.cz,ut,hmin,ie,lm,j,high.w5,g0x0,wax0,wax1,wax2,l,s,o];linarith only[ζ,x,n,m,t,h.bi,h.cz,ut,hmin,ie,lm,j,g0x0,wax0,wax1,wax2,l,s,o];linarith only[ζ,x,n,m,t,h.bi,h.cz,ut,hmin,ie,lm,j,g0x0,wax0,wax1,wax2,l,s,o]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith only[ζ,x,u1,n,m,t,h.bi,h.cz,u7,ut,av,hmin,ie,lm,j,u4,g0x0,wax0,wax1]
    ·linarith only[ζ,x,u1,n,m,t,h.bi,h.cz,u2,u7,av,hmin,ie,lm,j,u4,g0x0,wax1,ge8]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 g0x0 with l|⟨l,s⟩|l;linarith only[ζ,u1,n,u5,m,d,h.bi,h.cz,u0,u2,av,hmin,ie,la,j,g0x0,g0x1,y,l];linarith only[ζ,n,u5,m,d,h.bi,h.cz,u0,u2,av,hmin,ie,la,j,g0x0,g0x1,y,l,s];linarith only[ζ,u1,n,m,t,h.bi,h.cz,u7,ut,av,hmin,ie,lm,j,u4,g0x0,g0x1,y,l]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,u1,n,m,t,h.bi,h.cz,u0,u2,ut,av,cm,hmin,ie,la,j,u4,g0x0,y]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,u1,n,t,h.bi,h.cz,u0,u2,un,av,hmin,ie,lm,la,j,u4,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay72PriceProofA6463x265
