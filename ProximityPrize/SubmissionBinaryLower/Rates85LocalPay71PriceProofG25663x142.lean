import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.BranchP64Cert0x66
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay72PriceProofG25663x236
import ProximityPrize.SubmissionBinaryLower.Rates85OuterBand72
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
set_option Elab.async false
set_option linter.all false
noncomputable section
private theorem LB {a b : Int} (h : a < b → False) : b ≤ a := Int.not_lt.mp h
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1 → f0
open ProximityPrize.SubmissionBinaryLower.LPR

section ProofsLocalPay71PriceProofG25663x289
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
theorem uCgi:MixRules62 .aux 256 ⟨30000003000,5065773702,-29999997000,-56999867,17589901218,-17532885351,-57007867,0,2651908758,30000005000,1394903185,2038113812,-11160738234,1660168856,542416359,1613552303,0⟩ 276694793:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hc
  have t:=h.q.hv.1
  have x:=h.q.hL
  have y:=h.q.hv.2
  have o:=h.q.hX
  have u2:=h.q.he.1
  have u5:=h.limit
  have u9:=h.pay.floor
  have v3:=h.q.hr
  have v5:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨m,v1,v7,y0⟩|⟨m,v1⟩|⟨m,v1⟩|⟨m,v1⟩|⟨m,v1⟩
  ·have fee73:=uo5 (by decide) m mix
   try simp only[ubq,auxSpec] at fee73
   rcases fee73 with ⟨n,u7,v2,v4⟩|⟨n,u7,v2,v4,v8⟩;linarith only[ζ,s,h.q.hi,h.bi,h.cz,v5,h.pay.pole.1,h.oddLimit,un,ue,yn,ezr,erz,m,v1,v7,v4];linarith only[ζ,s,h.q.hi,h.bi,v5,h.pay.pole.1,h.oddLimit,un,ue,yn,ezr,erz,m,v1,v7,v4,v8]
  ·have fee73:=ukU (by decide) m mix
   try simp only[ubq,auxSpec] at fee73
   rcases h.noGPay with n|⟨n,u7⟩|n;linarith only[u2,t,y,h.b0,h.so,az,hz.hw,m,n];rcases h.cash67 with l|⟨l,u1⟩;exact f0 Yj 0 n l;rcases fee73 with ⟨d,j⟩|⟨d,j,u6⟩;linarith only[ζ,s,x,o,u2,t,y,v3,h.bi,h.cz,u9,av,ezr,erz,m,u1,j];linarith only[ζ,s,x,o,u2,t,y,v3,h.bi,u9,av,ezr,erz,m,u1,j,u6];rcases h.ucJ with ⟨l,u1⟩|⟨l,u1⟩|⟨l,u1,u4,u0⟩|⟨l,u1,u4,u0⟩|⟨l,u1,u4,u0⟩|⟨l,u1,u4,u0⟩|⟨l,u1,u4,u0⟩;rcases h.cash67 with d|⟨d,j⟩;exact f0 Yj 0 l d;rcases fee73 with ⟨u3,u8⟩|⟨u3,u8,v9⟩;linarith only[ζ,s,x,o,u2,t,y,h.bi,h.cz,um,ezr,erz,az,m,n,j,u8];linarith only[ζ,s,x,o,u2,t,y,h.bi,um,ezr,erz,az,m,n,j,u8,v9];rcases fee73 with ⟨d,j⟩|⟨d,j,u6⟩;linarith only[ζ,s,x,o,t,y,h.bi,h.cz,u5,ut,ez,ezr,m,n,l,u1,j];linarith only[ζ,s,x,o,t,y,h.bi,u5,ut,ez,ezr,m,n,l,u1,j,u6];rcases fee73 with ⟨d,j⟩|⟨d,j,u6⟩;rcases h.ucM with u3|u3|u3|u3|⟨u3,u8⟩|u3|u3|u3;exact f0 Yj 1 l u3;exact FQ.f3 Y1c 0 u1 u3;linarith only[ζ,s,x,o,u2,t,y,v3,h.bi,h.cz,ut,erz,m,l,u0,j,u3];obtain v6|v6:=step53 p 351;obtain v0|v0:=h.byR74 21;linarith only[u2,t,y,u5,hz.hw,m,u3,v6,v0];linarith only[ζ,s,x,o,u2,t,h.bi,h.cz,u9,ut,ez,erz,az,m,l,j,v0];obtain v0|v0:=h.byR74 21;linarith only[ζ,s,x,o,u2,t,h.bi,h.cz,u5,ut,ez,erz,m,l,j,u3,v0];linarith only[ζ,s,x,o,u2,y,h.bi,h.cz,u9,ut,erz,az,m,l,j,v6,v0];linarith only[ζ,s,x,o,u2,t,y,v3,h.bi,h.cz,u5,ut,m,l,j,u3,u8];linarith only[ζ,s,x,o,u2,t,y,h.bi,h.cz,ut,erz,az,m,l,u4,j,u3];linarith only[ζ,s,x,o,u2,t,y,v3,h.bi,h.cz,u5,ut,erz,m,l,j,u3];linarith only[ζ,s,x,o,u2,t,y,v3,h.bi,h.cz,u5,ut,erz,m,l,j,u3];linarith only[ζ,s,x,o,u2,t,y,h.bi,u9,ut,erz,m,n,l,u0,j,u6];rcases fee73 with ⟨d,j⟩|⟨d,j,u6⟩;linarith only[ζ,s,x,o,t,y,h.bi,h.cz,u5,re,ut,ez,m,n,l,u0,j];linarith only[ζ,s,x,o,t,y,h.bi,u5,re,ut,ez,m,n,l,u0,j,u6];rcases fee73 with ⟨d,j⟩|⟨d,j,u6⟩;linarith only[ζ,s,x,o,t,y,h.bi,h.cz,ut,ez,erz,az,m,l,u4,u0,j];linarith only[ζ,s,x,o,t,y,h.bi,ut,ez,erz,az,m,l,u4,u0,j,u6];rcases fee73 with ⟨d,j⟩|⟨d,j,u6⟩;linarith only[ζ,s,x,o,t,y,h.bi,h.cz,u5,ut,ez,ezr,m,n,l,u0,j];linarith only[ζ,s,x,o,t,y,h.bi,u5,ut,ez,ezr,m,n,l,u0,j,u6];rcases fee73 with ⟨d,j⟩|⟨d,j,u6⟩;linarith only[ζ,s,x,o,t,y,h.bi,h.cz,u5,ut,ez,ezr,m,n,l,u0,j];linarith only[ζ,s,x,o,t,y,h.bi,u5,ut,ez,ezr,m,n,l,u0,j,u6]
  ·have fee73:=uih (by decide) m mix
   try simp only[ubq,auxSpec] at fee73
   rcases h.noGPay with n|⟨n,u7⟩|n
   ·linarith only[u2,t,y,h.b0,h.so,az,hz.hw,m,n]
   ·rcases h.cash67 with l|⟨l,u1⟩
    ·exact f0 Yj 0 n l
    ·rcases fee73 with ⟨d,j⟩
     ·linarith only[ζ,s,x,o,u2,t,y,v3,h.bi,h.cz,u9,av,ezr,erz,m,u1,j]
   ·rcases h.ucJ with ⟨l,u1⟩|⟨l,u1⟩|⟨l,u1,u4,u0⟩|⟨l,u1,u4,u0⟩|⟨l,u1,u4,u0⟩|⟨l,u1,u4,u0⟩|⟨l,u1,u4,u0⟩
    ·rcases h.cash67 with d|⟨d,j⟩
     ·exact f0 Yj 0 l d
     ·rcases fee73 with ⟨u3,u8⟩
      ·linarith only[ζ,s,x,o,u2,t,y,h.bi,h.cz,um,ezr,erz,az,m,n,j,u8]
    ·rcases fee73 with ⟨d,j⟩
     ·linarith only[ζ,s,x,o,t,y,h.bi,h.cz,u5,ut,ez,ezr,m,n,l,u1,j]
    ·rcases fee73 with ⟨d,j⟩
     ·linarith only[ζ,s,x,o,u2,t,y,h.bi,h.cz,u9,ut,erz,m,n,l,u0,j]
    ·rcases fee73 with ⟨d,j⟩
     ·linarith only[ζ,s,x,o,t,y,h.bi,h.cz,u5,re,ut,ez,m,n,l,u0,j]
    ·rcases fee73 with ⟨d,j⟩
     ·linarith only[ζ,s,x,o,t,y,h.bi,h.cz,ut,ez,erz,az,m,l,u4,u0,j]
    ·rcases fee73 with ⟨d,j⟩
     ·linarith only[ζ,s,x,o,t,y,h.bi,h.cz,u5,ut,ez,ezr,m,n,l,u0,j]
    ·rcases fee73 with ⟨d,j⟩
     ·linarith only[ζ,s,x,o,t,y,h.bi,h.cz,u5,ut,ez,ezr,m,n,l,u0,j]
  ·have fee73:=uiS (by decide) m mix
   try simp only[ubq,auxSpec] at fee73
   rcases h.noGPay with n|⟨n,u7⟩|n
   ·linarith only[u2,t,y,h.b0,h.so,az,hz.hw,m,n]
   ·rcases h.cash67 with l|⟨l,u1⟩
    ·exact f0 Yj 0 n l
    ·rcases fee73 with ⟨d,j⟩
     ·linarith only[ζ,s,x,o,u2,t,y,h.q.ha,h.bi,h.cz,u9,av,ezr,erz,m,u1,j]
   ·rcases h.ucJ with ⟨l,u1⟩|⟨l,u1⟩|⟨l,u1,u4,u0⟩|⟨l,u1,u4,u0⟩|⟨l,u1,u4,u0⟩|⟨l,u1,u4,u0⟩|⟨l,u1,u4,u0⟩
    ·rcases h.cash67 with d|⟨d,j⟩
     ·exact f0 Yj 0 l d
     ·rcases fee73 with ⟨u3,u8⟩
      ·linarith only[ζ,s,x,o,u2,t,y,h.bi,h.cz,um,ezr,erz,az,m,n,j,u8]
    ·rcases fee73 with ⟨d,j⟩
     ·linarith only[ζ,s,x,o,t,y,h.bi,h.cz,u5,ut,ez,ezr,m,n,l,u1,j]
    ·rcases fee73 with ⟨d,j⟩
     ·linarith only[ζ,s,x,o,u2,t,y,h.bi,h.cz,u9,ut,erz,m,n,l,u0,j]
    ·rcases fee73 with ⟨d,j⟩
     ·linarith only[ζ,s,x,o,t,y,h.bi,h.cz,u5,re,ut,ez,m,n,l,u0,j]
    ·rcases fee73 with ⟨d,j⟩
     ·linarith only[ζ,s,x,o,t,y,h.bi,h.cz,ut,ez,erz,az,m,l,u4,u0,j]
    ·rcases fee73 with ⟨d,j⟩
     ·linarith only[ζ,s,x,o,t,y,h.bi,h.cz,u5,ut,ez,ezr,m,n,l,u0,j]
    ·rcases fee73 with ⟨d,j⟩
     ·linarith only[ζ,s,x,o,t,y,h.bi,h.cz,u5,ut,ez,ezr,m,n,l,u0,j]
  ·have fee73:=ums (by decide) m mix
   try simp only[ubq,auxSpec] at fee73
   rcases fee73 with ⟨n,u7,v2⟩|⟨n,u7,v2⟩|⟨n,u7⟩;linarith only[ζ,s,x,h.q.he.2,h.q.hi,h.bi,h.cz,v5,ut,uv,uk,ez,kwz,m,u7,v2];linarith only[ζ,s,x,o,h.q.he.2,h.q.hi,h.bi,v5,ut,uv,uk,ez,kwz,m,u7,v2];linarith only[ζ,s,x,o,h.q.he.2,h.q.hi,h.bi,h.cz,v5,ut,uv,uk,ez,kwz,n,u7]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t:=h.q.hL
  have y:=h.q.hX
  have o:=h.pay.pos
  have u0:=h.pay.pole.1
  have u1:=h.q.hv.2
  have u6:=h.q.hi
  have u7:=h.q.he.1
  have v1:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨j,u5⟩|⟨j,u5⟩|⟨j,u5,v0⟩|⟨j,u5,v0⟩|⟨j,u5⟩
  ·have fee73:=uib.low mix j
   rcases hf with l|l
   ·rcases fee73 with ⟨m,d⟩
    ·linarith only[ζ,t,y,u1,h.bi,h.so,h.cz,o,u0,ut,uv,cm,hg,ie,j,l,d]
   ·rcases fee73 with ⟨m,d⟩
    ·linarith only[ζ,t,y,u7,u6,h.bi,h.so,h.cz,o,u0,un,av,cm,hg,ie,j,l,d]
  ·have fee73:=uib.one mix j (by decide)
   rcases hf with l|l
   ·rcases h.far1 hg more j with m|m
    ·rcases fee73 with ⟨n,s,u8⟩
     ·linarith only[ζ,t,u1,h.bi,h.so,h.cz,o,u0,ut,uv,cm,hg,ie,j,l,m,u8]
    ·rcases h.bucket hg with n|⟨n,s⟩|⟨n,s⟩|⟨n,s⟩
     ·exact f0 Yj 2 m n
     ·rcases fee73 with ⟨u2,u3,x⟩
      ·linarith only[ζ,t,y,u1,h.bi,h.so,h.cz,o,u0,ut,uv,ie,j,l,m,s,x]
     ·rcases fee73 with ⟨u2,u3,x⟩
      ·linarith only[ζ,t,y,u1,h.bi,h.so,h.cz,o,u0,ut,uv,ie,j,l,n,s,x]
     ·rcases fee73 with ⟨u2,u3,x⟩
      ·linarith only[ζ,t,y,u1,h.bi,h.so,h.cz,o,u0,ut,uv,ie,j,l,n,s,x]
   ·rcases h.far1 hg more j with m|m
    ·rcases fee73 with ⟨n,s,u8⟩
     ·linarith only[ζ,t,u7,u6,h.bi,h.so,h.cz,o,u0,un,av,cm,hg,ie,j,l,m,u8]
    ·rcases h.bucket hg with n|⟨n,s⟩|⟨n,s⟩|⟨n,s⟩
     ·exact f0 Yj 2 m n
     ·rcases fee73 with ⟨u2,u3,x⟩
      ·linarith only[ζ,t,y,u7,u6,h.bi,h.so,h.cz,o,u0,un,av,ie,j,l,m,s,x]
     ·rcases fee73 with ⟨u2,u3,x⟩
      ·linarith only[ζ,t,y,u7,u6,h.bi,h.so,h.cz,o,u0,un,av,ie,j,l,n,s,x]
     ·rcases fee73 with ⟨u2,u3,x⟩
      ·linarith only[ζ,t,y,u7,u6,h.bi,h.so,h.cz,o,u0,un,av,ie,j,l,n,s,x]
  ·have fee73:=uib.middle mix j (by decide) hp
   rcases id hp with l|⟨l,u4⟩|l;exact FQ.f3 Y1c 1 j l;rcases fee73 with ⟨m,d,u9⟩|⟨m,d⟩;linarith only[ζ,y,u6,h.bi,h.cz,o,ut,uv,cm,hg,ie,ef,gr,her,l,u4,u9];exact FQ.f3 Y1c 2 l m;rcases fee73 with ⟨m,d,u9⟩|⟨m,d⟩;exact FQ.f3 Y1c 3 l m;linarith only[ζ,t,y,h.q.hv.1,u1,h.bi,h.cz,v1,um,ut,av,cm,ie,gr,her,hw,l,d]
  ·have fee73:=uib.high mix j (by decide) (by decide)
   rcases fee73 with ⟨l,u4⟩
   ·linarith only[ζ,t,y,h.q.hv.1,u1,h.bi,h.cz,v1,um,ut,av,cm,ie,gr,her,hw,j,u4]
  ·have fee73:=uib.high mix j (by decide) (by decide)
   rcases fee73 with ⟨l,u4⟩
   ·linarith only[ζ,t,y,h.q.hv.1,u1,h.bi,h.cz,v1,um,ut,av,cm,ie,gr,her,hw,j,u4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.pay.pos
  have d:=h.q.hc
  have u0:=h.q.he.1
  have u2:=h.q.hi
  have u5:=h.pay.pole.1
  have u8:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=unO (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[ubq,auxSpec,Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with j|j
    ·have m:=j
     obtain ⟨l,n⟩:=mixCell
     linarith only[ζ,d,u0,h.q.hv.1,h.bi,h.cz,s,u5,un,av,hg,ie,hk,hs,hL,hX,j,l,n]
    ·rcases uca nuq with m|⟨m,o⟩
     ·have l:=j
      obtain ⟨x,u1⟩:=mixCell
      linarith only[ζ,d,u2,u8,h.bi,h.cz,s,ut,uv,hg,ie,hk,hs,hL,hX,j,x,u1]
     ·have l:=j
      obtain ⟨x,u1⟩:=mixCell
      linarith only[hg,o,x]
   ·rcases nu with j|j
    ·have m:=j
     obtain ⟨l,n,u3,u6⟩:=mixCell
     linarith only[ζ,d,u0,h.q.hv.1,h.bi,h.cz,s,u5,un,av,hg,ie,hk,hs,wax1,wax2,j,l,u6]
    ·rcases uca nuq with m|⟨m,o⟩
     ·have l:=j
      obtain ⟨x,u1,u7,u4⟩:=mixCell
      linarith only[ζ,d,u2,u8,h.bi,h.cz,s,ut,uv,hg,ie,hk,hs,wax1,wax2,j,x,u4]
     ·have l:=j
      obtain ⟨x,u1,u7,u4⟩:=mixCell
      linarith only[hg,o,x]
   ·rcases nu with j|j
    ·have m:=j
     obtain ⟨l,n,u3,u6⟩:=mixCell
     linarith only[ζ,d,u0,h.q.hv.1,h.bi,h.cz,s,u5,un,av,hg,ie,hk,hs,wax1,wax2,j,l,u6]
    ·rcases uca nuq with m|⟨m,o⟩
     ·have l:=j
      obtain ⟨x,u1,u7,u4⟩:=mixCell
      linarith only[ζ,d,u2,u8,h.bi,h.cz,s,ut,uv,ie,hk,hs,g0x0,wax1,wax2,j,m,u4]
     ·have l:=j
      obtain ⟨x,u1,u7,u4⟩:=mixCell
      linarith only[hg,o,x]
   ·rcases nu with j|j
    ·have m:=j
     obtain ⟨l,n,u3⟩:=mixCell
     linarith only[ζ,d,u0,h.q.hr,h.bi,h.cz,s,u5,un,av,hg,ie,hk,hs,rv,lmu,xmu,j,u3]
    ·have m:=j
     obtain ⟨l,n,u3⟩:=mixCell
     linarith only[ζ,d,u0,u2,h.bi,h.cz,s,ut,ur,ie,hk,hs,rv,g0x0,wax0,wax1,u3]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by clear ζ;omega)
   simp only[ubq,auxSpec] at y2
   have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain j|j:=nu2;linarith only[ζ,u0,h.q.ha,h.bi,h.cz,s,u5,un,av,cm,ie,hk,hs,hX,lmu2,xmu2,g0x0,y2,j];rcases uca nuq2 with m|⟨m,o⟩;linarith only[ζ,u2,u8,h.bi,h.cz,s,ut,uv,cm,ie,hk,hs,lmu2,xmu2,g0x0,y2,j,m];rcases h.bucket hg with l|⟨l,n⟩|⟨l,n⟩|⟨l,n⟩;exact f0 Yj 2 g0x0 l;linarith only[ζ,u0,u2,h.bi,h.cz,s,ut,ur,ie,hk,hs,rv,xmu2,g0x0,y2,m,o,n];linarith only[ζ,u0,u2,h.bi,h.cz,s,ut,ur,ie,hk,hs,rv,xmu2,y2,m,o,l,n];linarith only[ζ,u2,h.bi,h.cz,s,u5,un,ur,cm,ie,hk,hs,rv,xmu2,y2,m,o,n]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have l:=h.q.hc
  have m:=h.q.hX
  have x:=h.q.hv.1
  have u9:=h.pay.floor
  have v0:=h.q.hv.2
  have v4:=h.q.hL
  have v5:=h.q.he.2
  have v7:=h.q.hi
  have y0:=high.w2
  have y1:=high.w5
  have y3:=h.pay.pos
  have y4:=h.pay.pole.1
  have y5:=h.q.he.1
  have y6:=h.q.ha
  have w0:=h.q.hp
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun ζ=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have both73:=unV (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[ubq,auxSpec,Mode53.spec,ubL,ubM] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·linarith only[x,v0,y6,h.b0,h.so,hg,hw,j,wax0]
   ·linarith only[x,v0,y6,h.b0,h.so,hg,hw,j,wax0]
   ·rcases fee73 with ⟨n,t,u5⟩
    ·linarith only[ζ,l,m,x,h.so,h.cz,y3,y4,ut,av,hg,ie,la,hw,j,wax0,wax1,u5]
   ·rcases fee73 with ⟨n,t⟩
    ·linarith only[ζ,l,v4,m,y5,v7,h.bi,h.so,h.cz,y3,y4,un,av,hg,ie,j,wax0,t]
   ·rcases fee73 with ⟨n,t,u5,u1⟩
    ·linarith only[ζ,l,y5,v7,h.bi,h.so,h.cz,y3,y4,un,av,hg,ie,j,wax0,wax1,wax2,u1]
   ·rcases fee73 with ⟨n,t,u5⟩
    ·obtain u4|u4:=ubS w0 (by decide) 89;linarith only[ζ,l,v4,x,h.bi,h.cz,y3,y4,un,av,hg,ie,la,j,wax0,wax1,u5,u4];rcases h.uCases with u6|⟨u6,v9,u7,w9,k0⟩;linarith only[ζ,l,v4,y5,v7,h.bi,h.so,h.cz,y3,y4,ie,g0x0,wax0,wax1,u5,u4,u6];linarith only[ζ,l,v4,y5,h.bi,h.so,h.cz,y3,um,uv,hg,ie,j,wax0,wax1,u5,v9,u7]
   ·rcases h.ubv high with ⟨n,t⟩|⟨n,t,u5,u1⟩|⟨n,t,u5,u1⟩|⟨n,t,u5,u1,y8⟩|⟨n,t,u5,u1,y8⟩
    ·rcases h.cash67 with u4|⟨u4,s⟩
     ·exact f0 Yj 0 n u4
     ·rcases fee73 with ⟨u6,v9,u7,_⟩
      ·obtain v1|v1:=ubS w0 (by decide) 84
       ·linarith only[v5,x,v0,y6,hg,lm,v1]
       ·rcases h.uCases with u2|⟨u2,w7,w1,k1,k2⟩
        ·obtain u3|u3:=h.byT74 87;obtain d|d:=step53 w 341;linarith only[ζ,l,m,v7,y6,h.bi,h.cz,un,av,hg,ie,j,wax0,wax1,s,u7,u3,d];obtain o|o:=step53 e 0;obtain u0|u0:=step53 T 341;obtain u8|u8:=ubS w0 (by decide) 85;linarith only[x,y6,ie,lm,j,d,o,u8];linarith only[ζ,l,m,y5,x,h.bi,h.cz,u9,ie,lm,j,g0x0,wax0,wax1,s,u7,u2,u8];obtain u8|u8:=h.byT74 85;linarith only[u2,u0,u8];linarith only[ζ,l,m,x,h.bi,h.cz,u9,ie,lm,j,g0x0,wax0,wax1,u7,u2,d,o,u8];linarith only[ζ,l,m,v0,h.bi,h.cz,lm,j,y0,y1,g0x0,wax0,wax1,s,u7,u2,u3,o];obtain d|d:=step53 a 0;obtain o|o:=step53 w 341;linarith only[ζ,l,m,y6,h.bi,h.cz,u9,un,av,hg,ie,j,wax0,wax1,s,u7,u3,o];linarith only[x,ie,lm,j,g0x0,v1,d,o];obtain o|o:=h.byT74 88;obtain u0|u0:=step53 e 0;linarith only[ζ,l,m,x,h.bi,h.cz,u9,ie,lm,j,g0x0,wax0,wax1,u7,u2,u3,d,u0];rcases h.vCases with u8|⟨u8,k3,k4,k5,w3,k6⟩;obtain v8|v8:=step53 p 283;obtain v2|v2:=step53 a 1;exact FQ.f10 Y1m 0 un lm j g0x0 wax0 s v1 o u0 v8 v2;obtain v6|v6:=ubS (ubj a) (by decide) 0;linarith only[ay,v2,v6];obtain w4|w4:=step53 k 212;linarith only[x,v0,ie,lm,j,g0x0,wax0,w4];linarith only[ζ,l,m,h.bi,h.cz,u9,j,g0x0,wax0,wax1,s,u7,u2,u3,u0,u8,v2,w4];obtain v2|v2:=step53 k 212;linarith only[x,v0,ie,lm,j,g0x0,wax0,v2];linarith only[ζ,l,m,h.bi,h.cz,lm,j,g0x0,wax0,wax1,s,u7,u2,d,o,u0,u8,v2];linarith only[un,u3,w3];obtain u0|u0:=step53 k 212;linarith only[x,v0,ie,lm,j,g0x0,wax0,u0];rcases h.vCases with u8|⟨u8,k3,k4,k5,w3,k6⟩;obtain v8|v8:=step53 p 277;obtain v2|v2:=step53 T 356;obtain v6|v6:=step53 a 1;linarith only[x,u9,un,ie,j,g0x0,wax0,s,u0,v8,v2,v6];linarith only[ζ,l,m,h.bi,h.cz,u9,ie,j,g0x0,wax0,wax1,s,u7,u2,o,u0,u8,v6];obtain v6|v6:=h.byT74 89;linarith only[u2,v2,v6];linarith only[ζ,l,m,x,v0,h.bi,h.cz,u9,ie,g0x0,wax0,wax1,u7,v1,u2,d,u0,v6];obtain v2|v2:=step53 e 0;linarith only[ζ,l,m,x,h.bi,h.cz,u9,ie,lm,j,g0x0,wax0,wax1,u7,u2,d,o,v2];obtain v6|v6:=step53 b 0;linarith only[ζ,l,m,h.cz,u9,g0x0,wax0,wax1,s,u7,v1,u2,d,o,u0,u8,v2,v6];linarith only[ζ,l,m,h.bi,h.cz,g0x0,wax0,wax1,s,u7,v1,u2,d,u0,u8,v8,v2,v6];linarith only[un,o,w3]
        ·obtain u3|u3:=ubS w0 (by decide) 85;linarith only[v5,x,v0,hg,lm,w1,u3];obtain d|d:=h.byT74 85;obtain o|o:=step53 p 305;obtain u0|u0:=step53 k 213;linarith only[x,ie,lm,j,y1,g0x0,wax0,s,u2,d,o,u0];linarith only[ζ,l,m,y5,v7,h.bi,h.cz,uv,j,g0x0,wax0,wax1,s,u7,u2,d,o,u0];obtain u0|u0:=step53 k 213;linarith only[ζ,l,m,x,h.bi,h.cz,um,ie,j,y1,g0x0,wax0,wax1,s,u7,u3,d,u0];linarith only[ζ,l,m,y5,v7,h.bi,h.cz,uv,j,g0x0,wax0,wax1,s,u7,u2,w1,d,u0];obtain o|o:=step53 a 3;obtain u0|u0:=step53 k 213;linarith only[x,ie,lm,j,g0x0,wax0,u3,o,u0];linarith only[ζ,l,m,y5,v7,h.bi,h.cz,u9,uv,j,g0x0,wax0,wax1,s,u7,u2,w1,u0];obtain u0|u0:=ubS (ubj a) (by decide) 1;linarith only[ay,o,u0];obtain u8|u8:=step53 r 172;linarith only[x,hg,ie,lm,u3,o,u8];obtain v8|v8:=h.byT74 88;linarith only[ζ,l,m,x,h.bi,h.cz,u9,um,ie,j,y1,g0x0,wax0,wax1,s,u7,u8,v8];linarith only[ζ,l,m,x,v0,h.bi,h.cz,u9,um,ie,j,y1,g0x0,wax0,wax1,u7,u8,v8]
    ·rcases fee73 with ⟨u4,s,v3,_⟩
     ·obtain u6|u6:=ubS w0 (by decide) 84;linarith only[v5,x,v0,y6,hg,lm,u6];obtain v1|v1:=step53 p 798;linarith only[ζ,l,m,x,v0,h.bi,h.cz,ut,ie,j,g0x0,wax0,wax1,n,u5,u1,v3,v1];rcases h.vCases with u2|⟨u2,w7,w1,k1,k2,k7⟩;obtain u3|u3:=step53 a 0;linarith only[ζ,l,m,x,h.bi,h.cz,ut,ie,lm,j,g0x0,wax0,wax1,n,u1,v3,u6,u3];obtain d|d:=step53 e 0;linarith only[ζ,l,m,h.bi,h.cz,ut,ie,j,g0x0,wax0,wax1,n,t,u1,v3,u2,u3,d];linarith only[ζ,l,m,h.bi,h.cz,ut,j,g0x0,wax0,wax1,n,u5,v3,u6,v1,u2,u3,d];linarith only[ζ,l,m,v0,h.bi,h.cz,y4,ie,j,y0,g0x0,wax0,wax1,u1,v3,u2,w7,k7]
    ·rcases fee73 with ⟨u4,s,v3,_⟩
     ·rcases h.vCases with u6|⟨u6,v9,u7,w9,k0,k8⟩;rcases h.ueM high with ⟨v1,w6⟩|v1|⟨v1,w6,w8,y9⟩|⟨v1,w6,w8,y9⟩;exact f0 Yj 1 n v1;linarith only[ζ,l,m,v5,h.bi,h.cz,ut,lm,j,g0x0,wax0,wax1,n,t,u1,v3,u6,v1];linarith only[ζ,l,m,v5,h.bi,h.cz,ut,j,g0x0,wax0,wax1,n,t,v3,u6,w6,w8,y9];obtain u2|u2:=ubS w0 (by decide) 104;obtain u3|u3:=step53 k 220;obtain d|d:=step53 b 0;obtain o|o:=step53 i 0;linarith only[ζ,l,m,h.cz,ut,j,y1,g0x0,wax0,wax1,n,t,v3,u6,y9,u3,d,o];exact FQ.f3 Y1c 4 v5 t u6 o;exact FQ.f4 Y1i 0 v5 h.bi t u6 d;obtain d|d:=step53 p 324;linarith only[ζ,l,m,v5,h.bi,h.cz,ut,hg,j,wax0,wax1,n,v3,u6,y9,u2,u3,d];obtain o|o:=step53 a 68;linarith only[ζ,l,m,v5,v7,h.bi,h.cz,ut,j,g0x0,wax0,wax1,n,v3,u6,y9,u3,o];linarith only[ζ,l,m,h.bi,h.cz,ut,hg,j,y1,wax0,wax1,n,v3,u6,u2,u3,d,o];obtain u3|u3:=step53 b 0;linarith only[ζ,l,m,v5,h.cz,u9,ut,j,y1,g0x0,wax0,wax1,n,t,v3,u6,u2,u3];exact FQ.f4 Y1i 0 v5 h.bi t u6 u3;linarith only[v5,v7,y0,u5,u6,v9]
    ·rcases fee73 with ⟨u4,s,v3,_⟩
     ·linarith only[ζ,l,m,x,v0,h.bi,h.cz,ut,ie,lm,j,g0x0,wax0,wax1,n,t,u1,v3]
    ·rcases fee73 with ⟨u4,s,v3,_⟩
     ·linarith only[ζ,l,m,v5,x,h.bi,h.cz,ut,ie,lm,j,g0x0,wax0,wax1,n,t,u1,v3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨n,t⟩|⟨n,t,u5,u1⟩|⟨n,t,u5,u1⟩|⟨n,t,u5,u1,y8⟩|⟨n,t,u5,u1,y8⟩
     ·rcases h.cash67 with u4|⟨u4,s⟩
      ·exact f0 Yj 0 n u4
      ·rcases fee73 with ⟨u6,v9⟩
       ·linarith only[ζ,l,v4,m,x,v0,h.bi,h.cz,u9,av,ie,lm,j,y0,g0x0,wax0,s,v9]
     ·rcases fee73 with ⟨u4,s⟩
      ·linarith only[ζ,l,v4,m,x,v0,h.bi,h.cz,ut,ie,j,y0,g0x0,wax0,n,u5,u1,s]
     ·rcases fee73 with ⟨u4,s⟩
      ·linarith only[ζ,l,v4,m,v5,h.bi,h.cz,u9,ut,ie,j,y1,g0x0,wax0,n,t,u1,s]
     ·rcases fee73 with ⟨u4,s⟩
      ·linarith only[ζ,l,v4,m,x,v0,h.bi,h.cz,ut,ie,lm,j,g0x0,wax0,n,t,u1,s]
     ·rcases fee73 with ⟨u4,s⟩
      ·linarith only[ζ,l,v4,m,v5,x,h.bi,h.cz,ut,ie,lm,j,g0x0,wax0,n,t,u1,s]
    ·rcases h.ubv high with ⟨n,t⟩|⟨n,t,u5,u1⟩|⟨n,t,u5,u1⟩|⟨n,t,u5,u1,y8⟩|⟨n,t,u5,u1,y8⟩
     ·rcases h.cash67 with u4|⟨u4,s⟩
      ·exact f0 Yj 0 n u4
      ·rcases fee73 with ⟨u6,v9⟩
       ·linarith only[ζ,l,v4,m,x,v0,h.bi,h.cz,u9,av,ie,lm,j,y0,g0x0,ge8,s,v9]
     ·rcases fee73 with ⟨u4,s⟩
      ·linarith only[ζ,l,v4,m,x,v0,h.bi,h.cz,ut,ie,j,y0,g0x0,ge8,n,u5,u1,s]
     ·rcases fee73 with ⟨u4,s⟩
      ·linarith only[ζ,l,v4,m,v5,h.bi,h.cz,u9,ut,ie,j,y1,g0x0,ge8,n,t,u1,s]
     ·rcases fee73 with ⟨u4,s⟩
      ·linarith only[ζ,l,v4,m,x,v0,h.bi,h.cz,ut,ie,lm,j,g0x0,ge8,n,t,u1,s]
     ·rcases fee73 with ⟨u4,s⟩
      ·linarith only[ζ,l,v4,m,v5,x,h.bi,h.cz,ut,ie,lm,j,g0x0,ge8,n,t,u1,s]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear ζ;omega)
   simp only[ubq,auxSpec] at y2
   linarith only[ζ,v4,m,v7,h.bi,h.cz,y3,y4,u9,un,av,ie,lm,j,y0,g0x0,g0x1,y2]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear ζ;omega)
   simp only[ubq,auxSpec] at y2
   linarith only[ζ,v4,m,v7,h.bi,h.cz,y3,y4,u9,un,av,ie,lm,j,y0,g0x0,g0x1,y2]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear ζ;omega)
   simp only[ubq,auxSpec] at y2
   linarith only[ζ,v4,m,v7,h.bi,h.cz,y3,y4,u9,un,av,ie,lm,j,y0,g0x0,g0x1,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay71PriceProofG25663x289
