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
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1 → l0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f3 → f0
open ProximityPrize.SubmissionBinaryLower.LPR



section ProofsLocalPay72PriceProofG25663x236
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
theorem uCg9:MixRules62 .psi 256 ⟨30000003000,30000003000,-29999997000,5415308308,19436078311,-24851370619,-4303867928,0,566291066,5000,581792947,2285275428,-10465281951,100,1055723594,0,23712042⟩ 1004830867:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hc
  have x:=h.q.hL
  have y:=h.q.hv.1
  have d:=h.q.he.1
  have u0:=h.q.hr
  have u1:=h.limit
  have u4:=h.q.hi
  have u8:=h.pay.pole.1
  have u9:=h.q.hv.2
  have v0:=hz.hw
  have v4:=h.q.he.2
  have v9:=h.pay.pos
  have y2:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨l,n,y5,y1⟩|⟨l,n⟩|⟨l,n⟩|⟨l,n⟩|⟨l,n⟩
  ·have fee73:=uo5 (by decide) l mix
   try simp only[ubq,psiSpec] at fee73
   rcases fee73 with ⟨u6,v6,v7,v8⟩|⟨u6,v6,v7,v8,y3⟩;linarith only[ζ,s,u4,h.cz,v9,u8,un,ue,ezr,erz,kwz,l,n,y1,v8];linarith only[ζ,s,u4,v9,u8,un,ue,ezr,erz,kwz,l,n,y1,v8,y3]
  ·have fee73:=ukU (by decide) l mix
   try simp only[ubq,psiSpec] at fee73
   rcases h.noGPay with u6|⟨u6,v6⟩|u6
   ·linarith only[d,y,u9,h.b0,h.so,az,v0,l,u6]
   ·rcases h.cash67 with m|⟨m,u2⟩;exact l0 Yj 0 u6 m;rcases fee73 with ⟨u5,j⟩|⟨u5,j,v2⟩;linarith only[ζ,s,x,d,u4,y,u0,h.cz,y2,av,ur,erz,l,n,u2,j];linarith only[ζ,s,x,d,u4,y,u0,y2,av,ur,erz,l,n,u2,j,v2]
   ·rcases h.ucJ with ⟨m,u2⟩|⟨m,u2⟩|⟨m,u2,v1,u3⟩|⟨m,u2,v1,u3⟩|⟨m,u2,v1,u3⟩|⟨m,u2,v1,u3⟩|⟨m,u2,v1,u3⟩
    ·rcases h.cash67 with u5|⟨u5,j⟩;exact l0 Yj 0 m u5;rcases fee73 with ⟨o,v3⟩|⟨o,v3,y4⟩;linarith only[ζ,s,x,d,u4,y,u0,h.cz,av,ur,erz,l,n,u6,j,v3];linarith only[ζ,s,x,d,u4,y,u0,av,ur,erz,l,n,u6,j,v3,y4]
    ·rcases fee73 with ⟨u5,j⟩|⟨u5,j,v2⟩;linarith only[ζ,s,x,v4,u4,h.cz,u1,u8,un,ez,ezr,l,n,u6,u2,j];linarith only[ζ,s,x,v4,u4,u1,u8,un,ez,ezr,l,n,u6,u2,j,v2]
    ·rcases fee73 with ⟨u5,j⟩|⟨u5,j,v2⟩;rcases h.ucM with o|o|o|o|⟨o,v3⟩|o|o|o;exact l0 Yj 1 m o;exact f0 Y1c 0 u2 o;linarith only[ζ,s,x,d,u4,y,u0,h.cz,ut,erz,l,n,m,u3,j,o];linarith only[ζ,s,x,d,y,u0,h.cz,u1,ut,ez,erz,l,n,m,j,o];linarith only[ζ,s,x,d,y,h.cz,u1,u8,un,ezr,erz,l,n,j,o,v3];linarith only[ζ,s,x,d,u9,u0,h.cz,ut,erz,v0,l,n,m,v1,j,o];linarith only[ζ,s,x,d,y,u9,h.cz,u1,u8,un,ezr,erz,l,n,j,o];linarith only[ζ,s,x,d,y,u9,u0,h.cz,u1,ut,erz,l,n,m,j,o];linarith only[ζ,s,x,d,y,u9,u1,ut,ezr,erz,l,n,m,u3,j,v2]
    ·rcases fee73 with ⟨u5,j⟩|⟨u5,j,v2⟩;rcases h.zero66 with o|o|o|o;exact l0 Yj 1 m o;exact f0 Y1c 0 u2 o;rcases h.zero67 with t|t|t|⟨t,v5⟩|t|t|t;exact l0 Yj 1 m t;exact f0 Y1c 0 u2 t;rcases h.ucM with u7|u7|u7|u7|⟨u7,y0⟩|u7|u7|u7;exact l0 Yj 1 m u7;exact f0 Y1c 0 u2 u7;linarith only[ζ,s,x,d,u4,u0,h.cz,ut,erz,v0,l,n,m,j,t,u7];linarith only[ζ,s,x,d,u9,u0,h.cz,u1,ut,erz,v0,l,n,m,j,u7];linarith only[ζ,s,x,u0,h.cz,u1,ut,ezr,erz,l,n,m,j,o,u7,y0];linarith only[ζ,s,x,d,y,u0,h.cz,ut,erz,l,n,m,v1,u3,j,u7];linarith only[ζ,s,x,d,y,u9,u0,h.cz,u1,ut,erz,l,n,m,j,u7];linarith only[ζ,s,x,d,y,u9,u0,h.cz,u1,ut,erz,l,n,m,j,u7];rcases h.ucM with u7|u7|u7|u7|⟨u7,y0⟩|u7|u7|u7;exact l0 Yj 1 m u7;exact f0 Y1c 0 u2 u7;linarith only[ζ,s,x,u4,y,u0,h.cz,ut,erz,l,n,m,j,o,v5,u7];linarith only[ζ,s,x,d,u9,u0,h.cz,u1,ut,erz,v0,l,n,m,j,u7];linarith only[ζ,s,x,u9,u0,h.cz,u1,ut,erz,l,n,m,j,o,u7,y0];linarith only[ζ,s,x,d,y,u0,h.cz,ut,erz,l,n,m,v1,u3,j,u7];linarith only[ζ,s,x,d,y,u9,u0,h.cz,u1,ut,erz,l,n,m,j,u7];linarith only[ζ,s,x,d,y,u9,u0,h.cz,u1,ut,erz,l,n,m,j,u7];linarith only[ζ,s,x,u4,y,u0,h.cz,ut,erz,l,n,m,u3,j,o,t];linarith only[ζ,s,x,d,y,u9,u0,h.cz,u1,ut,erz,l,n,m,j,t];linarith only[ζ,s,x,d,y,u9,u0,h.cz,u1,ut,erz,l,n,m,j,t];rcases h.zero67 with t|t|t|⟨t,v5⟩|t|t|t;exact l0 Yj 1 m t;exact f0 Y1c 0 u2 t;linarith only[ζ,s,x,d,u4,h.cz,ut,ezr,erz,v0,l,n,m,j,o,t];linarith only[ζ,s,x,d,u4,y,h.cz,u8,un,ezr,erz,l,n,j,o,v5];linarith only[ζ,s,x,u4,y,h.cz,u8,un,ezr,erz,v0,l,n,u3,j,t];linarith only[ζ,s,x,d,u4,y,h.cz,u8,un,ezr,erz,l,n,j,o,t];linarith only[ζ,s,x,d,u4,y,u0,h.cz,ut,erz,l,n,m,j,o,t];linarith only[ζ,s,x,v4,u4,y,u1,u8,un,ezr,erz,l,n,u3,j,v2]
    ·rcases fee73 with ⟨u5,j⟩|⟨u5,j,v2⟩;linarith only[ζ,s,x,y,u0,h.cz,re,ut,ez,erz,l,n,m,v1,u3,j];linarith only[ζ,s,x,y,u0,re,ut,ez,erz,l,n,m,v1,u3,j,v2]
    ·rcases fee73 with ⟨u5,j⟩|⟨u5,j,v2⟩;rcases h.zero67 with o|o|o|⟨o,v3⟩|o|o|o;exact l0 Yj 1 m o;exact f0 Y1c 0 u2 o;rcases h.ucM with t|t|t|t|⟨t,v5⟩|t|t|t;exact l0 Yj 1 m t;exact f0 Y1c 0 u2 t;linarith only[ζ,s,x,d,u4,y,u0,h.cz,ut,erz,l,n,m,j,o,t];linarith only[ζ,s,x,d,y,u0,h.cz,u1,ut,ez,erz,l,n,m,j,t];linarith only[ζ,s,x,y,h.cz,u1,u8,un,ez,ezr,erz,v0,l,n,j,v5];linarith only[ζ,s,x,d,u4,h.cz,u8,un,ezr,erz,v0,l,n,u3,j,t];linarith only[ζ,s,x,d,h.cz,u1,u8,un,ez,ezr,erz,v0,l,n,j,t];linarith only[ζ,s,x,d,h.cz,u1,u8,un,ez,ezr,erz,v0,l,n,j,t];rcases h.ucM with t|t|t|t|⟨t,v5⟩|t|t|t;exact l0 Yj 1 m t;exact f0 Y1c 0 u2 t;linarith only[ζ,s,x,u4,y,u0,h.cz,ut,ue,erz,l,n,m,j,v3,t];linarith only[ζ,s,x,d,h.cz,u1,ut,ez,ezr,erz,v0,l,n,m,j,t];linarith only[ζ,s,x,y,u0,h.cz,u1,ut,ez,erz,l,n,m,j,t,v5];linarith only[ζ,s,x,d,u4,y,u0,h.cz,ut,erz,l,n,m,u3,j,t];linarith only[ζ,s,x,d,y,u0,h.cz,u1,ut,ez,erz,l,n,m,j,t];linarith only[ζ,s,x,d,y,u9,u0,h.cz,u1,ut,erz,l,n,m,j,t];linarith only[ζ,s,x,d,u4,u0,h.cz,ut,erz,v0,l,n,m,u3,j,o];linarith only[ζ,s,x,y,u9,u0,h.cz,u1,ut,erz,v0,l,n,m,j,o];linarith only[ζ,s,x,d,y,u0,h.cz,u1,ut,ez,erz,l,n,m,j,o];linarith only[ζ,s,x,v4,u4,u1,u8,un,ez,ezr,l,n,u6,u3,j,v2]
    ·rcases fee73 with ⟨u5,j⟩|⟨u5,j,v2⟩;rcases h.zero67 with o|o|o|⟨o,v3⟩|o|o|o;exact l0 Yj 1 m o;exact f0 Y1c 0 u2 o;rcases h.ucM with t|t|t|t|⟨t,v5⟩|t|t|t;exact l0 Yj 1 m t;exact f0 Y1c 0 u2 t;linarith only[ζ,s,x,d,u4,y,u0,h.cz,ut,erz,l,n,m,j,o,t];linarith only[ζ,s,x,d,y,u0,h.cz,u1,ut,ez,erz,l,n,m,j,t];linarith only[ζ,s,x,y,h.cz,u1,u8,un,ez,ezr,erz,v0,l,n,j,v5];linarith only[ζ,s,x,d,h.cz,u8,un,ez,ezr,erz,v0,l,n,u3,j,t];linarith only[ζ,s,x,d,h.cz,u1,u8,un,ez,ezr,erz,v0,l,n,j,t];linarith only[ζ,s,x,d,h.cz,u1,u8,un,ez,ezr,erz,v0,l,n,j,t];rcases h.ucM with t|t|t|t|⟨t,v5⟩|t|t|t;exact l0 Yj 1 m t;exact f0 Y1c 0 u2 t;linarith only[ζ,s,x,u4,y,u0,h.cz,ut,ue,erz,l,n,m,j,v3,t];linarith only[ζ,s,x,d,h.cz,u1,ut,ez,ezr,erz,v0,l,n,m,j,t];linarith only[ζ,s,x,y,u9,u0,h.cz,u1,ut,ez,erz,l,n,m,j,v5];linarith only[ζ,s,x,d,y,u9,u0,h.cz,ut,erz,l,n,m,u3,j,t];linarith only[ζ,s,x,y,u9,u0,h.cz,u1,ut,erz,v0,l,n,m,j,t];linarith only[ζ,s,x,d,y,u9,u0,h.cz,u1,ut,erz,l,n,m,j,t];linarith only[ζ,s,x,d,y,u9,u0,h.cz,ut,erz,l,n,m,u3,j,o];linarith only[ζ,s,x,y,u9,u0,h.cz,u1,ut,erz,v0,l,n,m,j,o];linarith only[ζ,s,x,d,y,u9,u0,h.cz,u1,ut,erz,l,n,m,j,o];linarith only[ζ,s,x,v4,u4,u1,u8,un,ez,ezr,l,n,u6,u3,j,v2]
  ·have fee73:=uih (by decide) l mix
   try simp only[ubq,psiSpec] at fee73
   rcases h.noGPay with u6|⟨u6,v6⟩|u6
   ·linarith only[d,y,u9,h.b0,h.so,az,v0,l,u6]
   ·rcases h.cash67 with m|⟨m,u2⟩
    ·exact l0 Yj 0 u6 m
    ·rcases fee73 with ⟨u5,j⟩
     ·linarith only[ζ,s,x,d,u4,y,u0,h.cz,y2,av,ur,erz,l,n,u2,j]
   ·rcases h.ucJ with ⟨m,u2⟩|⟨m,u2⟩|⟨m,u2,v1,u3⟩|⟨m,u2,v1,u3⟩|⟨m,u2,v1,u3⟩|⟨m,u2,v1,u3⟩|⟨m,u2,v1,u3⟩
    ·rcases h.cash67 with u5|⟨u5,j⟩
     ·exact l0 Yj 0 m u5
     ·rcases fee73 with ⟨o,v3⟩
      ·linarith only[ζ,s,x,d,u4,y,u0,h.cz,av,ur,erz,l,n,u6,j,v3]
    ·rcases fee73 with ⟨u5,j⟩
     ·linarith only[ζ,s,x,v4,u4,h.cz,u1,u8,un,ez,ezr,l,n,u6,u2,j]
    ·rcases fee73 with ⟨u5,j⟩
     ·linarith only[ζ,s,x,d,y,u9,h.cz,u1,ut,ezr,erz,l,n,m,u3,j]
    ·rcases fee73 with ⟨u5,j⟩
     ·linarith only[ζ,s,x,v4,u4,y,h.cz,u1,u8,un,ezr,erz,l,n,u3,j]
    ·rcases fee73 with ⟨u5,j⟩
     ·linarith only[ζ,s,x,y,u0,h.cz,re,ut,ez,erz,l,n,m,v1,u3,j]
    ·rcases fee73 with ⟨u5,j⟩
     ·linarith only[ζ,s,x,v4,u4,h.cz,u1,u8,un,ez,ezr,l,n,u6,u3,j]
    ·rcases fee73 with ⟨u5,j⟩
     ·linarith only[ζ,s,x,v4,u4,h.cz,u1,u8,un,ez,ezr,l,n,u6,u3,j]
  ·have fee73:=uiS (by decide) l mix
   try simp only[ubq,psiSpec] at fee73
   rcases h.noGPay with u6|⟨u6,v6⟩|u6
   ·linarith only[d,y,u9,h.b0,h.so,az,v0,l,u6]
   ·rcases h.cash67 with m|⟨m,u2⟩
    ·exact l0 Yj 0 u6 m
    ·rcases fee73 with ⟨u5,j⟩
     ·linarith only[ζ,s,x,d,u4,y,h.q.ha,h.cz,y2,av,ur,erz,l,n,u2,j]
   ·rcases h.ucJ with ⟨m,u2⟩|⟨m,u2⟩|⟨m,u2,v1,u3⟩|⟨m,u2,v1,u3⟩|⟨m,u2,v1,u3⟩|⟨m,u2,v1,u3⟩|⟨m,u2,v1,u3⟩
    ·rcases h.cash67 with u5|⟨u5,j⟩
     ·exact l0 Yj 0 m u5
     ·rcases fee73 with ⟨o,v3⟩
      ·linarith only[ζ,s,x,d,u4,y,u0,h.cz,av,ur,erz,l,n,u6,j,v3]
    ·rcases fee73 with ⟨u5,j⟩
     ·linarith only[ζ,s,x,v4,u4,h.cz,u1,u8,un,ez,ezr,l,n,u6,u2,j]
    ·rcases fee73 with ⟨u5,j⟩
     ·linarith only[ζ,s,x,d,y,u9,h.cz,u1,ut,ezr,erz,l,n,m,u3,j]
    ·rcases fee73 with ⟨u5,j⟩
     ·linarith only[ζ,s,x,v4,u4,y,h.cz,u1,u8,un,ezr,erz,l,n,u3,j]
    ·rcases fee73 with ⟨u5,j⟩
     ·linarith only[ζ,s,x,y,u9,u0,h.cz,re,ut,erz,l,n,m,v1,u3,j]
    ·rcases fee73 with ⟨u5,j⟩
     ·linarith only[ζ,s,x,v4,u4,h.cz,u1,u8,un,ez,ezr,l,n,u6,u3,j]
    ·rcases fee73 with ⟨u5,j⟩
     ·linarith only[ζ,s,x,v4,u4,h.cz,u1,u8,un,ez,ezr,l,n,u6,u3,j]
  ·have fee73:=ums (by decide) l mix
   try simp only[ubq,psiSpec] at fee73
   rcases fee73 with ⟨u6,v6,v7⟩|⟨u6,v6,v7⟩|⟨u6,v6⟩;linarith only[ζ,s,x,u4,h.cz,v9,ut,uv,uk,ez,kz,kwz,l,n,v7];linarith only[ζ,s,x,u4,v9,ut,uv,uk,ez,kz,kwz,l,n,v6,v7];linarith only[ζ,s,x,u4,h.cz,v9,ut,uv,uk,ez,kz,kwz,n,u6,v6]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x:=h.q.he.2
  have y:=h.q.hi
  have o:=h.q.hL
  have d:=h.pay.pole.1
  have u1:=h.pay.pos
  have u3:=h.q.hv.2
  have u8:=h.q.hv.1
  have v0:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨j,m⟩|⟨j,m⟩|⟨j,m,u7⟩|⟨j,m,u7⟩|⟨j,m⟩
  ·have fee73:=uib.low mix j
   rcases hf with l|l
   ·rcases fee73 with ⟨n,u2⟩
    ·linarith only[ζ,o,x,y,u3,h.q.hK,h.cz,u1,v0,ut,uv,av,cm,hg,m,l,u2]
   ·rcases fee73 with ⟨n,u2⟩
    ·linarith only[ζ,o,x,y,u8,h.b0,h.so,h.cz,u1,d,un,av,cm,hg,j,m,l,u2]
  ·have fee73:=uib.one mix j (by decide)
   rcases hf with l|l
   ·rcases h.far1 hg more j with n|n
    ·rcases fee73 with ⟨s,t,u9⟩
     ·linarith only[ζ,o,x,y,u3,h.b0,h.so,h.cz,u1,d,uv,cm,hg,j,m,l,u9]
    ·rcases h.bucket hg with s|⟨s,t⟩|⟨s,t⟩|⟨s,t⟩
     ·exact l0 Yj 2 n s
     ·rcases fee73 with ⟨u4,u5,u0⟩
      ·linarith only[ζ,o,x,y,u3,h.b0,h.so,h.cz,u1,d,uv,j,m,l,n,t,u0]
     ·rcases fee73 with ⟨u4,u5,u0⟩
      ·linarith only[ζ,o,x,y,u3,h.b0,h.so,h.cz,u1,d,uv,j,m,l,s,t,u0]
     ·rcases fee73 with ⟨u4,u5,u0⟩
      ·linarith only[ζ,o,x,y,u3,h.b0,h.so,h.cz,u1,d,uv,j,m,l,s,t,u0]
   ·rcases h.far1 hg more j with n|n
    ·rcases fee73 with ⟨s,t,u9⟩
     ·linarith only[ζ,o,x,y,u8,h.q.ha,h.b0,h.so,h.cz,u1,d,av,cm,hg,j,m,l,u9]
    ·rcases h.bucket hg with s|⟨s,t⟩|⟨s,t⟩|⟨s,t⟩
     ·exact l0 Yj 2 n s
     ·rcases fee73 with ⟨u4,u5,u0⟩
      ·linarith only[ζ,o,x,y,u8,h.q.ha,h.b0,h.so,h.cz,u1,d,av,j,m,l,n,t,u0]
     ·rcases fee73 with ⟨u4,u5,u0⟩
      ·linarith only[ζ,o,x,y,u8,h.q.ha,h.b0,h.so,h.cz,u1,d,av,j,m,l,s,t,u0]
     ·rcases fee73 with ⟨u4,u5,u0⟩
      ·linarith only[ζ,o,x,y,u8,h.q.ha,h.b0,h.so,h.cz,u1,d,av,j,m,l,s,t,u0]
  ·have fee73:=uib.middle mix j (by decide) hp
   rcases id hp with l|⟨l,u6⟩|l;exact f0 Y1c 1 j l;rcases fee73 with ⟨n,u2,v1⟩|⟨n,u2⟩;linarith only[ζ,x,y,u3,h.b0,h.so,h.cz,u1,d,uv,cm,gr,her,u7,l,u6,v1];exact f0 Y1c 2 l n;rcases fee73 with ⟨n,u2,v1⟩|⟨n,u2⟩;exact f0 Y1c 3 l n;linarith only[ζ,o,x,y,u3,h.cz,d,v0,uv,av,cm,gr,her,hw,u7,l,u2]
  ·have fee73:=uib.high mix j (by decide) (by decide)
   rcases fee73 with ⟨l,u6⟩
   ·linarith only[ζ,o,x,y,u3,h.cz,d,v0,uv,av,cm,gr,her,hw,j,u7,u6]
  ·have fee73:=uib.high mix j (by decide) (by decide)
   rcases fee73 with ⟨l,u6⟩
   ·linarith only[ζ,o,x,y,u3,h.cz,d,v0,uv,av,cm,gr,her,hw,j,m,u6]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.he.2
  have x:=h.pay.pos
  have o:=h.q.hi
  have d:=h.pay.pole.1
  have u0:=h.q.hc
  have u8:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=unO (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[ubq,psiSpec,Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with j|j
    ·have m:=j
     obtain ⟨l,u7⟩:=mixCell
     linarith only[ζ,u0,s,o,u8,h.q.ha,h.b0,h.so,h.cz,x,d,av,hg,hs,hL,wax1,j,l,u7]
    ·rcases uca nuq with m|⟨m,u2⟩
     ·have l:=j
      obtain ⟨n,u3⟩:=mixCell
      linarith only[ζ,u0,s,o,h.b0,h.so,h.cz,x,d,un,uv,hg,hs,hL,wax1,j,n,u3]
     ·have l:=j
      obtain ⟨n,u3⟩:=mixCell
      linarith only[hg,u2,n]
   ·rcases nu with j|j
    ·have m:=j
     obtain ⟨l,u7,u1,v0⟩:=mixCell
     linarith only[ζ,u0,s,o,u8,h.q.ha,h.b0,h.so,h.cz,x,d,av,hg,hs,wax1,wax3,j,l,v0]
    ·rcases uca nuq with m|⟨m,u2⟩
     ·have l:=j
      obtain ⟨n,u3,u9,u5⟩:=mixCell
      linarith only[ζ,u0,s,o,h.b0,h.so,h.cz,x,d,un,uv,hg,hs,wax1,wax3,j,n,u5]
     ·have l:=j
      obtain ⟨n,u3,u9,u5⟩:=mixCell
      linarith only[hg,u2,n]
   ·rcases nu with j|j
    ·have m:=j
     obtain ⟨l,u7,u1,v0⟩:=mixCell
     linarith only[ζ,u0,s,o,u8,h.q.ha,h.b0,h.so,h.cz,x,d,av,hg,hs,wax1,wax3,j,l,v0]
    ·rcases uca nuq with m|⟨m,u2⟩
     ·have l:=j
      obtain ⟨n,u3,u9,u5⟩:=mixCell
      linarith only[ζ,u0,s,o,h.b0,h.so,h.cz,x,d,un,uv,hs,g0x0,wax1,wax3,j,m,u5]
     ·have l:=j
      obtain ⟨n,u3,u9,u5⟩:=mixCell
      linarith only[hg,u2,n]
   ·rcases nu with j|j
    ·have m:=j
     obtain ⟨l,u7,u1⟩:=mixCell
     linarith only[ζ,u0,s,o,h.b0,h.so,h.cz,x,d,un,av,ue,hs,rv,lmu,g0x0,wax2,j,u1]
    ·have m:=j
     obtain ⟨l,u7,u1⟩:=mixCell
     rcases h.vCases with n|⟨n,u3,u9,u5,v3,v1⟩
     ·obtain u6|u6:=step53 w 0;linarith only[ζ,u0,o,h.cz,x,d,re,uk,ue,hk,g0x0,wax0,wax2,u1,n,u6];rcases h.uCases with u4|⟨u4,v2,v4,v5,v6⟩;linarith only[ζ,u0,s,u8,h.b0,h.so,h.cz,x,d,re,hs,g0x0,wax0,wax2,u1,u6,u4];linarith only[ζ,u0,s,o,h.cz,x,uk,ur,hk,g0x0,wax0,wax2,u1,n,u4,v2]
     ·have vr:=hv n
      rcases uca nuq with u6|⟨u6,v7⟩;linarith only[ζ,u0,s,o,h.b0,h.so,h.cz,x,d,hs,g0x0,wax0,wax2,j,u1,n,v1,u6];obtain u4|u4:=h.byR74 0;linarith only[s,vr,u4];linarith only[ζ,u0,s,o,h.b0,h.so,h.cz,x,d,hs,g0x0,wax0,wax2,u1,n,v1,u4]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by clear ζ;omega)
   simp only[ubq,psiSpec] at y2
   have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain j|j:=nu2;rcases nu with m|m;linarith only[ζ,s,o,u8,h.q.ha,h.b0,h.so,h.cz,x,d,av,cm,hs,hL,lmu2,g0x0,y2,y,j,m];linarith only[ζ,s,o,u8,h.q.ha,h.b0,h.so,h.cz,x,d,av,cm,hs,lmu2,lmu,g0x0,y2,y,j,m];rcases uca nuq2 with m|⟨m,u2⟩;rcases nu with l|l;linarith only[ζ,s,o,h.q.hv.2,h.b0,h.so,h.cz,x,d,ut,av,cm,hs,lmu,g0x0,y2,y,j,m,l];linarith only[ζ,s,o,h.q.hv.2,h.b0,h.so,h.cz,x,d,uv,cm,hs,lmu2,g0x0,y2,y,j,m,l];rcases nu with l|l;linarith only[ζ,s,o,h.b0,h.so,h.cz,x,d,un,av,ue,cm,hs,rv,lmu,g0x0,y2,y,u2,l];linarith only[ζ,s,o,h.b0,h.so,h.cz,x,ut,uv,ue,cm,hs,rv,g0x0,y2,y,m,u2,l]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have n:=h.q.he.2
  have d:=h.q.hL
  have u1:=h.q.hc
  have u2:=h.q.hv.1
  have u4:=h.q.hi
  have u9:=h.pay.pole.1
  have v1:=h.q.hv.2
  have v2:=h.pay.pos
  have v3:=h.q.ha
  have v4:=high.w2
  have v8:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun ζ=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have both73:=unV (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[ubq,psiSpec,Mode53.spec,ubL,ubM] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·linarith only[u2,v1,v3,h.b0,h.so,hg,hw,m,wax0]
   ·linarith only[u2,v1,v3,h.b0,h.so,hg,hw,m,wax0]
   ·rcases fee73 with ⟨j,t,u0⟩
    ·linarith only[ζ,u1,n,u2,h.b0,h.cz,v2,u9,ut,av,hg,la,hw,m,wax0,wax1,wax2,u0]
   ·rcases fee73 with ⟨j,t⟩
    ·obtain l|l:=step53 r 230;obtain s|s:=h.byR74 114;exact FQ.f9 Y2w 0 n u2 v1 v3 h.b0 h.so hg m wax0 s;exact FQ.f9 Y2w 1 u2 v3 h.b0 h.so hg ie m wax0 l s;rcases h.uCases with s|⟨s,u8,v7,y8,w0⟩;rcases h.vCases with o|⟨o,v6,y0,y1,y9,y3⟩;linarith only[ζ,u1,d,n,u4,h.b0,h.so,h.cz,v2,u9,g0x0,wax0,wax1,t,l,s,o];obtain u5|u5:=h.byR74 115;linarith only[n,hg,m,wax0,v6,y1,u5];linarith only[ζ,u1,d,u4,h.cz,u9,v8,ie,m,g0x0,wax0,wax1,t,s,o,v6,u5];linarith only[ζ,u1,d,n,u4,h.b0,h.so,h.cz,v2,um,uv,hg,m,wax0,wax1,t,u8,v7]
   ·rcases fee73 with ⟨j,t,u0,u3⟩
    ·linarith only[ζ,u1,n,u4,u2,h.b0,h.cz,v2,u9,ut,av,hg,la,m,wax0,wax1,wax3,u3]
   ·rcases fee73 with ⟨j,t,u0⟩
    ·obtain l|l:=step53 r 179;obtain s|s:=step53 i 0;linarith only[u2,v3,h.b0,h.so,hg,m,wax0,l,s];obtain o|o:=step53 r 178;linarith only[u2,v1,v3,h.b0,h.so,hg,m,wax0,o];rcases h.uCases with u5|⟨u5,y4,y5,w1,w5⟩;obtain u6|u6:=ubS (ubj a) (by decide) 0;obtain v0|v0:=step53 k 165;linarith only[u2,v1,h.b0,h.so,wax0,o,v0];linarith only[ζ,u1,d,n,v1,h.cz,v2,u9,g0x0,wax2,j,u0,s,o,u5,v0];exact FQ.f9 Y2w 2 u2 v1 h.b0 h.so ya hg m wax0 l u6;linarith only[u2,v1,h.b0,h.so,hg,m,wax0,l,y5];rcases h.vCases with s|⟨s,u8,v7,y8,w0,w3⟩;rcases h.uCases with o|⟨o,v6,y0,y1,y9⟩;rcases h.ueM high with ⟨u5,y4⟩|u5|⟨u5,y4,y5,w1⟩|⟨u5,y4,y5,w1⟩;obtain u6|u6:=h.byR74 89;linarith only[n,l,u6];linarith only[ζ,u1,d,n,u4,h.b0,h.so,h.cz,v2,g0x0,wax0,wax2,u0,s,o,u5,u6];obtain u6|u6:=h.byR74 89;linarith only[n,l,u6];linarith only[ζ,u1,d,h.q.he.1,u4,h.cz,v2,u9,m,g0x0,wax0,wax2,u0,s,o,u5,u6];obtain u6|u6:=ubS (ubj a) (by decide) 0;linarith only[ay,y4,u6];obtain v0|v0:=step53 r 180;linarith only[ζ,u1,d,n,u2,h.b0,h.so,h.cz,v2,u9,ya,hg,m,wax0,wax2,u0,o,u6,v0];linarith only[ζ,u1,d,n,u4,h.b0,h.so,h.cz,v2,u9,g0x0,wax0,wax2,u0,s,o,v0];linarith only[ζ,u1,d,n,u2,v1,h.b0,h.so,h.cz,u9,v8,hg,m,wax0,wax2,u0,o,y5];linarith only[ζ,u1,d,n,u4,h.b0,h.so,h.cz,v2,um,hg,m,wax0,wax2,u0,s,v6,y0];obtain o|o:=step53 r 180;linarith only[hg,m,wax0,u8,y8,o];linarith only[ζ,u1,d,n,u4,h.cz,v2,u9,m,g0x0,wax0,wax2,u0,s,u8,w3,o]
   ·rcases h.ubv high with ⟨j,t⟩|⟨j,t,u0,u3⟩|⟨j,t,u0,u3⟩|⟨j,t,u0,u3,v9⟩|⟨j,t,u0,u3,v9⟩
    ·rcases h.cash67 with l|⟨l,x⟩
     ·exact l0 Yj 0 j l
     ·rcases fee73 with ⟨s,u8,v7,_⟩
      ·linarith only[ζ,u1,n,u4,h.cz,v8,uv,av,lm,m,v4,g0x0,wax0,wax1,wax2,x,v7]
    ·rcases fee73 with ⟨l,x,u7,_⟩
     ·obtain s|s:=h.byR74 84;linarith only[n,u2,v1,v3,hg,lm,s];rcases h.vCases with o|⟨o,v6,y0,y1,y9,y3⟩;obtain u5|u5:=step53 a 0;obtain u6|u6:=step53 k 213;obtain v0|v0:=step53 r 170;linarith only[v3,hg,m,t,s,v0];linarith only[m,g0x0,wax0,u5,u6,v0];linarith only[ζ,u1,n,u4,v3,h.cz,ut,m,g0x0,wax0,wax1,wax2,j,u3,u7,o,u6];obtain u6|u6:=step53 p 798;linarith only[ζ,u1,n,u2,v1,h.cz,ut,m,g0x0,wax0,wax1,wax2,j,t,u3,u7,u6];obtain v0|v0:=step53 i 0;linarith only[ζ,u1,h.cz,ut,m,g0x0,wax0,wax1,wax2,j,t,u0,u3,u7,o,u5,v0];linarith only[ζ,u1,n,h.cz,ut,m,g0x0,wax0,wax1,wax2,j,t,u7,s,o,u6,v0];linarith only[ζ,u1,n,u4,h.cz,u9,m,v4,g0x0,wax0,wax1,wax2,u3,u7,o,v6,y3]
    ·rcases h.vCases with l|⟨l,x,u7,v5,y6,w4⟩
     ·rcases fee73 with ⟨s,u8,v7,_⟩
      ·obtain o|o:=step53 i 0;obtain u5|u5:=step53 k 213;linarith only[lm,m,g0x0,wax0,t,l,o,u5];linarith only[ζ,u1,n,u4,v3,h.cz,ut,m,g0x0,wax0,wax1,wax2,j,u3,l,v7,u5];exact f0 Y1c 4 n t l o
     ·linarith only[n,u4,v4,u0,l,x]
    ·rcases fee73 with ⟨l,x,u7,_⟩
     ·linarith only[ζ,u1,n,u2,h.cz,ut,ie,lm,m,g0x0,wax0,wax1,wax2,j,t,u3,u7]
    ·rcases fee73 with ⟨l,x,u7,_⟩
     ·linarith only[ζ,u1,u2,v1,h.cz,ut,ie,lm,m,g0x0,wax0,wax1,wax2,j,t,u3,u7]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨j,t⟩|⟨j,t,u0,u3⟩|⟨j,t,u0,u3⟩|⟨j,t,u0,u3,v9⟩|⟨j,t,u0,u3,v9⟩
     ·rcases h.cash67 with l|⟨l,x⟩
      ·exact l0 Yj 0 j l
      ·rcases fee73 with ⟨s,u8⟩
       ·linarith only[ζ,u1,d,n,u4,h.cz,v8,uv,av,lm,m,v4,g0x0,wax0,y7,x,u8]
     ·rcases fee73 with ⟨l,x⟩
      ·linarith only[ζ,u1,d,n,u2,v1,h.cz,ut,m,v4,g0x0,wax0,y7,j,u0,u3,x]
     ·rcases h.vCases with l|⟨l,x,u7,v5,y6,w4⟩
      ·rcases fee73 with ⟨s,u8⟩
       ·linarith only[ζ,u1,d,n,v3,h.cz,ut,lm,m,g0x0,wax0,y7,j,t,u3,l,u8]
      ·linarith only[n,u4,v4,u0,l,x]
     ·rcases fee73 with ⟨l,x⟩
      ·linarith only[ζ,u1,d,n,u2,h.cz,ut,ie,lm,m,g0x0,wax0,y7,j,t,u3,x]
     ·rcases fee73 with ⟨l,x⟩
      ·linarith only[ζ,u1,d,n,u2,h.cz,ut,ie,lm,m,g0x0,wax0,y7,j,t,u3,x]
    ·rcases h.ubv high with ⟨j,t⟩|⟨j,t,u0,u3⟩|⟨j,t,u0,u3⟩|⟨j,t,u0,u3,v9⟩|⟨j,t,u0,u3,v9⟩
     ·rcases h.cash67 with l|⟨l,x⟩
      ·exact l0 Yj 0 j l
      ·rcases fee73 with ⟨s,u8⟩
       ·linarith only[ζ,u1,d,n,u4,h.cz,v8,uv,av,lm,m,v4,g0x0,wax1,ge8,x,u8]
     ·rcases fee73 with ⟨l,x⟩
      ·linarith only[ζ,u1,d,n,u2,v1,h.cz,ut,m,v4,g0x0,wax1,ge8,j,u0,u3,x]
     ·rcases h.vCases with l|⟨l,x,u7,v5,y6,w4⟩
      ·rcases fee73 with ⟨s,u8⟩
       ·linarith only[ζ,u1,d,n,v3,h.cz,ut,lm,m,g0x0,wax1,ge8,j,t,u3,l,u8]
      ·linarith only[n,u4,v4,u0,l,x]
     ·rcases fee73 with ⟨l,x⟩
      ·linarith only[ζ,u1,d,n,u2,h.cz,ut,ie,lm,m,g0x0,wax1,ge8,j,t,u3,x]
     ·rcases fee73 with ⟨l,x⟩
      ·linarith only[ζ,u1,d,n,u2,h.cz,ut,ie,lm,m,g0x0,wax1,ge8,j,t,u3,x]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear ζ;omega)
   simp only[ubq,psiSpec] at y2
   rcases hb2 g0x0 with j|⟨j,t⟩|j;linarith only[ζ,d,n,u4,u2,h.b0,h.cz,v2,u9,ut,av,la,m,g0x0,g0x1,y,y2,j];linarith only[ζ,n,u4,u2,h.b0,h.cz,v2,u9,ut,av,la,m,g0x0,g0x1,y,y2,j,t];rcases h.ubv high with ⟨l,x⟩|⟨l,x,u7,v5⟩|⟨l,x,u7,v5⟩|⟨l,x,u7,v5,y6⟩|⟨l,x,u7,v5,y6⟩;rcases h.cash67 with s|⟨s,u8⟩;exact l0 Yj 0 l s;linarith only[ζ,d,n,u4,h.cz,v8,uv,av,lm,m,v4,g0x0,g0x1,y,y2,j,u8];obtain s|s:=step53 p 373;linarith only[ζ,d,u2,v1,h.cz,ut,m,g0x0,g0x1,y,y2,j,l,x,u7,v5,s];rcases h.vCases with o|⟨o,v6,y0,y1,y9,y3⟩;obtain u5|u5:=step53 i 0;linarith only[ζ,d,v3,h.cz,ut,lm,m,g0x0,g0x1,y,y2,j,l,u7,v5,o,u5];linarith only[ζ,d,n,v3,h.cz,ut,m,g0x0,g0x1,y,y2,j,l,x,s,o,u5];linarith only[ζ,d,n,u4,h.cz,u9,m,v4,g0x0,g0x1,y,y2,j,v5,o,v6,y3];rcases h.vCases with s|⟨s,u8,v7,y8,w0,w3⟩;linarith only[ζ,d,n,v3,h.cz,ut,lm,m,g0x0,g0x1,y,y2,j,l,x,v5,s];linarith only[n,u4,v4,u7,s,u8];linarith only[ζ,d,n,u2,h.cz,ut,ie,lm,m,g0x0,g0x1,y,y2,j,l,x,v5];linarith only[ζ,d,n,u2,h.cz,ut,ie,lm,m,g0x0,g0x1,y,y2,j,l,x,v5]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear ζ;omega)
   simp only[ubq,psiSpec] at y2
   rcases hb3 g0x0 with j|⟨j,t,u0⟩|j;linarith only[ζ,d,n,u4,u2,h.b0,h.cz,v2,u9,ut,av,la,m,g0x0,g0x1,y,y2,j];linarith only[ζ,n,u4,u2,h.b0,h.cz,v2,u9,ut,av,la,m,g0x0,g0x1,y,y2,j,t];linarith only[ζ,d,n,v1,h.cz,u9,v8,ut,av,lm,m,v4,g0x0,g0x1,y,y2,j]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear ζ;omega)
   simp only[ubq,psiSpec] at y2
   linarith only[ζ,d,n,u4,h.b0,h.cz,v2,u9,ut,av,lm,la,m,v4,g0x0,g0x1,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay72PriceProofG25663x236
