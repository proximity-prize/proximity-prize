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
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1 → g0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f3 → p0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f6 → q1
open ProximityPrize.SubmissionBinaryLower.LPR


section ProofsLocalPay71PriceProofG25663x70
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
theorem uCgl:MixRules62 .psi 256 ⟨30000003000,30000003000,-29999997000,-1574756684,27771392263,-26196619579,-1574764684,0,919057829,30000005000,1296757304,1910228523,-14967156960,100,1483879326,0,334531139⟩ 1003477568:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t:=h.q.hc
  have x:=h.q.hL
  have y:=h.q.he.1
  have o:=h.q.hr
  have d:=h.q.hv.1
  have u1:=h.limit
  have u3:=h.q.hv.2
  have v0:=h.pay.pole.1
  have v3:=hz.hw
  have v5:=h.q.hi
  have v7:=h.pay.pos
  have v8:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨n,s,y2,v9⟩|⟨n,s⟩|⟨n,s⟩|⟨n,s⟩|⟨n,s⟩
  ·have fee73:=uo5 (by decide) n mix
   try simp only[ubq,psiSpec] at fee73
   rcases fee73 with ⟨u6,v2,v4,v6⟩|⟨u6,v2,v4,v6,y0⟩;linarith only[ζ,t,v5,h.cz,v7,v0,un,ur,ue,ezr,kz,n,s,v9,v6];linarith only[ζ,t,v5,v7,v0,un,ur,ue,ezr,kz,n,s,v9,v6,y0]
  ·have fee73:=ukU (by decide) n mix
   try simp only[ubq,psiSpec] at fee73
   rcases h.noGPay with u6|⟨u6,v2⟩|u6
   ·linarith only[y,d,u3,h.b0,h.so,az,v3,n,u6]
   ·rcases h.cash67 with m|⟨m,u4⟩;exact g0 Yj 0 u6 m;rcases fee73 with ⟨u5,l⟩|⟨u5,l,v1⟩;obtain u0|u0:=h.byT74 130;obtain j|j:=step53 k 63;linarith only[ζ,t,x,y,d,o,h.cz,av,ezr,erz,n,s,u4,l,u0,j];linarith only[ζ,t,x,v5,d,h.cz,v8,un,av,ezr,erz,n,s,u4,l,j];linarith only[ζ,t,x,y,d,o,h.cz,v8,av,ez,ezr,erz,n,s,l,u0];linarith only[ζ,t,x,y,d,u3,o,h.q.ha,v8,ezr,erz,n,s,u4,l,v1]
   ·rcases h.ucJ with ⟨m,u4⟩|⟨m,u4⟩|⟨m,u4,u8,u2⟩|⟨m,u4,u8,u2⟩|⟨m,u4,u8,u2⟩|⟨m,u4,u8,u2⟩|⟨m,u4,u8,u2⟩
    ·rcases h.cash67 with u5|⟨u5,l⟩;exact g0 Yj 0 m u5;rcases fee73 with ⟨u0,u9⟩|⟨u0,u9,y1⟩;linarith only[ζ,t,x,y,d,h.cz,av,ez,ezr,erz,az,n,s,u6,l,u9];linarith only[ζ,t,x,y,d,av,ez,ezr,erz,az,n,s,u6,l,u9,y1]
    ·rcases fee73 with ⟨u5,l⟩|⟨u5,l,v1⟩;linarith only[ζ,t,x,y,o,h.cz,u1,ut,ez,ezr,n,s,u6,m,u4,l];linarith only[ζ,t,x,y,o,u1,ut,ez,ezr,n,s,u6,m,u4,l,v1]
    ·rcases fee73 with ⟨u5,l⟩|⟨u5,l,v1⟩;rcases h.ucM with u0|u0|u0|u0|⟨u0,u9⟩|u0|u0|u0;exact g0 Yj 1 m u0;exact p0 Y1c 0 u4 u0;linarith only[ζ,t,x,y,d,o,h.cz,ut,erz,n,s,m,u8,u2,l,u0];linarith only[ζ,t,x,y,d,o,h.cz,u1,ut,ez,erz,n,s,m,l,u0];linarith only[ζ,t,x,y,d,o,h.cz,u1,ut,ez,erz,n,s,m,l,u9];linarith only[ζ,t,x,y,d,u3,o,h.cz,ut,erz,n,s,m,u8,l,u0];linarith only[ζ,t,x,y,d,o,h.cz,u1,ut,ez,erz,n,s,m,l,u0];linarith only[ζ,t,x,y,d,o,h.cz,u1,ut,ez,erz,n,s,m,l,u0];linarith only[ζ,t,x,y,d,o,u1,ut,ez,erz,n,s,m,u2,l,v1]
    ·rcases fee73 with ⟨u5,l⟩|⟨u5,l,v1⟩;rcases h.zero67 with u0|u0|u0|⟨u0,u9⟩|u0|u0|u0;exact g0 Yj 1 m u0;exact p0 Y1c 0 u4 u0;rcases h.ucM with j|j|j|j|⟨j,u7⟩|j|j|j;exact g0 Yj 1 m j;exact p0 Y1c 0 u4 j;linarith only[ζ,t,x,y,o,h.cz,ut,ezr,erz,n,s,m,u2,l,u0,j];linarith only[ζ,t,x,y,d,o,h.cz,u1,ut,ez,erz,n,s,m,l,j];linarith only[ζ,t,x,y,o,h.cz,u1,ut,ez,ezr,v3,n,s,m,l,u7];linarith only[ζ,t,x,y,d,o,h.cz,ut,ez,erz,n,s,m,u2,l,j];linarith only[ζ,t,x,y,o,h.cz,u1,ut,ez,ezr,v3,n,s,m,l,j];linarith only[ζ,t,x,y,o,h.cz,u1,ut,ez,ezr,v3,n,s,m,l,j];rcases h.ucM with j|j|j|j|⟨j,u7⟩|j|j|j;exact g0 Yj 1 m j;exact p0 Y1c 0 u4 j;linarith only[ζ,t,x,y,o,h.cz,v0,ut,ezr,erz,n,s,u2,l,u9,j];linarith only[ζ,t,x,y,h.cz,u1,ut,ez,ezr,erz,v3,n,s,m,l,j];linarith only[ζ,t,x,y,d,o,h.cz,u1,ut,ez,erz,n,s,m,l,u7];linarith only[ζ,t,x,y,d,o,h.cz,ut,ez,erz,n,s,m,u2,l,j];linarith only[ζ,t,x,y,d,o,h.cz,u1,ut,ez,erz,n,s,m,l,j];linarith only[ζ,t,x,y,d,o,h.cz,u1,ut,ez,erz,n,s,m,l,j];linarith only[ζ,t,x,y,d,u3,o,h.cz,ut,erz,n,s,m,u2,l,u0];rcases h.ucM with j|j|j|j|⟨j,u7⟩|j|j|j;exact g0 Yj 1 m j;exact p0 Y1c 0 u4 j;linarith only[ζ,t,x,y,o,h.cz,v0,un,ezr,erz,n,s,u2,l,u0,j];linarith only[ζ,t,x,y,h.cz,u1,ut,ez,ezr,erz,v3,n,s,m,l,j];linarith only[ζ,t,x,y,d,o,h.cz,u1,ut,ez,erz,n,s,m,l,u7];linarith only[ζ,t,x,y,d,o,h.cz,ut,ez,erz,n,s,m,u2,l,j];linarith only[ζ,t,x,y,d,o,h.cz,u1,ut,ez,erz,n,s,m,l,j];linarith only[ζ,t,x,y,d,o,h.cz,u1,ut,ez,erz,n,s,m,l,j];rcases h.ucM with j|j|j|j|⟨j,u7⟩|j|j|j;exact g0 Yj 1 m j;exact p0 Y1c 0 u4 j;linarith only[ζ,t,x,y,o,h.cz,v0,ut,ezr,erz,n,s,u2,l,u0,j];linarith only[ζ,t,x,y,h.cz,u1,ut,ez,ezr,erz,v3,n,s,m,l,j];linarith only[ζ,t,x,y,d,o,h.cz,u1,ut,ez,erz,n,s,m,l,u7];linarith only[ζ,t,x,y,d,o,h.cz,ut,ez,erz,n,s,m,u2,l,j];linarith only[ζ,t,x,y,d,o,h.cz,u1,ut,ez,erz,n,s,m,l,j];linarith only[ζ,t,x,y,d,o,h.cz,u1,ut,ez,erz,n,s,m,l,j];linarith only[ζ,t,x,d,u3,u1,v0,un,ez,ezr,n,s,u6,u2,l,v1]
    ·rcases fee73 with ⟨u5,l⟩|⟨u5,l,v1⟩;linarith only[ζ,t,x,d,u3,o,h.cz,ut,ez,erz,n,s,m,u8,u2,l];linarith only[ζ,t,x,d,u3,o,ut,ez,erz,n,s,m,u8,u2,l,v1]
    ·rcases fee73 with ⟨u5,l⟩|⟨u5,l,v1⟩;rcases h.zero67 with u0|u0|u0|⟨u0,u9⟩|u0|u0|u0;exact g0 Yj 1 m u0;exact p0 Y1c 0 u4 u0;rcases h.ucM with j|j|j|j|⟨j,u7⟩|j|j|j;exact g0 Yj 1 m j;exact p0 Y1c 0 u4 j;linarith only[ζ,t,x,y,d,o,h.cz,ut,erz,n,s,m,u2,l,u0,j];linarith only[ζ,t,x,y,d,u3,o,h.cz,u1,ut,erz,n,s,m,l,j];linarith only[ζ,t,x,y,o,h.cz,u1,ut,ez,ezr,n,s,m,l,j,u7];linarith only[ζ,t,x,y,d,u3,o,h.cz,ut,erz,n,s,m,u2,l,j];linarith only[ζ,t,x,y,d,o,h.cz,u1,ut,ez,erz,n,s,m,l,j];linarith only[ζ,t,x,y,d,o,h.cz,u1,ut,ez,erz,n,s,m,l,j];rcases h.ucM with j|j|j|j|⟨j,u7⟩|j|j|j;exact g0 Yj 1 m j;exact p0 Y1c 0 u4 j;linarith only[ζ,t,x,y,o,h.cz,v0,ut,ezr,erz,n,s,u2,l,u9,j];linarith only[ζ,t,x,y,h.cz,u1,ut,ez,ezr,erz,v3,n,s,m,l,j];linarith only[ζ,t,x,y,d,u3,o,h.cz,u1,ut,erz,n,s,m,l,u7];linarith only[ζ,t,x,y,d,u3,o,h.cz,ut,erz,n,s,m,u2,l,j];linarith only[ζ,t,x,y,d,u3,o,h.cz,u1,ut,erz,n,s,m,l,j];linarith only[ζ,t,x,y,d,u3,o,h.cz,u1,ut,erz,n,s,m,l,j];linarith only[ζ,t,x,y,d,u3,o,h.cz,ut,erz,n,s,m,u2,l,u0];rcases h.ucM with j|j|j|j|⟨j,u7⟩|j|j|j;exact g0 Yj 1 m j;exact p0 Y1c 0 u4 j;linarith only[ζ,t,x,y,o,h.cz,v0,un,ezr,erz,n,s,u2,l,u0,j];linarith only[ζ,t,x,y,d,o,h.cz,u1,ut,ez,erz,n,s,m,l,j];linarith only[ζ,t,x,y,d,u3,o,h.cz,u1,ut,erz,n,s,m,l,u7];linarith only[ζ,t,x,y,d,u3,o,h.cz,ut,erz,n,s,m,u2,l,j];linarith only[ζ,t,x,y,d,u3,o,h.cz,u1,ut,erz,n,s,m,l,j];linarith only[ζ,t,x,y,d,u3,o,h.cz,u1,ut,erz,n,s,m,l,j];rcases h.ucM with j|j|j|j|⟨j,u7⟩|j|j|j;exact g0 Yj 1 m j;exact p0 Y1c 0 u4 j;linarith only[ζ,t,x,y,o,h.cz,v0,ut,ezr,erz,n,s,u2,l,u0,j];linarith only[ζ,t,x,y,d,o,h.cz,u1,ut,ez,erz,n,s,m,l,j];linarith only[ζ,t,x,y,d,u3,o,h.cz,u1,ut,erz,n,s,m,l,u7];linarith only[ζ,t,x,y,d,u3,o,h.cz,ut,erz,n,s,m,u2,l,j];linarith only[ζ,t,x,y,d,u3,o,h.cz,u1,ut,erz,n,s,m,l,j];linarith only[ζ,t,x,y,d,u3,o,h.cz,u1,ut,erz,n,s,m,l,j];linarith only[ζ,t,x,d,u3,u1,v0,un,ez,ezr,n,s,u6,u2,l,v1]
    ·rcases fee73 with ⟨u5,l⟩|⟨u5,l,v1⟩;rcases h.zero67 with u0|u0|u0|⟨u0,u9⟩|u0|u0|u0;exact g0 Yj 1 m u0;exact p0 Y1c 0 u4 u0;rcases h.ucM with j|j|j|j|⟨j,u7⟩|j|j|j;exact g0 Yj 1 m j;exact p0 Y1c 0 u4 j;linarith only[ζ,t,x,y,d,o,h.cz,ut,erz,n,s,m,u2,l,u0,j];linarith only[ζ,t,x,y,d,u3,o,h.cz,u1,ut,erz,n,s,m,l,j];linarith only[ζ,t,x,y,d,o,h.cz,u1,ut,ez,erz,n,s,m,l,u7];linarith only[ζ,t,x,y,d,u3,o,h.cz,ut,erz,n,s,m,u2,l,j];linarith only[ζ,t,x,y,d,o,h.cz,u1,ut,ez,erz,n,s,m,l,j];linarith only[ζ,t,x,y,d,o,h.cz,u1,ut,ez,erz,n,s,m,l,j];rcases h.ucM with j|j|j|j|⟨j,u7⟩|j|j|j;exact g0 Yj 1 m j;exact p0 Y1c 0 u4 j;linarith only[ζ,t,x,y,o,h.cz,v0,ut,ezr,erz,n,s,u2,l,u9,j];linarith only[ζ,t,x,y,d,o,h.cz,u1,ut,ez,erz,n,s,m,l,j];linarith only[ζ,t,x,y,d,u3,o,h.cz,u1,ut,erz,n,s,m,l,u7];linarith only[ζ,t,x,y,d,u3,o,h.cz,ut,erz,n,s,m,u2,l,j];linarith only[ζ,t,x,y,d,u3,o,h.cz,u1,ut,erz,n,s,m,l,j];linarith only[ζ,t,x,y,d,u3,o,h.cz,u1,ut,erz,n,s,m,l,j];linarith only[ζ,t,x,y,d,u3,o,h.cz,ut,erz,n,s,m,u2,l,u0];rcases h.ucM with j|j|j|j|⟨j,u7⟩|j|j|j;exact g0 Yj 1 m j;exact p0 Y1c 0 u4 j;linarith only[ζ,t,x,y,o,h.cz,v0,un,ezr,erz,n,s,u2,l,u0,j];linarith only[ζ,t,x,y,d,o,h.cz,u1,ut,ez,erz,n,s,m,l,j];linarith only[ζ,t,x,y,d,u3,o,h.cz,u1,ut,erz,n,s,m,l,u7];linarith only[ζ,t,x,y,d,u3,o,h.cz,ut,erz,n,s,m,u2,l,j];linarith only[ζ,t,x,y,d,u3,o,h.cz,u1,ut,erz,n,s,m,l,j];linarith only[ζ,t,x,y,d,u3,o,h.cz,u1,ut,erz,n,s,m,l,j];rcases h.ucM with j|j|j|j|⟨j,u7⟩|j|j|j;exact g0 Yj 1 m j;exact p0 Y1c 0 u4 j;linarith only[ζ,t,x,y,o,h.cz,v0,ut,ezr,erz,n,s,u2,l,u0,j];linarith only[ζ,t,x,y,d,o,h.cz,u1,ut,ez,erz,n,s,m,l,j];linarith only[ζ,t,x,y,d,u3,o,h.cz,u1,ut,erz,n,s,m,l,u7];linarith only[ζ,t,x,y,d,u3,o,h.cz,ut,erz,n,s,m,u2,l,j];linarith only[ζ,t,x,y,d,u3,o,h.cz,u1,ut,erz,n,s,m,l,j];linarith only[ζ,t,x,y,d,u3,o,h.cz,u1,ut,erz,n,s,m,l,j];linarith only[ζ,t,x,d,u3,u1,v0,un,ez,ezr,n,s,u6,u2,l,v1]
  ·have fee73:=uih (by decide) n mix
   try simp only[ubq,psiSpec] at fee73
   rcases h.noGPay with u6|⟨u6,v2⟩|u6
   ·linarith only[y,d,u3,h.b0,h.so,az,v3,n,u6]
   ·rcases h.cash67 with m|⟨m,u4⟩
    ·exact g0 Yj 0 u6 m
    ·rcases fee73 with ⟨u5,l⟩
     ·linarith only[ζ,t,x,y,d,o,h.q.ha,h.cz,v8,ez,ezr,erz,n,s,u4,l]
   ·rcases h.ucJ with ⟨m,u4⟩|⟨m,u4⟩|⟨m,u4,u8,u2⟩|⟨m,u4,u8,u2⟩|⟨m,u4,u8,u2⟩|⟨m,u4,u8,u2⟩|⟨m,u4,u8,u2⟩
    ·rcases h.cash67 with u5|⟨u5,l⟩
     ·exact g0 Yj 0 m u5
     ·rcases fee73 with ⟨u0,u9⟩
      ·linarith only[ζ,t,x,y,d,h.cz,av,ez,ezr,erz,az,n,s,u6,l,u9]
    ·rcases fee73 with ⟨u5,l⟩
     ·linarith only[ζ,t,x,y,o,h.cz,u1,ut,ez,ezr,n,s,u6,m,u4,l]
    ·rcases fee73 with ⟨u5,l⟩
     ·linarith only[ζ,t,x,y,d,o,h.cz,u1,ut,ez,erz,n,s,m,u2,l]
    ·rcases fee73 with ⟨u5,l⟩
     ·linarith only[ζ,t,x,d,u3,h.cz,u1,v0,un,ez,ezr,n,s,u6,u2,l]
    ·rcases fee73 with ⟨u5,l⟩
     ·linarith only[ζ,t,x,d,u3,o,h.cz,ut,ez,erz,n,s,m,u8,u2,l]
    ·rcases fee73 with ⟨u5,l⟩
     ·rcases h.zero67 with u0|u0|u0|⟨u0,u9⟩|u0|u0|u0;exact g0 Yj 1 m u0;exact p0 Y1c 0 u4 u0;linarith only[ζ,t,x,y,d,u3,o,h.cz,u1,ut,erz,n,s,m,l,u0];linarith only[ζ,t,x,y,d,u3,o,h.cz,u1,ut,erz,n,s,m,l,u9];linarith only[ζ,t,x,y,d,u3,o,h.cz,ut,erz,n,s,m,u2,l,u0];linarith only[ζ,t,x,y,d,u3,o,h.cz,u1,ut,erz,n,s,m,l,u0];linarith only[ζ,t,x,y,d,u3,o,h.cz,u1,ut,erz,n,s,m,l,u0]
    ·rcases fee73 with ⟨u5,l⟩
     ·rcases h.zero67 with u0|u0|u0|⟨u0,u9⟩|u0|u0|u0;exact g0 Yj 1 m u0;exact p0 Y1c 0 u4 u0;linarith only[ζ,t,x,y,d,u3,o,h.cz,u1,ut,erz,n,s,m,l,u0];linarith only[ζ,t,x,y,d,u3,o,h.cz,u1,ut,erz,n,s,m,l,u9];linarith only[ζ,t,x,y,d,u3,o,h.cz,ut,erz,n,s,m,u2,l,u0];linarith only[ζ,t,x,y,d,u3,o,h.cz,u1,ut,erz,n,s,m,l,u0];linarith only[ζ,t,x,y,d,u3,o,h.cz,u1,ut,erz,n,s,m,l,u0]
  ·have fee73:=uiS (by decide) n mix
   try simp only[ubq,psiSpec] at fee73
   rcases h.noGPay with u6|⟨u6,v2⟩|u6
   ·linarith only[y,d,u3,h.b0,h.so,az,v3,n,u6]
   ·rcases h.cash67 with m|⟨m,u4⟩
    ·exact g0 Yj 0 u6 m
    ·rcases fee73 with ⟨u5,l⟩
     ·linarith only[ζ,t,x,y,d,u3,o,h.cz,v8,av,ezr,erz,n,s,u4,l]
   ·rcases h.ucJ with ⟨m,u4⟩|⟨m,u4⟩|⟨m,u4,u8,u2⟩|⟨m,u4,u8,u2⟩|⟨m,u4,u8,u2⟩|⟨m,u4,u8,u2⟩|⟨m,u4,u8,u2⟩
    ·rcases h.cash67 with u5|⟨u5,l⟩
     ·exact g0 Yj 0 m u5
     ·rcases fee73 with ⟨u0,u9⟩
      ·linarith only[ζ,t,x,y,d,h.cz,av,ez,ezr,erz,az,n,s,u6,l,u9]
    ·rcases fee73 with ⟨u5,l⟩
     ·linarith only[ζ,t,x,y,o,h.cz,u1,ut,ez,ezr,n,s,u6,m,u4,l]
    ·rcases fee73 with ⟨u5,l⟩
     ·linarith only[ζ,t,x,y,d,o,h.cz,u1,ut,ez,erz,n,s,m,u2,l]
    ·rcases fee73 with ⟨u5,l⟩
     ·linarith only[ζ,t,x,d,u3,h.cz,u1,v0,un,ez,ezr,n,s,u6,u2,l]
    ·rcases fee73 with ⟨u5,l⟩
     ·linarith only[ζ,t,x,d,u3,h.cz,ut,ezr,erz,v3,n,s,m,u8,u2,l]
    ·rcases fee73 with ⟨u5,l⟩
     ·linarith only[ζ,t,x,d,u3,h.cz,u1,v0,un,ez,ezr,n,s,u6,u2,l]
    ·rcases fee73 with ⟨u5,l⟩
     ·linarith only[ζ,t,x,d,u3,h.cz,u1,v0,un,ez,ezr,n,s,u6,u2,l]
  ·have fee73:=ums (by decide) n mix
   try simp only[ubq,psiSpec] at fee73
   rcases fee73 with ⟨u6,v2,v4⟩|⟨u6,v2,v4⟩|⟨u6,v2⟩;linarith only[ζ,t,x,h.q.he.2,v5,h.cz,v7,ut,uv,uk,ez,kwz,n,s,v4];linarith only[ζ,t,x,h.q.he.2,v5,v7,ut,uv,uk,ez,kwz,n,s,v2,v4];linarith only[ζ,t,x,h.q.he.2,v5,h.cz,v7,ut,uv,uk,ez,kwz,s,u6,v2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hL
  have d:=h.q.ha
  have u0:=h.pay.floor
  have u2:=h.q.hi
  have u5:=h.q.hv.1
  have u6:=h.pay.pos
  have u7:=h.q.hK
  have v0:=h.pay.pole.1
  have v6:=h.q.hv.2
  have v7:=h.q.he.2
  have v8:=h.q.hc
  have v9:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨n,m⟩|⟨n,m⟩|⟨n,m,v5⟩|⟨n,m,v5⟩|⟨n,m⟩
  ·have fee73:=uib.low mix n
   rcases hf with j|j
   ·rcases fee73 with ⟨x,t⟩
    ·rcases h.fix with l|⟨l,y,v1⟩;obtain u4|u4:=step53 p 10189;obtain o|o:=step53 w (-2566);linarith only[u5,v6,d,u7,u0,ie,u4,o];obtain u8|u8:=ubV hb0 (by decide) (-49);linarith only[ζ,s,v7,u5,d,u7,h.cz,u0,ut,cm,ie,m,j,t,l,o,u8];linarith only[ζ,s,v7,u5,d,u7,h.cz,u0,ut,cm,hg,ie,m,j,t,l,u8];rcases h.bucket hg with o|⟨o,v2⟩|⟨o,v2⟩|⟨o,v2⟩;obtain u8|u8:=step53 w (-2566);obtain u9|u9:=step53 p 10193;obtain u1|u1:=ubV hb0 (by decide) (-49);linarith only[ζ,v8,s,v7,u5,d,u7,h.cz,u0,ut,ie,m,t,l,o,u9,u1];linarith only[u5,v6,ut,lf,l,u8,u9,u1];obtain u1|u1:=ubV hb0 (by decide) (-49);linarith only[ζ,v8,s,v7,u5,u7,h.cz,ut,ie,lf,m,j,t,l,o,u1];linarith only[ζ,v8,s,v7,u5,h.cz,ut,hg,ie,lf,m,j,t,l,u8,u1];rcases h.vCases with u9|⟨u9,y1,y3,y4,y5,y2⟩;obtain u1|u1:=ubV hb0 (by decide) (-49);linarith only[ζ,v8,s,d,u7,h.cz,u0,ut,ie,m,t,l,u4,o,u8,u9,u1];linarith only[ζ,v8,s,d,u7,h.cz,u0,ut,hg,ie,m,j,t,l,u4,u9,u1];linarith only[ζ,v8,s,v6,h.cz,u0,uk,hg,ie,lf,m,j,t,l,u9,y1,y2];linarith only[ζ,s,u5,v6,d,u7,h.cz,u0,ut,ie,lf,m,j,t,l,o,v2];linarith only[ζ,s,u5,v6,d,u7,h.cz,u0,ut,ie,lf,m,j,t,l,o,v2];linarith only[ζ,s,v7,u5,d,u7,h.cz,u0,ut,ie,lf,m,j,t,l,o,v2];linarith only[ζ,s,u5,v6,h.cz,u6,u0,um,av,uk,cm,hg,ie,m,j,t,v1]
   ·rcases fee73 with ⟨x,t⟩
    ·linarith only[ζ,s,v9,u2,d,h.b0,h.so,h.cz,u6,v0,un,av,cm,hg,n,m,j,t]
  ·have fee73:=uib.one mix n (by decide)
   rcases hf with j|j
   ·rcases h.far1 hg more n with x|x
    ·rcases fee73 with ⟨l,y,v1⟩
     ·linarith only[ζ,s,u2,h.b0,h.so,h.cz,u6,v0,ut,uv,cm,hg,ie,n,m,j,v1]
    ·rcases h.bucket hg with l|⟨l,y⟩|⟨l,y⟩|⟨l,y⟩
     ·exact g0 Yj 2 x l
     ·rcases fee73 with ⟨u4,v3,u3⟩
      ·linarith only[ζ,s,u2,h.b0,h.so,h.cz,u6,v0,ut,uv,ie,n,m,j,x,y,u3]
     ·rcases fee73 with ⟨u4,v3,u3⟩
      ·linarith only[ζ,s,u2,h.b0,h.so,h.cz,u6,v0,ut,uv,ie,n,m,j,l,y,u3]
     ·rcases fee73 with ⟨u4,v3,u3⟩
      ·linarith only[ζ,s,u2,h.b0,h.so,h.cz,u6,v0,ut,uv,ie,n,m,j,l,y,u3]
   ·rcases h.far1 hg more n with x|x
    ·rcases fee73 with ⟨l,y,v1⟩
     ·linarith only[ζ,s,v9,u2,d,h.b0,h.so,h.cz,u6,v0,un,av,cm,hg,n,m,j,v1]
    ·rcases h.bucket hg with l|⟨l,y⟩|⟨l,y⟩|⟨l,y⟩
     ·exact g0 Yj 2 x l
     ·rcases fee73 with ⟨u4,v3,u3⟩
      ·linarith only[ζ,s,v9,u2,d,h.b0,h.so,h.cz,u6,v0,un,av,n,m,j,x,y,u3]
     ·rcases fee73 with ⟨u4,v3,u3⟩
      ·linarith only[ζ,s,v9,u2,d,h.b0,h.so,h.cz,u6,v0,un,av,n,m,j,l,y,u3]
     ·rcases fee73 with ⟨u4,v3,u3⟩
      ·linarith only[ζ,s,v9,u2,d,h.b0,h.so,h.cz,u6,v0,un,av,n,m,j,l,y,u3]
  ·have fee73:=uib.middle mix n (by decide) hp
   rcases id hp with j|⟨j,v4⟩|j;exact p0 Y1c 1 n j;rcases fee73 with ⟨x,t,y0⟩|⟨x,t⟩;linarith only[ζ,u2,h.b0,h.cz,u6,ut,uv,cm,hg,ie,ef,gr,her,n,v5,v4,y0];exact p0 Y1c 2 j x;rcases fee73 with ⟨x,t,y0⟩|⟨x,t⟩;exact p0 Y1c 3 j x;linarith only[ζ,s,u2,h.cz,u0,ut,uv,av,cm,hg,ie,gr,her,hw,v5,j,t]
  ·have fee73:=uib.high mix n (by decide) (by decide)
   rcases fee73 with ⟨j,v4⟩
   ·linarith only[ζ,s,u2,h.cz,u0,ut,uv,av,cm,hg,ie,gr,her,hw,n,v5,v4]
  ·have fee73:=uib.high mix n (by decide) (by decide)
   rcases fee73 with ⟨j,v4⟩
   ·linarith only[ζ,s,u2,h.cz,u0,ut,uv,av,cm,hg,ie,gr,her,hw,n,m,v4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hi
  have s:=h.pay.pos
  have x:=h.pay.pole.1
  have u0:=h.q.hc
  have u1:=h.q.he.1
  have u6:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=unO (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[ubq,psiSpec,Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with j|j
    ·have m:=j
     obtain ⟨l,u3⟩:=mixCell
     linarith only[ζ,u0,u1,n,u6,h.cz,s,x,un,av,hg,hk,hs,hL,wax1,j,l,u3]
    ·rcases uca nuq with m|⟨m,d⟩
     ·have l:=j
      obtain ⟨o,u2⟩:=mixCell
      linarith only[ζ,u0,n,h.cz,s,x,ut,uv,hg,ie,hk,hs,hL,wax1,j,o,u2]
     ·have l:=j
      obtain ⟨o,u2⟩:=mixCell
      exact FQ.f2 Y2q 0 hg d o
   ·rcases nu with j|j
    ·have m:=j
     obtain ⟨l,u3,u4,u7⟩:=mixCell
     linarith only[ζ,u0,u1,n,u6,h.cz,s,x,un,av,hg,hk,hs,wax1,wax3,j,l,u7]
    ·rcases uca nuq with m|⟨m,d⟩
     ·have l:=j
      obtain ⟨o,u2,u8,u5⟩:=mixCell
      linarith only[ζ,u0,n,h.cz,s,x,ut,uv,hg,ie,hk,hs,wax1,wax3,j,o,u5]
     ·have l:=j
      obtain ⟨o,u2,u8,u5⟩:=mixCell
      exact FQ.f2 Y2q 1 hg d o
   ·rcases nu with j|j
    ·have m:=j
     obtain ⟨l,u3,u4,u7⟩:=mixCell
     linarith only[ζ,u0,u1,n,u6,h.cz,s,x,un,av,hg,hk,hs,wax1,wax3,j,l,u7]
    ·rcases uca nuq with m|⟨m,d⟩
     ·have l:=j
      obtain ⟨o,u2,u8,u5⟩:=mixCell
      linarith only[ζ,u0,n,h.cz,s,x,ut,uv,ie,hk,hs,g0x0,wax1,wax3,j,m,u5]
     ·have l:=j
      obtain ⟨o,u2,u8,u5⟩:=mixCell
      exact FQ.f2 Y2q 2 hg d o
   ·rcases nu with j|j
    ·have m:=j
     obtain ⟨l,u3,u4⟩:=mixCell
     linarith only[ζ,u0,u1,n,h.q.hr,h.cz,s,x,av,ur,hk,hs,rv,lmu,g0x0,wax2,j,u4]
    ·have m:=j
     obtain ⟨l,u3,u4⟩:=mixCell
     linarith only[ζ,u0,u1,n,h.cz,s,x,ur,ie,hk,hs,rv,g0x0,wax0,wax2,u4]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by clear ζ;omega)
   simp only[ubq,psiSpec] at y2
   have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain j|j:=nu2;rcases nu with m|m;linarith only[ζ,u1,n,u6,h.cz,s,x,av,cm,ie,hk,hs,hL,lmu2,g0x0,y2,y,j,m];linarith only[ζ,u1,n,u6,h.cz,s,x,un,av,ur,cm,hk,hs,lmu2,g0x0,y2,y,j,m];rcases uca nuq2 with m|⟨m,d⟩;rcases nu with l|l;linarith only[ζ,n,h.cz,s,x,un,uv,av,cm,ie,hk,hs,lmu,g0x0,y2,y,j,m,l];linarith only[ζ,n,h.b0,h.so,h.cz,s,x,ut,uv,cm,ie,hk,lmu2,g0x0,y2,y,j,m,l];rcases nu with l|l;linarith only[ζ,u1,n,u6,h.cz,s,x,av,ur,cm,hk,hs,rv,lmu,g0x0,y2,y,j,l];linarith only[ζ,n,h.cz,s,ut,uv,ur,cm,ie,hk,hs,rv,g0x0,y2,y,m,d,l]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have o:=h.q.hc
  have d:=h.q.hv.1
  have u0:=h.q.hL
  have u4:=h.q.ha
  have u7:=h.q.he.1
  have u8:=h.q.hv.2
  have v0:=h.q.hi
  have v5:=h.pay.floor
  have v6:=h.q.he.2
  have v8:=h.pay.pole.1
  have v9:=h.pay.pos
  have y1:=high.w2
  have y5:=h.q.hp
  have w8:=high.w5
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
   ·linarith only[d,u8,u4,h.b0,h.so,hg,hw,j,wax0]
   ·linarith only[d,u8,u4,h.b0,h.so,hg,hw,j,wax0]
   ·rcases fee73 with ⟨l,x,u6⟩
    ·linarith only[ζ,o,d,h.b0,h.so,h.cz,v9,v8,av,hg,ie,la,hw,j,wax0,wax1,wax2,u6]
   ·rcases fee73 with ⟨l,x⟩
    ·obtain n|n:=step53 r 230;obtain t|t:=ubS y5 (by decide) 114;linarith only[v6,d,u8,u4,h.b0,h.so,hg,j,wax0,t];linarith only[d,u4,h.b0,h.so,hg,ie,j,wax0,n,t];rcases h.vCases with t|⟨t,u9,v3,w0,w3,w4⟩;rcases h.uCases with m|⟨m,k4,k5,l2,l3⟩;obtain u1|u1:=ubS y5 (by decide) 115;linarith only[ζ,o,u0,v0,h.b0,h.so,h.cz,v9,v8,g0x0,wax0,wax1,x,n,t,m,u1];linarith only[ζ,o,u0,u7,v0,h.b0,h.so,h.cz,v9,v8,g0x0,wax0,wax1,x,t,m,u1];linarith only[ζ,o,u0,u7,v0,h.b0,h.so,h.cz,v9,um,hg,j,wax0,wax1,x,t,k4,k5];obtain m|m:=ubS y5 (by decide) 115;exact q1 Y19 0 v6 hg j wax0 u9 w0 m;linarith only[ζ,o,u0,v0,h.cz,v8,v5,ie,j,g0x0,wax0,wax1,x,t,u9,w4,m]
   ·rcases fee73 with ⟨l,x,u6,u2⟩
    ·linarith only[ζ,o,u7,v0,u4,h.b0,h.cz,v9,v8,un,av,hg,la,j,wax0,wax1,wax3,u2]
   ·rcases fee73 with ⟨l,x,u6⟩
    ·obtain n|n:=ubS y5 (by decide) 89;obtain t|t:=step53 k 165;linarith only[d,u8,u4,h.b0,h.so,hg,j,wax0,t];obtain m|m:=step53 i 0;linarith only[v6,d,u4,h.b0,hg,la,j,wax0,n,m];linarith only[ζ,o,u0,u8,u4,h.cz,v9,ut,av,hg,ie,j,wax0,wax2,u6,t,m];rcases h.uCases with t|⟨t,u9,v3,w0,w3⟩;linarith only[ζ,o,u0,v0,d,h.b0,h.so,h.cz,v9,v8,ie,g0x0,wax0,wax2,u6,n,t];linarith only[ζ,o,u0,u7,v0,h.b0,h.so,h.cz,v9,um,uv,hg,j,wax0,wax2,u6,u9,v3]
   ·rcases h.ubv high with ⟨l,x⟩|⟨l,x,u6,u2⟩|⟨l,x,u6,u2⟩|⟨l,x,u6,u2,y6⟩|⟨l,x,u6,u2,y6⟩
    ·rcases h.cash67 with n|⟨n,s⟩
     ·exact g0 Yj 0 l n
     ·rcases fee73 with ⟨t,u9,v3,_⟩
      ·obtain m|m:=ubS y5 (by decide) 85;obtain u1|u1:=h.byT74 87;obtain u5|u5:=step53 r 170;exact q1 Y19 1 d u8 u4 hg ie lm u5;rcases h.vCases with u3|⟨u3,l4,l5,l6,k6,l7⟩;rcases h.uCases with v1|⟨v1,k2,w6,k3,w1⟩;obtain v7|v7:=step53 a 0;linarith only[ζ,o,v0,h.cz,j,g0x0,wax1,wax2,s,t,v3,m,u1,u5,u3,v1,v7];linarith only[ζ,o,h.cz,lm,j,g0x0,wax0,wax1,wax2,s,v3,m,u1,u5,u3,v1,v7];exact q1 Y19 2 v6 d u8 hg lm m w6;exact g0 Yj 0 l k6;obtain u5|u5:=step53 p 283;obtain u3|u3:=step53 r 170;exact q1 Y19 1 d u8 u4 hg ie lm u3;rcases h.vCases with v1|⟨v1,k2,w6,k3,w1,k7⟩;rcases h.uCases with v7|⟨v7,k8,w7,k9,l0⟩;obtain y4|y4:=step53 T 355;obtain v4|v4:=h.byT74 88;linarith only[d,un,ie,lm,j,g0x0,wax0,s,m,u5,u3,v4];exact FQ.f2 Y2q 3 un y4 v4;obtain v4|v4:=step53 k 212;linarith only[d,u8,ie,lm,j,g0x0,wax0,v4];obtain y0|y0:=step53 i 0;linarith only[v5,j,w8,g0x0,wax0,m,u5,v4,y0];linarith only[ζ,o,h.cz,v5,ie,j,g0x0,wax0,wax1,wax2,s,v3,u3,v1,v7,v4,y0];exact q1 Y19 2 v6 d u8 hg lm m w7;exact FQ.f2 Y2q 4 un u1 w1;obtain u3|u3:=step53 r 170;exact q1 Y19 1 d u8 u4 hg ie lm u3;rcases h.vCases with v1|⟨v1,k2,w6,k3,w1,k7⟩;rcases h.uCases with v7|⟨v7,k8,w7,k9,l0⟩;obtain y4|y4:=step53 T 352;obtain v4|v4:=step53 p 286;obtain y0|y0:=step53 i 0;linarith only[v5,j,w8,g0x0,wax0,m,u3,v4,y0];linarith only[ζ,o,h.cz,ie,lm,j,g0x0,wax0,wax1,wax2,v3,u1,u5,u3,v1,v7,y0];obtain y0|y0:=step53 i 0;linarith only[ζ,o,h.cz,v5,lm,j,g0x0,wax0,wax1,wax2,v3,m,u1,u3,v1,v7,y0];linarith only[ζ,o,h.cz,ie,lm,j,g0x0,wax0,wax1,wax2,v3,u1,u3,v1,v7,v4,y0];obtain v4|v4:=step53 i 0;linarith only[ζ,o,h.cz,v5,lm,j,g0x0,wax0,wax1,wax2,v3,m,u3,v1,v7,y4,v4];linarith only[ζ,o,h.cz,ie,lm,j,g0x0,wax0,wax1,wax2,v3,u5,u3,v1,v7,y4,v4];exact q1 Y19 2 v6 d u8 hg lm m w7;exact FQ.f2 Y2q 4 un u1 w1;rcases h.uCases with u1|⟨u1,y8,y9,w9,k0⟩;linarith only[ζ,o,u7,v0,h.cz,v5,ie,lm,j,g0x0,wax0,wax1,wax2,s,v3,m,u1];obtain u5|u5:=step53 k 213;obtain u3|u3:=ubS (ubj a) (by decide) 1;linarith only[d,ay,ie,lm,j,g0x0,wax0,m,u5,u3];obtain v1|v1:=step53 r 172;linarith only[d,ya,hg,ie,lm,m,u3,v1];linarith only[ζ,o,d,h.cz,v5,um,ie,j,w8,g0x0,wax0,wax1,wax2,s,v3,u5,v1];linarith only[ζ,o,u7,v0,h.cz,v5,uv,j,g0x0,wax0,wax1,wax2,s,v3,u1,y9,u5]
    ·rcases fee73 with ⟨n,s,v2,_⟩
     ·obtain t|t:=ubS y5 (by decide) 84;exact q1 Y19 3 v6 d u8 u4 hg lm t;obtain m|m:=step53 r 170;exact FQ.f5 Y1d 0 u4 hg j x t m;rcases h.vCases with u1|⟨u1,y8,y9,w9,k0,k1⟩;obtain u5|u5:=step53 p 798;linarith only[ζ,o,d,u8,h.cz,ut,j,g0x0,wax0,wax1,wax2,l,x,u6,u2,v2,u5];obtain u3|u3:=step53 i 0;linarith only[ζ,o,h.cz,ut,lm,j,g0x0,wax0,wax1,wax2,l,x,u2,v2,m,u1,u3];linarith only[ζ,o,h.cz,ut,ie,j,g0x0,wax0,wax1,wax2,l,x,v2,m,u1,u5,u3];linarith only[ζ,o,u8,h.cz,v8,ie,j,y1,g0x0,wax0,wax1,wax2,u2,v2,u1,y8,k1]
    ·rcases fee73 with ⟨n,s,v2,_⟩
     ·rcases h.vCases with t|⟨t,u9,v3,w0,w3,w4⟩;obtain m|m:=step53 i 0;linarith only[ζ,o,v6,u4,h.cz,ut,lm,j,g0x0,wax0,wax1,wax2,l,u2,v2,t,m];exact p0 Y1c 4 v6 x t m;exact q1 Y19 4 v6 v0 y1 u6 t u9
    ·rcases fee73 with ⟨n,s,v2,_⟩
     ·linarith only[ζ,o,u7,d,h.cz,ut,ie,lm,j,g0x0,wax0,wax1,wax2,l,x,u2,v2]
    ·rcases fee73 with ⟨n,s,v2,_⟩
     ·linarith only[ζ,o,u7,d,h.cz,ut,ie,lm,j,g0x0,wax0,wax1,wax2,l,x,u2,v2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨l,x⟩|⟨l,x,u6,u2⟩|⟨l,x,u6,u2⟩|⟨l,x,u6,u2,y6⟩|⟨l,x,u6,u2,y6⟩
     ·rcases h.cash67 with n|⟨n,s⟩
      ·exact g0 Yj 0 l n
      ·rcases fee73 with ⟨t,u9⟩
       ·linarith only[ζ,o,u0,u7,u4,h.cz,v5,av,ie,lm,j,y1,g0x0,wax0,y7,s,u9]
     ·rcases fee73 with ⟨n,s⟩
      ·linarith only[ζ,o,u0,d,u8,h.cz,ut,ie,j,y1,g0x0,wax0,y7,l,u6,u2,s]
     ·rcases fee73 with ⟨n,s⟩
      ·linarith only[ζ,o,u0,v6,h.cz,ut,ie,lm,j,y1,w8,g0x0,wax0,y7,l,u2,s]
     ·rcases fee73 with ⟨n,s⟩
      ·linarith only[ζ,o,u0,u7,d,h.cz,ut,ie,lm,j,g0x0,wax0,y7,l,x,u2,s]
     ·rcases fee73 with ⟨n,s⟩
      ·linarith only[ζ,o,u0,u7,d,h.cz,ut,ie,lm,j,g0x0,wax0,y7,l,x,u2,s]
    ·rcases h.ubv high with ⟨l,x⟩|⟨l,x,u6,u2⟩|⟨l,x,u6,u2⟩|⟨l,x,u6,u2,y6⟩|⟨l,x,u6,u2,y6⟩
     ·rcases h.cash67 with n|⟨n,s⟩
      ·exact g0 Yj 0 l n
      ·rcases fee73 with ⟨t,u9⟩
       ·linarith only[ζ,o,u0,u7,u4,h.cz,v5,av,ie,lm,j,y1,g0x0,wax1,ge8,s,u9]
     ·rcases fee73 with ⟨n,s⟩
      ·linarith only[ζ,o,u0,d,u8,h.cz,ut,ie,j,y1,g0x0,wax1,ge8,l,x,u2,s]
     ·rcases fee73 with ⟨n,s⟩
      ·linarith only[ζ,o,u0,v6,h.cz,ut,ie,lm,j,y1,w8,g0x0,wax1,ge8,l,u2,s]
     ·rcases fee73 with ⟨n,s⟩
      ·linarith only[ζ,o,u0,u7,d,h.cz,ut,ie,lm,j,g0x0,wax1,ge8,l,x,u2,s]
     ·rcases fee73 with ⟨n,s⟩
      ·linarith only[ζ,o,u0,u7,d,h.cz,ut,ie,lm,j,g0x0,wax1,ge8,l,x,u2,s]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear ζ;omega)
   simp only[ubq,psiSpec] at y2
   rcases hb2 g0x0 with l|⟨l,x⟩|l;linarith only[ζ,u0,u7,v0,u4,h.b0,h.so,h.cz,v9,v8,un,av,j,g0x0,g0x1,y,y2,l];linarith only[ζ,u7,v0,u4,h.b0,h.cz,v9,v8,un,av,la,j,g0x0,g0x1,y,y2,l,x];rcases h.ubv high with ⟨n,s⟩|⟨n,s,v2,y3⟩|⟨n,s,v2,y3⟩|⟨n,s,v2,y3,l1⟩|⟨n,s,v2,y3,l1⟩;rcases h.cash67 with t|⟨t,u9⟩;exact g0 Yj 0 n t;obtain m|m:=ubS y5 (by decide) 170;linarith only[ζ,u0,u4,h.cz,v5,av,ie,lm,j,y1,g0x0,g0x1,y,y2,l,u9,m];rcases h.uCases with u1|⟨u1,y8,y9,w9,k0⟩;linarith only[ζ,u0,u7,v0,h.cz,v5,ie,lm,j,g0x0,g0x1,y,y2,l,u9,m,u1];linarith only[ζ,u0,u7,h.cz,v5,um,uv,ie,lm,j,g0x0,g0x1,y,y2,l,u9,y9];obtain t|t:=step53 p 373;linarith only[ζ,u0,d,u8,h.cz,ut,j,g0x0,g0x1,y,y2,l,n,s,v2,y3,t];obtain m|m:=step53 e 0;linarith only[ζ,u0,v0,u4,h.cz,ut,ie,j,g0x0,g0x1,y,y2,l,n,s,y3,m];rcases h.vCases with u1|⟨u1,y8,y9,w9,k0,k1⟩;obtain u5|u5:=step53 k 362;linarith only[ζ,u0,u4,h.cz,ut,lm,j,g0x0,g0x1,y,y2,l,n,t,m,u1,u5];linarith only[ζ,u0,u4,h.cz,ut,j,g0x0,g0x1,y,y2,l,n,v2,y3,m,u1,u5];linarith only[ζ,u0,v6,h.cz,v8,ie,j,y1,g0x0,g0x1,y,y2,l,y3,u1,y8,k1];rcases h.vCases with t|⟨t,u9,v3,w0,w3,w4⟩;linarith only[ζ,u0,v6,u4,h.cz,ut,lm,j,g0x0,g0x1,y,y2,l,n,s,y3,t];exact q1 Y19 4 v6 v0 y1 v2 t u9;linarith only[ζ,u0,u7,d,h.cz,ut,ie,lm,j,g0x0,g0x1,y,y2,l,n,s,y3];linarith only[ζ,u0,u7,d,h.cz,ut,ie,lm,j,g0x0,g0x1,y,y2,l,n,s,y3]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear ζ;omega)
   simp only[ubq,psiSpec] at y2
   rcases hb3 g0x0 with l|⟨l,x,u6⟩|l;linarith only[ζ,u0,u7,v0,u4,h.b0,h.so,h.cz,v9,v8,un,av,j,g0x0,g0x1,y,y2,l];linarith only[ζ,u7,v0,h.cz,v9,v8,un,av,lm,j,y1,g0x0,g0x1,y,y2,l,x];linarith only[ζ,u0,d,u8,u4,h.cz,v8,v5,av,ie,lm,j,g0x0,g0x1,y,y2,l]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear ζ;omega)
   simp only[ubq,psiSpec] at y2
   linarith only[ζ,u0,u7,v0,d,h.cz,v9,v8,v5,ut,av,j,y1,g0x0,g0x1,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay71PriceProofG25663x70

section ProofsLocalPay71PriceProofG25663x262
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
theorem uCgh:MixRules62 .aux 1024 ⟨30000003000,3000,-29999997000,4629935420,30000008000,-30000000000,4629927420,0,7047605905,5000,1731496871,2597250556,-26601014847,4210821647,2001197222,1940062516,250324856⟩ 701803591:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t:=h.q.hc
  have x:=h.q.hv.1
  have y:=h.q.hL
  have o:=h.q.hX
  have d:=h.q.hv.2
  have u0:=h.q.hr
  have u1:=h.q.he.1
  have u4:=h.limit
  have v2:=h.pay.pos
  have v5:=hz.hw
  have v9:=h.q.hi
  have y1:=h.pay.pole.1
  have y2:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨n,s,v7,v8⟩|⟨n,s⟩|⟨n,s⟩|⟨n,s⟩|⟨n,s⟩
  ·have fee73:=uo5 (by decide) n mix
   try simp only[ubq,auxSpec] at fee73
   rcases fee73 with ⟨u7,v1,v4,v6⟩|⟨u7,v1,v4,v6,y6⟩;rcases h.ucJ with ⟨l,u5⟩|⟨l,u5⟩|⟨l,u5,u8,u3⟩|⟨l,u5,u8,u3⟩|⟨l,u5,u8,u3⟩|⟨l,u5,u8,u3⟩|⟨l,u5,u8,u3⟩;linarith only[ζ,t,x,d,u0,h.bi,h.so,h.cz,v2,un,ezr,n,s,v7,v8,v6,l];obtain u6|u6:=step53 k (-1);linarith only[ζ,t,x,d,u0,h.so,h.cz,v2,ut,ez,n,s,v7,v8,v6,l,u6];linarith only[ζ,t,x,u0,h.bi,h.cz,v2,y1,un,ezr,kwz,n,s,v7,v8,v6,u6];linarith only[ζ,t,v9,x,h.bi,h.cz,v2,ut,ez,erz,n,s,v7,v8,v6,l,u5,u8];linarith only[ζ,t,v9,x,h.bi,h.cz,v2,ut,ez,erz,n,s,v7,v8,v6,l,u5,u8];linarith only[ζ,t,v9,x,h.bi,h.cz,v2,ut,ez,erz,n,s,v7,v8,v6,l,u5,u8];linarith only[ζ,t,x,h.bi,h.cz,v2,ut,ez,erz,n,s,v7,v8,v6,l,u5,u8,u3];linarith only[ζ,t,x,h.bi,h.so,h.cz,v2,ut,ez,n,s,v7,v8,v6,l,u5,u8,u3];linarith only[ζ,t,x,d,u0,h.bi,h.so,v2,y1,un,ezr,n,s,v7,v8,v6,y6]
  ·have fee73:=ukU (by decide) n mix
   try simp only[ubq,auxSpec] at fee73
   rcases h.noGPay with u7|⟨u7,v1⟩|u7
   ·linarith only[u1,x,d,h.b0,h.so,az,v5,n,u7]
   ·rcases h.cash67 with l|⟨l,u5⟩;exact g0 Y1h 0 u7 l;rcases fee73 with ⟨u6,m⟩|⟨u6,m,v3⟩;linarith only[ζ,t,y,o,u1,x,d,u0,h.bi,h.cz,y2,av,ezr,erz,n,s,u5,m];linarith only[ζ,t,y,o,u1,x,d,u0,h.bi,y2,av,ezr,erz,n,s,u5,m,v3]
   ·rcases h.ucJ with ⟨l,u5⟩|⟨l,u5⟩|⟨l,u5,u8,u3⟩|⟨l,u5,u8,u3⟩|⟨l,u5,u8,u3⟩|⟨l,u5,u8,u3⟩|⟨l,u5,u8,u3⟩
    ·rcases h.cash67 with u6|⟨u6,m⟩;exact g0 Y1h 0 l u6;rcases fee73 with ⟨u2,v0⟩|⟨u2,v0,y7⟩;linarith only[ζ,t,y,o,u1,x,d,h.bi,h.cz,av,ezr,erz,az,n,s,u7,m,v0];linarith only[ζ,t,y,o,u1,x,d,h.bi,av,ezr,erz,az,n,s,u7,m,v0,y7]
    ·rcases fee73 with ⟨u6,m⟩|⟨u6,m,v3⟩;linarith only[ζ,t,y,o,x,d,h.bi,h.cz,u4,re,ut,ez,n,s,u7,l,u5,m];linarith only[ζ,t,y,o,x,d,h.bi,u4,re,ut,ez,n,s,u7,l,u5,m,v3]
    ·rcases fee73 with ⟨u6,m⟩|⟨u6,m,v3⟩;rcases h.ucM with u2|u2|u2|u2|⟨u2,v0⟩|u2|u2|u2;exact g0 Y1h 1 l u2;exact p0 Y1n 0 u5 u2;linarith only[ζ,t,y,o,x,d,u0,h.bi,h.cz,y1,un,ezr,n,s,u8,u3,m,u2];linarith only[ζ,t,y,o,u1,x,h.bi,h.cz,u4,y2,ut,ez,erz,n,s,l,m,u2];linarith only[ζ,t,y,o,x,d,u0,h.bi,h.cz,u4,re,ut,n,s,l,m,u2,v0];linarith only[ζ,t,y,o,u1,x,d,u0,h.bi,h.cz,ut,erz,n,s,l,u8,m,u2];linarith only[ζ,t,y,o,u1,x,d,u0,h.bi,h.cz,u4,ut,erz,n,s,l,m,u2];linarith only[ζ,t,y,o,u1,x,d,u0,h.bi,h.cz,u4,ut,erz,n,s,l,m,u2];linarith only[ζ,t,y,o,u1,x,d,h.bi,u4,ut,erz,n,s,u7,l,u3,m,v3]
    ·rcases fee73 with ⟨u6,m⟩|⟨u6,m,v3⟩;rcases h.zero67 with u2|u2|u2|⟨u2,v0⟩|u2|u2|u2;exact g0 Y1h 1 l u2;exact p0 Y1n 0 u5 u2;rcases h.ucM with j|j|j|j|⟨j,u9⟩|j|j|j;exact g0 Y1h 1 l j;exact p0 Y1n 0 u5 j;linarith only[ζ,t,y,o,u1,u0,h.bi,h.cz,ut,ez,ezr,n,s,l,u3,m,u2,j];linarith only[ζ,t,y,o,u1,x,h.bi,h.cz,u4,ut,ez,erz,n,s,l,u3,m,j];linarith only[ζ,t,y,o,u1,x,u0,h.bi,h.cz,u4,ut,ez,n,s,l,m,j,u9];linarith only[ζ,t,y,o,u1,x,u0,h.bi,h.cz,ut,ez,v5,n,s,l,u3,m,j];linarith only[ζ,t,y,o,u1,x,u0,h.bi,h.cz,u4,ut,ez,v5,n,s,l,m,j];linarith only[ζ,t,y,o,u1,x,u0,h.bi,h.cz,u4,ut,ez,erz,n,s,l,m,j];rcases h.ucM with j|j|j|j|⟨j,u9⟩|j|j|j;exact g0 Y1h 1 l j;exact p0 Y1n 0 u5 j;linarith only[ζ,t,y,o,x,d,u0,h.bi,h.cz,ut,ez,n,s,l,m,u2,v0,j];linarith only[ζ,t,y,o,u1,x,h.bi,h.cz,u4,ut,ez,erz,n,s,l,m,u2,j];linarith only[ζ,t,y,o,u1,x,d,u0,h.bi,h.cz,u4,ut,erz,n,s,l,m,u9];linarith only[ζ,t,y,o,u1,x,d,u0,h.bi,h.cz,ut,erz,n,s,l,u3,m,j];linarith only[ζ,t,y,o,u1,x,d,u0,h.bi,h.cz,u4,ut,erz,n,s,l,m,j];linarith only[ζ,t,y,o,u1,x,d,u0,h.bi,h.cz,u4,ut,erz,n,s,l,m,j];linarith only[ζ,t,y,o,u1,x,d,u0,h.bi,h.cz,ut,erz,n,s,l,u3,m,u2];rcases h.ucM with j|j|j|j|⟨j,u9⟩|j|j|j;exact g0 Y1h 1 l j;exact p0 Y1n 0 u5 j;linarith only[ζ,t,y,o,x,d,u0,h.bi,h.cz,ut,ez,n,s,l,u3,m,u2,j];linarith only[ζ,t,y,o,u1,x,h.bi,h.cz,u4,ut,ez,erz,n,s,l,u3,m,j];linarith only[ζ,t,y,o,u1,x,d,u0,h.bi,h.cz,u4,ut,erz,n,s,l,m,u9];linarith only[ζ,t,y,o,u1,x,d,u0,h.bi,h.cz,ut,erz,n,s,l,u3,m,j];linarith only[ζ,t,y,o,u1,x,d,u0,h.bi,h.cz,u4,ut,erz,n,s,l,m,j];linarith only[ζ,t,y,o,u1,x,d,u0,h.bi,h.cz,u4,ut,erz,n,s,l,m,j];rcases h.ucM with j|j|j|j|⟨j,u9⟩|j|j|j;exact g0 Y1h 1 l j;exact p0 Y1n 0 u5 j;linarith only[ζ,t,y,o,x,d,u0,h.bi,h.cz,ut,ez,n,s,l,u3,m,u2,j];linarith only[ζ,t,y,o,u1,x,h.bi,h.cz,u4,ut,ez,erz,n,s,l,m,u2,j];linarith only[ζ,t,y,o,u1,x,d,u0,h.bi,h.cz,u4,ut,erz,n,s,l,m,u9];linarith only[ζ,t,y,o,u1,x,d,u0,h.bi,h.cz,ut,erz,n,s,l,u3,m,j];linarith only[ζ,t,y,o,u1,x,d,u0,h.bi,h.cz,u4,ut,erz,n,s,l,m,j];linarith only[ζ,t,y,o,u1,x,d,u0,h.bi,h.cz,u4,ut,erz,n,s,l,m,j];linarith only[ζ,t,y,o,x,d,u0,h.bi,u4,ut,ez,n,s,u7,l,u3,m,v3]
    ·rcases fee73 with ⟨u6,m⟩|⟨u6,m,v3⟩;linarith only[ζ,t,y,o,u1,x,d,u0,h.bi,h.cz,ut,erz,n,s,l,u8,u3,m];linarith only[ζ,t,y,o,u1,x,d,u0,h.bi,ut,erz,n,s,l,u8,u3,m,v3]
    ·rcases fee73 with ⟨u6,m⟩|⟨u6,m,v3⟩;rcases h.zero67 with u2|u2|u2|⟨u2,v0⟩|u2|u2|u2;exact g0 Y1h 1 l u2;exact p0 Y1n 0 u5 u2;rcases h.ucM with j|j|j|j|⟨j,u9⟩|j|j|j;exact g0 Y1h 1 l j;exact p0 Y1n 0 u5 j;linarith only[ζ,t,y,o,u1,u0,h.bi,h.cz,ut,ez,ezr,n,s,l,u3,m,u2,j];linarith only[ζ,t,y,o,u1,x,h.bi,h.cz,u4,ut,ez,erz,n,s,l,u3,m,j];linarith only[ζ,t,y,o,u1,x,u0,h.bi,h.cz,u4,ut,ez,n,s,l,m,j,u9];linarith only[ζ,t,y,o,u1,x,u0,h.bi,h.cz,ut,ez,erz,n,s,l,u3,m,j];linarith only[ζ,t,y,o,u1,x,u0,h.bi,h.cz,u4,ut,ez,erz,n,s,l,m,j];linarith only[ζ,t,y,o,u1,x,u0,h.bi,h.cz,u4,ut,ez,erz,n,s,l,m,j];rcases h.ucM with j|j|j|j|⟨j,u9⟩|j|j|j;exact g0 Y1h 1 l j;exact p0 Y1n 0 u5 j;linarith only[ζ,t,y,o,x,d,u0,h.bi,h.cz,ut,ez,n,s,l,u3,m,v0,j];linarith only[ζ,t,y,o,u1,x,h.bi,h.cz,u4,ut,ez,erz,n,s,l,m,u2,j];linarith only[ζ,t,y,o,x,d,u0,h.bi,h.cz,u4,ut,ez,v5,n,s,l,m,u9];linarith only[ζ,t,y,o,u1,x,d,u0,h.bi,h.cz,ut,v5,n,s,l,u3,m,j];linarith only[ζ,t,y,o,x,d,u0,h.bi,h.cz,u4,ut,ez,v5,n,s,l,m,j];linarith only[ζ,t,y,o,u1,x,d,u0,h.bi,h.cz,u4,ut,erz,n,s,l,m,j];linarith only[ζ,t,y,o,u1,x,d,u0,h.bi,h.cz,ut,v5,n,s,l,u3,m,u2];rcases h.ucM with j|j|j|j|⟨j,u9⟩|j|j|j;exact g0 Y1h 1 l j;exact p0 Y1n 0 u5 j;linarith only[ζ,t,y,o,x,d,u0,h.bi,h.cz,ut,ez,n,s,l,u3,m,u2,j];linarith only[ζ,t,y,o,u1,x,h.bi,h.cz,u4,ut,ez,erz,n,s,l,m,u2,j];linarith only[ζ,t,y,o,x,d,u0,h.bi,h.cz,u4,ut,ez,v5,n,s,l,m,u9];linarith only[ζ,t,y,o,u1,x,d,u0,h.bi,h.cz,ut,v5,n,s,l,u3,m,j];linarith only[ζ,t,y,o,x,d,u0,h.bi,h.cz,u4,ut,ez,v5,n,s,l,m,j];linarith only[ζ,t,y,o,u1,x,d,u0,h.bi,h.cz,u4,ut,erz,n,s,l,m,j];rcases h.ucM with j|j|j|j|⟨j,u9⟩|j|j|j;exact g0 Y1h 1 l j;exact p0 Y1n 0 u5 j;linarith only[ζ,t,y,o,x,d,u0,h.bi,h.cz,ut,ez,n,s,l,u3,m,u2,j];linarith only[ζ,t,y,o,u1,x,h.bi,h.cz,u4,ut,ez,erz,n,s,l,m,u2,j];linarith only[ζ,t,y,o,x,d,u0,h.bi,h.cz,u4,ut,ez,n,s,l,m,j,u9];linarith only[ζ,t,y,o,u1,x,d,u0,h.bi,h.cz,ut,erz,n,s,l,u3,m,j];linarith only[ζ,t,y,o,u1,x,d,u0,h.bi,h.cz,u4,ut,erz,n,s,l,m,j];linarith only[ζ,t,y,o,u1,x,d,u0,h.bi,h.cz,u4,ut,erz,n,s,l,m,j];linarith only[ζ,t,y,o,x,d,u0,h.bi,u4,ut,ez,n,s,u7,l,u3,m,v3]
    ·rcases fee73 with ⟨u6,m⟩|⟨u6,m,v3⟩;rcases h.zero67 with u2|u2|u2|⟨u2,v0⟩|u2|u2|u2;exact g0 Y1h 1 l u2;exact p0 Y1n 0 u5 u2;rcases h.ucM with j|j|j|j|⟨j,u9⟩|j|j|j;exact g0 Y1h 1 l j;exact p0 Y1n 0 u5 j;linarith only[ζ,t,y,o,u1,u0,h.bi,h.cz,ut,ez,ezr,n,s,l,u3,m,u2,j];linarith only[ζ,t,y,o,u1,x,h.bi,h.cz,u4,ut,ez,erz,n,s,l,u3,m,j];linarith only[ζ,t,y,o,u1,x,u0,h.bi,h.cz,u4,ut,ez,n,s,l,m,j,u9];linarith only[ζ,t,y,o,u1,x,u0,h.bi,h.cz,ut,ez,erz,n,s,l,u3,m,j];linarith only[ζ,t,y,o,u1,x,u0,h.bi,h.cz,u4,ut,ez,erz,n,s,l,m,j];linarith only[ζ,t,y,o,u1,x,u0,h.bi,h.cz,u4,ut,ez,erz,n,s,l,m,j];rcases h.ucM with j|j|j|j|⟨j,u9⟩|j|j|j;exact g0 Y1h 1 l j;exact p0 Y1n 0 u5 j;linarith only[ζ,t,y,o,x,d,u0,h.bi,h.cz,ut,ez,n,s,l,u3,m,v0,j];linarith only[ζ,t,y,o,u1,x,h.bi,h.cz,u4,ut,ez,erz,n,s,l,m,u2,j];linarith only[ζ,t,y,o,x,d,u0,h.bi,h.cz,u4,ut,ez,n,s,l,m,j,u9];linarith only[ζ,t,y,o,u1,x,d,u0,h.bi,h.cz,ut,erz,n,s,l,u3,m,j];linarith only[ζ,t,y,o,u1,x,d,u0,h.bi,h.cz,u4,ut,erz,n,s,l,m,j];linarith only[ζ,t,y,o,u1,x,d,u0,h.bi,h.cz,u4,ut,erz,n,s,l,m,j];linarith only[ζ,t,y,o,u1,x,d,u0,h.bi,h.cz,ut,erz,n,s,l,u3,m,u2];rcases h.ucM with j|j|j|j|⟨j,u9⟩|j|j|j;exact g0 Y1h 1 l j;exact p0 Y1n 0 u5 j;linarith only[ζ,t,y,o,x,d,u0,h.bi,h.cz,ut,ez,n,s,l,u3,m,u2,j];linarith only[ζ,t,y,o,u1,x,h.bi,h.cz,u4,ut,ez,erz,n,s,l,m,u2,j];linarith only[ζ,t,y,o,x,d,u0,h.bi,h.cz,u4,ut,ez,n,s,l,m,j,u9];linarith only[ζ,t,y,o,u1,x,d,u0,h.bi,h.cz,ut,erz,n,s,l,u3,m,j];linarith only[ζ,t,y,o,x,d,u0,h.bi,h.cz,u4,ut,ez,v5,n,s,l,m,j];linarith only[ζ,t,y,o,u1,x,d,u0,h.bi,h.cz,u4,ut,erz,n,s,l,m,j];rcases h.ucM with j|j|j|j|⟨j,u9⟩|j|j|j;exact g0 Y1h 1 l j;exact p0 Y1n 0 u5 j;linarith only[ζ,t,y,o,x,d,u0,h.bi,h.cz,ut,ez,n,s,l,u3,m,u2,j];linarith only[ζ,t,y,o,u1,x,h.bi,h.cz,u4,ut,ez,erz,n,s,l,m,u2,j];linarith only[ζ,t,y,o,x,d,u0,h.bi,h.cz,u4,ut,ez,n,s,l,m,j,u9];linarith only[ζ,t,y,o,u1,x,d,u0,h.bi,h.cz,ut,erz,n,s,l,u3,m,j];linarith only[ζ,t,y,o,u1,x,d,u0,h.bi,h.cz,u4,ut,erz,n,s,l,m,j];linarith only[ζ,t,y,o,u1,x,d,u0,h.bi,h.cz,u4,ut,erz,n,s,l,m,j];linarith only[ζ,t,y,o,x,d,u0,h.bi,u4,ut,ez,n,s,u7,l,u3,m,v3]
  ·have fee73:=uih (by decide) n mix
   try simp only[ubq,auxSpec] at fee73
   rcases h.noGPay with u7|⟨u7,v1⟩|u7
   ·linarith only[u1,x,d,h.b0,h.so,az,v5,n,u7]
   ·rcases h.cash67 with l|⟨l,u5⟩
    ·exact g0 Y1h 0 u7 l
    ·rcases fee73 with ⟨u6,m⟩
     ·linarith only[ζ,t,y,o,u1,x,d,u0,h.bi,h.cz,y2,av,ezr,erz,n,s,u5,m]
   ·rcases h.ucJ with ⟨l,u5⟩|⟨l,u5⟩|⟨l,u5,u8,u3⟩|⟨l,u5,u8,u3⟩|⟨l,u5,u8,u3⟩|⟨l,u5,u8,u3⟩|⟨l,u5,u8,u3⟩
    ·rcases h.cash67 with u6|⟨u6,m⟩
     ·exact g0 Y1h 0 l u6
     ·rcases fee73 with ⟨u2,v0⟩
      ·linarith only[ζ,t,y,o,u1,x,d,h.bi,h.cz,av,ezr,erz,az,n,s,u7,m,v0]
    ·rcases fee73 with ⟨u6,m⟩
     ·linarith only[ζ,t,y,o,x,d,h.bi,h.cz,u4,re,ut,ez,n,s,u7,l,u5,m]
    ·rcases fee73 with ⟨u6,m⟩
     ·linarith only[ζ,t,y,o,u1,x,d,h.bi,h.cz,u4,ut,erz,n,s,u7,l,u3,m]
    ·rcases fee73 with ⟨u6,m⟩
     ·linarith only[ζ,t,y,o,x,d,u0,h.bi,h.cz,u4,ut,ez,n,s,u7,l,u3,m]
    ·rcases fee73 with ⟨u6,m⟩
     ·linarith only[ζ,t,y,o,u1,x,d,u0,h.bi,h.cz,ut,erz,n,s,l,u8,u3,m]
    ·rcases fee73 with ⟨u6,m⟩
     ·linarith only[ζ,t,y,o,x,d,u0,h.bi,h.cz,u4,ut,ez,n,s,u7,l,u3,m]
    ·rcases fee73 with ⟨u6,m⟩
     ·linarith only[ζ,t,y,o,x,d,u0,h.bi,h.cz,u4,ut,ez,n,s,u7,l,u3,m]
  ·have fee73:=uiS (by decide) n mix
   try simp only[ubq,auxSpec] at fee73
   rcases h.noGPay with u7|⟨u7,v1⟩|u7
   ·linarith only[u1,x,d,h.b0,h.so,az,v5,n,u7]
   ·rcases h.cash67 with l|⟨l,u5⟩
    ·exact g0 Y1h 0 u7 l
    ·rcases fee73 with ⟨u6,m⟩
     ·linarith only[ζ,t,y,o,u1,x,d,u0,h.bi,h.cz,y2,av,ezr,erz,n,s,u5,m]
   ·rcases h.ucJ with ⟨l,u5⟩|⟨l,u5⟩|⟨l,u5,u8,u3⟩|⟨l,u5,u8,u3⟩|⟨l,u5,u8,u3⟩|⟨l,u5,u8,u3⟩|⟨l,u5,u8,u3⟩
    ·rcases h.cash67 with u6|⟨u6,m⟩
     ·exact g0 Y1h 0 l u6
     ·rcases fee73 with ⟨u2,v0⟩
      ·linarith only[ζ,t,y,o,u1,x,d,h.bi,h.cz,av,ezr,erz,az,n,s,u7,m,v0]
    ·rcases fee73 with ⟨u6,m⟩
     ·linarith only[ζ,t,y,o,x,d,h.bi,h.cz,u4,re,ut,ez,n,s,u7,l,u5,m]
    ·rcases fee73 with ⟨u6,m⟩
     ·linarith only[ζ,t,y,o,u1,x,d,h.bi,h.cz,u4,ut,erz,n,s,u7,l,u3,m]
    ·rcases fee73 with ⟨u6,m⟩
     ·linarith only[ζ,t,y,o,x,d,u0,h.bi,h.cz,u4,ut,ez,n,s,u7,l,u3,m]
    ·rcases fee73 with ⟨u6,m⟩
     ·linarith only[ζ,t,y,o,u1,x,d,u0,h.bi,h.cz,ut,erz,n,s,l,u8,u3,m]
    ·rcases fee73 with ⟨u6,m⟩
     ·linarith only[ζ,t,y,o,x,d,u0,h.bi,h.cz,u4,ut,ez,n,s,u7,l,u3,m]
    ·rcases fee73 with ⟨u6,m⟩
     ·linarith only[ζ,t,y,o,x,d,u0,h.bi,h.cz,u4,ut,ez,n,s,u7,l,u3,m]
  ·have fee73:=ums (by decide) n mix
   try simp only[ubq,auxSpec] at fee73
   rcases fee73 with ⟨u7,v1,v4⟩|⟨u7,v1,v4⟩|⟨u7,v1⟩
   ·rcases h.cash67 with l|⟨l,u5⟩
    ·obtain u6|u6:=h.byR74 127
     ·exact q1 Y1o 0 x ez kwz n u6
     ·rcases h.neg hz with u2|⟨u2,v0⟩
      ·rcases h.vCases with j|⟨j,u9,y5,y3,y4,y0⟩
       ·linarith only[ζ,t,y,u1,d,h.bi,h.so,h.cz,v2,ut,s,u7,v1,v4,l,u6,j]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
        linarith only[ζ,t,y,v9,h.bi,h.cz,v2,y1,n,s,v1,v4,u2,j,y3,y0,ve]
      ·rcases h.vCases with j|⟨j,u9,y5,y3,y4,y0⟩
       ·linarith only[ζ,t,y,u1,v9,h.bi,h.cz,v2,ut,s,u7,v1,v4,l,u6,u2,j]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
        linarith only[ζ,t,y,d,h.bi,h.cz,v2,y1,kz,n,s,v1,v4,v0,j,y0,ve]
    ·rcases h.uCases with u6|⟨u6,m,v3,y8,y9⟩
     ·obtain u2|u2:=h.byR74 127
      ·exact q1 Y1o 0 x ez kwz n u2
      ·rcases h.vCases with j|⟨j,u9,y5,y3,y4,y0⟩
       ·linarith only[ζ,t,y,u1,h.bi,h.so,h.cz,v2,ez,s,u7,v1,v4,l,u6,u2,j]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
        exact g0 Y1h 0 l y4
     ·rcases h.neg hz with u2|⟨u2,v0⟩;obtain j|j:=h.byT74 2;linarith only[ζ,t,y,h.q.he.2,h.bi,h.cz,v2,uv,uk,ez,n,s,v1,v4,u5,u6,v3,j];linarith only[ζ,t,y,x,d,h.bi,h.cz,v2,uk,ez,n,s,v1,v4,u6,u2,j];obtain j|j:=h.byR74 127;exact q1 Y1o 0 x ez kwz n j;linarith only[ζ,t,y,u1,v9,h.bi,h.cz,v2,uv,s,u7,v1,v4,u5,u6,v3,u2,j]
   ·linarith only[ζ,t,y,o,x,d,h.bi,v2,um,ut,uk,ez,kwz,n,s,v1,v4]
   ·linarith only[ζ,t,y,o,x,d,h.bi,h.cz,v2,um,ut,uk,ez,kwz,s,u7,v1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.he.2
  have s:=h.q.hv.2
  have t:=h.q.hX
  have o:=h.pay.pos
  have d:=h.q.hv.1
  have u7:=h.q.hL
  have u8:=h.pay.pole.1
  have v3:=h.q.ha
  have v7:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨l,u0⟩|⟨l,u0⟩|⟨l,u0,u2⟩|⟨l,u0,u2⟩|⟨l,u0⟩
  ·have fee73:=uib.low mix l
   rcases hf with j|j
   ·rcases fee73 with ⟨y,v2⟩
    ·linarith only[ζ,u7,t,n,d,s,h.bi,h.cz,v7,um,ut,av,uk,cm,hg,lf,u0,j,v2]
   ·rcases fee73 with ⟨y,v2⟩
    ·linarith only[ζ,u7,t,n,d,s,v3,h.bi,h.so,h.cz,o,u8,av,cm,hg,l,u0,j,v2]
  ·have fee73:=uib.one mix l (by decide)
   rcases hf with j|j
   ·rcases h.far1 hg more l with y|y
    ·rcases fee73 with ⟨m,u3,v5⟩
     ·linarith only[ζ,u7,n,d,s,h.bi,h.so,h.cz,o,um,ut,cm,hg,l,u0,j,y,v5]
    ·rcases h.bucket hg with m|⟨m,u3⟩|⟨m,u3⟩|⟨m,u3⟩
     ·exact g0 Y1h 2 y m
     ·rcases fee73 with ⟨u5,v0,u6⟩
      ·linarith only[ζ,u7,t,n,d,s,h.bi,h.so,h.cz,o,um,ut,l,u0,j,y,u3,u6]
     ·rcases fee73 with ⟨u5,v0,u6⟩
      ·linarith only[ζ,u7,t,n,d,s,h.bi,h.so,h.cz,o,um,ut,l,u0,j,m,u3,u6]
     ·rcases fee73 with ⟨u5,v0,u6⟩
      ·linarith only[ζ,u7,t,n,d,s,h.bi,h.so,h.cz,o,um,ut,l,u0,j,m,u3,u6]
   ·rcases h.far1 hg more l with y|y
    ·rcases fee73 with ⟨m,u3,v5⟩
     ·linarith only[ζ,u7,n,d,s,v3,h.bi,h.so,h.cz,o,u8,av,cm,hg,l,u0,j,y,v5]
    ·rcases h.bucket hg with m|⟨m,u3⟩|⟨m,u3⟩|⟨m,u3⟩
     ·exact g0 Y1h 2 y m
     ·rcases fee73 with ⟨u5,v0,u6⟩
      ·linarith only[ζ,u7,t,n,d,s,v3,h.bi,h.so,h.cz,o,u8,av,l,u0,j,y,u3,u6]
     ·rcases fee73 with ⟨u5,v0,u6⟩
      ·linarith only[ζ,u7,t,n,d,s,v3,h.bi,h.so,h.cz,o,u8,av,l,u0,j,m,u3,u6]
     ·rcases fee73 with ⟨u5,v0,u6⟩
      ·linarith only[ζ,u7,t,n,d,s,v3,h.bi,h.so,h.cz,o,u8,av,l,u0,j,m,u3,u6]
  ·have fee73:=uib.middle mix l (by decide) hp
   rcases id hp with j|⟨j,u1⟩|j;exact p0 Y1n 1 l j;rcases fee73 with ⟨y,v2,u9⟩|⟨y,v2⟩;rcases hf with m|m;linarith only[ζ,t,n,d,s,h.bi,h.so,h.cz,o,um,ut,cm,hg,l,u2,u1,u9,m];rcases h.vCases with u5|⟨u5,v0,u6,v9,y1,v4⟩;rcases h.uCases with v1|⟨v1,y0,v8,y2,y3⟩;rcases h.bucket hg with x|⟨x,u4⟩|⟨x,u4⟩|⟨x,u4⟩;linarith only[ζ,h.q.hc,t,h.bi,h.cz,o,u8,ie,ef,gr,her,l,u2,u1,u9,u5,v1,x];linarith only[ζ,t,n,d,s,v3,h.bi,h.so,h.cz,o,u8,u2,j,u1,u9,m,v1,x,u4];linarith only[ζ,t,n,d,s,v3,h.bi,h.so,h.cz,o,u8,u2,j,u1,u9,m,v1,x,u4];linarith only[ζ,t,n,d,s,v3,h.bi,h.so,h.cz,o,u8,u2,j,u1,u9,m,v1,x,u4];rcases h.cash67 with x|⟨x,u4⟩;exact g0 Y1h 0 y0 x;obtain v6|v6:=step53 r 1025;linarith only[hg,hw,m,v8,v6];linarith only[ζ,t,n,d,s,h.bi,h.so,h.cz,o,um,cm,l,u2,u1,u9,m,v8,u4,v6];obtain v1|v1:=step53 r 1025;linarith only[hg,j,m,v0,v9,v1];rcases h.bucket hg with x|⟨x,u4⟩|⟨x,u4⟩|⟨x,u4⟩;linarith only[ζ,h.q.hc,t,n,s,h.bi,h.so,h.cz,o,u8,l,u2,u1,u9,u5,v4,v1,x];linarith only[ζ,t,n,s,h.bi,h.so,h.cz,o,u8,u2,j,u1,u9,m,u5,v0,v4,x,u4];linarith only[ζ,t,n,s,h.bi,h.so,h.cz,o,u8,u2,j,u1,u9,m,u5,v0,v4,x,u4];linarith only[ζ,t,n,s,h.bi,h.so,h.cz,o,u8,u2,j,u1,u9,m,u5,v0,v4,x,u4];exact p0 Y1n 2 j y;rcases fee73 with ⟨y,v2,u9⟩|⟨y,v2⟩;exact p0 Y1n 3 j y;linarith only[ζ,u7,t,n,d,s,h.bi,h.cz,v7,um,ut,av,cm,gr,her,hw,u2,j,v2]
  ·have fee73:=uib.high mix l (by decide) (by decide)
   rcases fee73 with ⟨j,u1⟩
   ·linarith only[ζ,u7,t,n,d,s,h.bi,h.cz,v7,um,ut,av,cm,gr,her,hw,l,u2,u1]
  ·have fee73:=uib.high mix l (by decide) (by decide)
   rcases fee73 with ⟨j,u1⟩
   ·linarith only[ζ,u7,t,n,d,s,h.bi,h.cz,v7,um,ut,av,cm,gr,her,hw,l,u0,u1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.pay.pos
  have x:=h.q.hv.2
  have o:=h.q.he.2
  have u2:=h.q.hv.1
  have u3:=h.q.hc
  have u7:=h.pay.pole.1
  have v2:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=unO (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[ubq,auxSpec,Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with j|j
    ·have s:=j
     obtain ⟨n,v4⟩:=mixCell
     linarith only[ζ,u3,o,u2,x,v2,h.bi,h.so,h.cz,m,u7,av,hg,hk,hL,hX,wax1,j,n,v4]
    ·rcases uca nuq with s|⟨s,u0⟩
     ·have n:=j
      obtain ⟨l,d⟩:=mixCell
      linarith only[ζ,u3,o,u2,x,h.bi,h.so,h.cz,m,um,ut,hg,hk,hL,hX,wax1,j,l,d]
     ·have n:=j
      obtain ⟨l,d⟩:=mixCell
      linarith only[hg,u0,l]
   ·rcases nu with j|j
    ·have s:=j
     obtain ⟨n,v4,u6,v6⟩:=mixCell
     linarith only[ζ,u3,o,u2,x,v2,h.bi,h.so,h.cz,m,u7,av,hg,hk,wax1,wax2,wax3,j,n,v6]
    ·rcases uca nuq with s|⟨s,u0⟩
     ·have n:=j
      obtain ⟨l,d,v5,v3⟩:=mixCell
      linarith only[ζ,u3,o,u2,x,h.bi,h.so,h.cz,m,um,ut,hg,hk,wax1,wax2,wax3,j,l,v3]
     ·have n:=j
      obtain ⟨l,d,v5,v3⟩:=mixCell
      linarith only[hg,u0,l]
   ·rcases nu with j|j
    ·have s:=j
     obtain ⟨n,v4,u6,v6⟩:=mixCell
     linarith only[ζ,u3,o,u2,x,v2,h.bi,h.so,h.cz,m,u7,av,hg,hk,wax1,wax2,wax3,j,n,v6]
    ·rcases uca nuq with s|⟨s,u0⟩
     ·have n:=j
      obtain ⟨l,d,v5,v3⟩:=mixCell
      linarith only[ζ,u3,o,u2,x,h.bi,h.so,h.cz,m,um,ut,hk,g0x0,wax1,wax2,wax3,j,s,v3]
     ·have n:=j
      obtain ⟨l,d,v5,v3⟩:=mixCell
      linarith only[hg,u0,l]
   ·rcases nu with j|j
    ·have s:=j
     obtain ⟨n,v4,u6⟩:=mixCell
     linarith only[ζ,u3,o,u2,x,v2,h.bi,h.so,h.cz,m,u7,re,av,hg,hk,lmu,xmu,wax2,j,u6]
    ·have s:=j
     obtain ⟨n,v4,u6⟩:=mixCell
     rcases h.vCases with l|⟨l,d,v5,v3,y6,v9⟩
     ·rcases uca nuq with u4|⟨u4,u8⟩
      ·linarith only[ζ,u3,o,u2,x,h.bi,h.so,h.cz,m,um,ut,hk,g0x0,wax0,wax1,wax2,j,u6,u4]
      ·have u9:=u4
       have y0:=u8
       rcases h.cash67 with v0|⟨v0,v7⟩;linarith only[ζ,u3,h.q.hr,h.q.hK,h.bi,h.cz,m,re,ut,ie,hk,g0x0,wax0,wax1,wax2,u6,l,v0];rcases h.uCases with u5|⟨u5,y1,v8,y3,y4⟩;linarith only[ζ,u3,h.q.hi,h.q.hK,h.bi,h.cz,m,re,ie,hk,g0x0,wax0,wax1,wax2,u6,l,v0,u5];obtain v1|v1:=step53 T 7;obtain u1|u1:=h.byT74 1;linarith only[ζ,u3,o,x,h.bi,h.cz,m,uk,hk,g0x0,wax0,wax1,wax2,u6,l,v7,u5,v8,u1];linarith only[u5,v1,u1];obtain u1|u1:=h.byT74 1;linarith only[um,v1,u1];linarith only[ζ,u3,o,u2,x,h.bi,h.cz,m,uk,ur,hk,g0x0,wax0,wax1,wax2,u6,u5,u1]
     ·have vr:=hv l
      linarith only[ζ,u3,o,x,h.bi,h.so,h.cz,m,u7,hk,g0x0,wax0,wax1,wax2,u6,l,v9,vr]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by clear ζ;omega)
   simp only[ubq,auxSpec] at y2
   have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain j|j:=nu2
   ·rcases nu with s|s;linarith only[ζ,o,u2,x,v2,h.bi,h.so,h.cz,m,u7,av,cm,hk,hX,lmu2,xmu2,g0x0,y2,y,j,s];linarith only[ζ,o,u2,x,v2,h.bi,h.so,h.cz,m,u7,av,cm,hk,lmu2,xmu2,lmu,g0x0,y2,y,j,s]
   ·rcases uca nuq2 with s|⟨s,u0⟩
    ·rcases nu with n|n;linarith only[ζ,o,u2,x,v2,h.bi,h.so,h.cz,m,u7,av,cm,hk,lmu,xmu,g0x0,y2,y,j,s,n];linarith only[ζ,o,u2,x,h.bi,h.so,h.cz,m,um,ut,cm,hk,lmu2,xmu2,g0x0,y2,y,j,s,n]
    ·rcases nu with n|n
     ·linarith only[ζ,o,u2,x,v2,h.bi,h.so,h.cz,m,u7,re,av,cm,hk,lmu,xmu,g0x0,y2,y,u0,n]
     ·rcases h.bucket hg with l|⟨l,d⟩|⟨l,d⟩|⟨l,d⟩
      ·exact g0 Y1h 2 g0x0 l
      ·linarith only[ζ,x,h.bi,h.cz,m,re,ut,uk,ur,ue,ie,hk,xmu2,g0x0,y2,y,s,u0,n,d]
      ·rcases uca nuq with u4|⟨u4,u8⟩
       ·linarith only[ζ,o,u2,x,h.bi,h.so,h.cz,m,um,ut,hk,xmu2,y2,y,s,u0,n,l,d,u4]
       ·rcases h.vCases with u9|⟨u9,y0,y7,y8,y9,y5⟩
        ·rcases h.cash67 with v0|⟨v0,v7⟩;linarith only[ζ,h.q.hr,h.q.hK,h.bi,h.cz,m,re,ut,ie,hk,xmu,y2,y,u0,l,d,u4,u8,u9,v0];rcases h.uCases with u5|⟨u5,y1,v8,y3,y4⟩;linarith only[ζ,h.q.hi,h.q.hK,h.bi,h.cz,m,re,ie,hk,xmu,y2,y,u0,l,d,u4,u8,u9,v0,u5];obtain v1|v1:=step53 T 7;obtain u1|u1:=h.byT74 1;linarith only[ζ,o,x,h.bi,h.cz,m,uk,hk,xmu,y2,y,u0,l,d,u4,u8,u9,v7,u5,v8,u1];linarith only[u5,v1,u1];obtain u1|u1:=h.byT74 1;linarith only[um,v1,u1];linarith only[ζ,o,u2,x,h.bi,h.cz,m,uk,ur,hk,xmu,y2,y,u0,l,d,u4,u8,u5,u1]
        ·have vr:=hv u9
         linarith only[ζ,o,x,h.bi,h.so,h.cz,m,u7,hk,xmu,y2,y,u0,l,d,u4,u8,u9,y5,vr]
      ·linarith only[ζ,x,h.bi,h.cz,m,re,ut,uk,ur,ue,cm,ie,hk,xmu2,y2,y,s,u0,n,d]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have s:=h.q.hv.1
  have o:=h.q.hv.2
  have u0:=h.q.hc
  have u1:=h.q.he.2
  have u2:=h.q.hX
  have u4:=h.q.hL
  have u7:=h.q.ha
  have v0:=h.pay.pos
  have v1:=h.pay.pole.1
  have v5:=high.w2
  have y0:=h.pay.floor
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
   ·linarith only[s,o,u7,h.b0,h.so,hg,hw,m,wax0]
   ·linarith only[s,o,u7,h.b0,h.so,hg,hw,m,wax0]
   ·rcases fee73 with ⟨j,l,d⟩
    ·obtain n|n:=step53 r 1023;linarith only[s,o,u7,h.b0,h.so,hg,m,wax0,n];rcases h.uCases with u3|⟨u3,u8,u9,v6,v7⟩;linarith only[ζ,u0,u2,u1,s,o,h.so,h.cz,v0,v1,hw,g0x0,wax0,wax1,wax2,d,n,u3];linarith only[s,o,h.b0,h.so,hg,hw,m,wax0,u9]
   ·rcases fee73 with ⟨j,l⟩
    ·linarith only[ζ,u0,u4,u2,u1,s,o,u7,h.bi,h.cz,v0,v1,av,hg,la,m,wax0,wax1,l]
   ·rcases fee73 with ⟨j,l,d,t⟩
    ·linarith only[ζ,u0,u1,s,o,u7,h.bi,h.cz,v0,v1,av,hg,la,m,wax0,wax1,wax2,wax3,t]
   ·rcases fee73 with ⟨j,l,d⟩
    ·obtain n|n:=step53 r 716;linarith only[s,o,u7,h.b0,h.so,hg,m,wax0,n];rcases h.uCases with u3|⟨u3,u8,u9,v6,v7⟩;rcases h.vCases with u5|⟨u5,y1,y6,y8,y9,w0⟩;linarith only[ζ,u0,u4,u1,h.bi,h.cz,v0,v1,ie,la,m,g0x0,wax0,wax1,wax2,d,n,u3,u5];linarith only[ζ,u0,u4,u1,o,h.bi,h.so,h.cz,v0,v1,hg,m,wax0,wax1,wax2,d,u3,u5,y1];linarith only[ζ,u0,u4,u1,s,o,h.bi,h.so,h.cz,v0,um,hg,m,wax0,wax1,wax2,d,u8,u9]
   ·rcases h.ubv high with ⟨j,l⟩|⟨j,l,d,t⟩|⟨j,l,d,t⟩|⟨j,l,d,t,v4⟩|⟨j,l,d,t,v4⟩
    ·rcases h.cash67 with n|⟨n,x⟩
     ·exact g0 Y1h 0 j n
     ·rcases fee73 with ⟨u3,u8,u9,_⟩
      ·obtain u5|u5:=h.byR74 340;exact q1 Y1o 1 u1 s o u7 hg lm u5;rcases h.uCases with v3|⟨v3,v8,v9,y3,y4⟩;linarith only[ζ,u0,u2,s,o,h.bi,h.cz,y0,ie,lm,m,g0x0,wax0,wax1,wax2,x,u9,u5,v3];obtain v2|v2:=h.byR74 341;exact q1 Y1o 2 u1 s o hg lm v9 v2;linarith only[ζ,u0,u2,s,o,h.bi,h.cz,y0,um,ie,m,high.w5,g0x0,wax0,wax1,wax2,x,u9,v2]
    ·rcases fee73 with ⟨n,x,u6,_⟩
     ·obtain u3|u3:=h.byR74 340;exact q1 Y1o 1 u1 s o u7 hg lm u3;obtain u5|u5:=step53 p 3358;linarith only[ζ,u0,u2,s,o,h.bi,h.cz,ut,m,g0x0,wax0,wax1,wax2,j,l,d,t,u6,u5];rcases h.vCases with v3|⟨v3,v8,v9,y3,y4,y5⟩;obtain v2|v2:=step53 a 0;linarith only[ζ,u0,u2,s,h.bi,h.cz,ut,ie,m,g0x0,wax0,wax1,wax2,j,l,t,u6,u3,v2];linarith only[ζ,u0,u2,u1,h.bi,h.cz,ut,m,g0x0,wax0,wax1,wax2,j,l,d,u6,u5,v3,v2];linarith only[ζ,u0,u2,u1,o,h.bi,h.cz,v1,m,v5,g0x0,wax0,wax1,wax2,t,u6,v3,v8,y5]
    ·rcases fee73 with ⟨n,x,u6,_⟩
     ·rcases h.vCases with u3|⟨u3,u8,u9,v6,v7,w1⟩;linarith only[ζ,u0,u2,u1,h.bi,h.cz,ut,lm,m,high.w5,g0x0,wax0,wax1,wax2,j,l,t,u6,u3];exact q1 Y1o 3 u1 h.q.hi v5 d u3 u8
    ·rcases fee73 with ⟨n,x,u6,_⟩
     ·linarith only[ζ,u0,u2,s,o,h.bi,h.cz,ut,ie,lm,m,g0x0,wax0,wax1,wax2,j,l,t,u6]
    ·rcases fee73 with ⟨n,x,u6,_⟩
     ·linarith only[ζ,u0,u2,u1,s,h.bi,h.cz,ut,ie,lm,m,g0x0,wax0,wax1,wax2,j,l,t,u6]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨j,l⟩|⟨j,l,d,t⟩|⟨j,l,d,t⟩|⟨j,l,d,t,v4⟩|⟨j,l,d,t,v4⟩
     ·rcases h.cash67 with n|⟨n,x⟩
      ·exact g0 Y1h 0 j n
      ·rcases fee73 with ⟨u3,u8⟩
       ·linarith only[ζ,u0,u4,u2,u1,s,o,h.bi,h.cz,y0,av,lm,m,v5,g0x0,wax0,y7,x,u8]
     ·rcases fee73 with ⟨n,x⟩
      ·linarith only[ζ,u0,u4,u2,u1,s,o,h.bi,h.cz,ut,m,v5,g0x0,wax0,y7,j,d,t,x]
     ·rcases fee73 with ⟨n,x⟩
      ·linarith only[ζ,u0,u4,u2,u1,h.bi,h.cz,ut,ie,lm,m,high.w5,g0x0,wax0,y7,j,l,t,x]
     ·rcases fee73 with ⟨n,x⟩
      ·linarith only[ζ,u0,u4,u2,s,o,h.bi,h.cz,ut,ie,lm,m,g0x0,wax0,y7,j,l,t,x]
     ·rcases fee73 with ⟨n,x⟩
      ·linarith only[ζ,u0,u4,u2,u1,s,h.bi,h.cz,ut,ie,lm,m,g0x0,wax0,y7,j,l,t,x]
    ·rcases h.ubv high with ⟨j,l⟩|⟨j,l,d,t⟩|⟨j,l,d,t⟩|⟨j,l,d,t,v4⟩|⟨j,l,d,t,v4⟩
     ·rcases h.cash67 with n|⟨n,x⟩
      ·exact g0 Y1h 0 j n
      ·rcases fee73 with ⟨u3,u8⟩
       ·linarith only[ζ,u0,u4,u2,u1,s,o,h.bi,h.cz,y0,av,lm,m,v5,g0x0,wax1,ge8,x,u8]
     ·rcases fee73 with ⟨n,x⟩
      ·linarith only[ζ,u0,u4,u2,u1,s,o,h.bi,h.cz,ut,m,v5,g0x0,wax1,ge8,j,d,t,x]
     ·rcases fee73 with ⟨n,x⟩
      ·linarith only[ζ,u0,u4,u2,u1,h.bi,h.cz,ut,ie,lm,m,high.w5,g0x0,wax1,ge8,j,l,t,x]
     ·rcases fee73 with ⟨n,x⟩
      ·linarith only[ζ,u0,u4,u2,s,o,h.bi,h.cz,ut,ie,lm,m,g0x0,wax1,ge8,j,l,t,x]
     ·rcases fee73 with ⟨n,x⟩
      ·linarith only[ζ,u0,u4,u2,u1,s,h.bi,h.cz,ut,ie,lm,m,g0x0,wax1,ge8,j,l,t,x]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear ζ;omega)
   simp only[ubq,auxSpec] at y2
   linarith only[ζ,u4,u2,u1,s,o,u7,h.bi,h.cz,v0,v1,av,lm,la,m,g0x0,g0x1,y,y2]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear ζ;omega)
   simp only[ubq,auxSpec] at y2
   linarith only[ζ,u4,u2,u1,s,o,u7,h.bi,h.cz,v0,v1,av,lm,la,m,g0x0,g0x1,y,y2]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear ζ;omega)
   simp only[ubq,auxSpec] at y2
   linarith only[ζ,u4,u2,u1,s,o,u7,h.bi,h.cz,v0,v1,av,lm,la,m,g0x0,g0x1,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay71PriceProofG25663x262
