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
open ProximityPrize.SubmissionBinaryLower.FQ renaming f3 → r0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f6 → q1
open ProximityPrize.SubmissionBinaryLower.LPR



section ProofsLocalPay71PriceProofG25663x302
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
theorem uCgj:MixRules62 .aux 512 ⟨30000003000,30000003000,-29766848874,9071073438,18263654589,-27334712027,-385746893,0,3728324814,5000,818312003,1624133669,-16110779707,30000000100,1293133774,1683118477,32145581⟩ 373305664:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hc
  have t:=h.q.hL
  have y:=h.q.hX
  have o:=h.q.hv.1
  have d:=h.q.he.1
  have u2:=h.limit
  have u3:=h.pay.pole.1
  have u4:=h.q.hv.2
  have u6:=h.q.hr
  have v4:=h.q.he.2
  have v5:=h.q.hi
  have v9:=h.pay.pos
  have y1:=hz.hw
  have y5:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨m,n,y9,w0⟩|⟨m,n⟩|⟨m,n⟩|⟨m,n⟩|⟨m,n⟩
  ·have fee73:=uo5 (by decide) m mix
   try simp only[ubq,auxSpec] at fee73
   rcases fee73 with ⟨u8,v0,v2,y6⟩|⟨u8,v0,v2,y6,w2⟩;linarith only[ζ,s,v5,h.q.hs,h.cz,v9,u3,un,ue,ezr,erz,m,n,y9,w0,y6];linarith only[ζ,s,v5,h.q.hs,v9,u3,un,ue,ezr,erz,m,n,y9,w0,y6,w2]
  ·have fee73:=ukU (by decide) m mix
   try simp only[ubq,auxSpec] at fee73
   rcases h.noGPay with u8|⟨u8,v0⟩|u8
   ·linarith only[d,o,u4,h.b0,h.so,az,y1,m,u8]
   ·rcases h.cash67 with x|⟨x,u5⟩;exact g0 Yf 0 u8 x;rcases fee73 with ⟨u7,l⟩|⟨u7,l,v8⟩;linarith only[ζ,s,t,y,d,o,u4,u6,h.cz,y5,ezr,erz,az,m,n,u5,l];linarith only[ζ,s,t,y,d,o,u4,u6,y5,ezr,erz,az,m,n,u5,l,v8]
   ·rcases h.ucJ with ⟨x,u5⟩|⟨x,u5⟩|⟨x,u5,v1,u1⟩|⟨x,u5,v1,u1⟩|⟨x,u5,v1,u1⟩|⟨x,u5,v1,u1⟩|⟨x,u5,v1,u1⟩
    ·rcases h.cash67 with u7|⟨u7,l⟩;exact g0 Yf 0 x u7;rcases fee73 with ⟨u0,v6⟩|⟨u0,v6,y7⟩;linarith only[ζ,s,t,y,d,o,u4,u6,h.cz,ezr,erz,az,m,n,u8,l,v6];linarith only[ζ,s,t,y,d,o,u4,u6,ezr,erz,az,m,n,u8,l,v6,y7]
    ·rcases fee73 with ⟨u7,l⟩|⟨u7,l,v8⟩;linarith only[ζ,s,t,y,o,u4,h.cz,u2,u3,un,ez,ezr,m,n,u8,u5,l];linarith only[ζ,s,t,y,o,u4,u2,u3,un,ez,ezr,m,n,u8,u5,l,v8]
    ·rcases fee73 with ⟨u7,l⟩|⟨u7,l,v8⟩;rcases h.ucM with u0|u0|u0|u0|⟨u0,v6⟩|u0|u0|u0;exact g0 Yf 1 x u0;exact r0 Y1g 0 u5 u0;linarith only[ζ,s,t,y,o,h.cz,u3,un,ezr,erz,y1,m,n,v1,u1,l,u0];linarith only[ζ,s,t,y,d,o,u6,h.cz,u2,ut,ez,erz,m,n,x,l,u0];linarith only[ζ,s,t,y,d,u6,h.cz,u2,u3,un,ez,ezr,erz,m,n,l,u0];linarith only[ζ,s,t,y,d,o,u4,u6,h.cz,ut,erz,m,n,x,v1,l,u0];linarith only[ζ,s,t,y,d,o,u6,h.cz,u2,ut,ez,erz,m,n,x,l,u0];linarith only[ζ,s,t,y,d,o,u6,h.cz,u2,ut,ez,erz,m,n,x,l,u0];linarith only[ζ,s,t,y,d,o,u6,u2,ut,ez,erz,m,n,x,u1,l,v8]
    ·rcases fee73 with ⟨u7,l⟩|⟨u7,l,v8⟩;rcases h.zero66 with u0|u0|u0|u0;exact g0 Yf 1 x u0;exact r0 Y1g 0 u5 u0;rcases h.ucM with j|j|j|j|⟨j,v3⟩|j|j|j;exact g0 Yf 1 x j;exact r0 Y1g 0 u5 j;rcases h.zero67 with u9|u9|u9|⟨u9,v7⟩|u9|u9|u9;exact g0 Yf 1 x u9;exact r0 Y1g 0 u5 u9;linarith only[ζ,s,t,y,d,u6,h.cz,ut,erz,y1,m,n,x,u1,l,j,u9];linarith only[ζ,s,t,y,u6,h.cz,ut,ezr,erz,m,n,x,u1,l,u0,j,v7];linarith only[ζ,s,t,y,u6,h.cz,ut,ezr,erz,m,n,x,u1,l,u0,j,u9];linarith only[ζ,s,t,y,u6,h.cz,ut,ezr,erz,m,n,x,u1,l,u0,j,u9];linarith only[ζ,s,t,y,u6,h.cz,ut,ezr,erz,m,n,x,u1,l,u0,j,u9];linarith only[ζ,s,t,y,d,u4,u6,h.cz,u2,ut,erz,y1,m,n,x,l,j];linarith only[ζ,s,t,y,d,o,u4,u6,h.cz,u2,ut,erz,m,n,x,l,v3];linarith only[ζ,s,t,y,d,o,u4,u6,h.cz,ut,erz,m,n,x,u1,l,j];linarith only[ζ,s,t,y,d,o,u4,u6,h.cz,u2,ut,erz,m,n,x,l,j];linarith only[ζ,s,t,y,d,o,u4,u6,h.cz,u2,ut,erz,m,n,x,l,j];linarith only[ζ,s,t,y,v4,v5,o,h.cz,u3,un,ezr,erz,m,n,u1,l,u0];linarith only[ζ,s,t,y,v4,o,u2,u3,un,ez,ezr,erz,m,n,u1,l,v8]
    ·rcases fee73 with ⟨u7,l⟩|⟨u7,l,v8⟩;linarith only[ζ,s,t,y,o,u4,u6,h.cz,ut,ez,erz,m,n,x,v1,u1,l];linarith only[ζ,s,t,y,o,u4,u6,ut,ez,erz,m,n,x,v1,u1,l,v8]
    ·rcases fee73 with ⟨u7,l⟩|⟨u7,l,v8⟩;rcases h.zero67 with u0|u0|u0|⟨u0,v6⟩|u0|u0|u0;exact g0 Yf 1 x u0;exact r0 Y1g 0 u5 u0;rcases h.ucM with j|j|j|j|⟨j,v3⟩|j|j|j;exact g0 Yf 1 x j;exact r0 Y1g 0 u5 j;linarith only[ζ,s,t,y,d,u6,h.cz,u3,un,ezr,y1,m,n,u1,l,u0,j];linarith only[ζ,s,t,y,d,o,h.cz,u2,ut,ez,ezr,erz,m,n,x,l,j];linarith only[ζ,s,t,y,d,o,h.cz,u2,u3,un,ez,ezr,erz,m,n,l,v3];linarith only[ζ,s,t,y,d,o,h.cz,u3,un,ez,ezr,erz,m,n,u1,l,j];linarith only[ζ,s,t,y,d,o,u6,h.cz,u2,ut,ez,erz,m,n,x,l,j];linarith only[ζ,s,t,y,d,o,h.cz,u2,u3,un,ez,ezr,erz,m,n,l,j];rcases h.ucM with j|j|j|j|⟨j,v3⟩|j|j|j;exact g0 Yf 1 x j;exact r0 Y1g 0 u5 j;linarith only[ζ,s,t,y,o,u6,h.cz,u3,un,ezr,y1,m,n,u1,l,v6,j];linarith only[ζ,s,t,y,d,o,h.cz,u2,ut,ez,ezr,erz,m,n,x,l,j];linarith only[ζ,s,t,y,d,o,u4,h.cz,u2,u3,un,ezr,erz,m,n,l,v3];linarith only[ζ,s,t,y,d,o,u4,h.cz,u3,un,ezr,erz,m,n,u1,l,j];linarith only[ζ,s,t,y,d,o,u4,h.cz,u2,u3,un,ezr,erz,m,n,l,j];linarith only[ζ,s,t,y,d,o,u4,h.cz,u2,u3,un,ezr,erz,m,n,l,j];linarith only[ζ,s,t,y,d,o,u4,h.cz,u3,un,ezr,erz,m,n,u1,l,u0];rcases h.ucM with j|j|j|j|⟨j,v3⟩|j|j|j;exact g0 Yf 1 x j;exact r0 Y1g 0 u5 j;linarith only[ζ,s,t,y,u6,h.cz,re,ut,ezr,erz,m,n,x,u1,l,u0,j];linarith only[ζ,s,t,y,d,o,u6,h.cz,u2,ut,ez,erz,m,n,x,l,j];linarith only[ζ,s,t,y,d,o,u4,h.cz,u2,u3,un,ezr,erz,m,n,l,v3];linarith only[ζ,s,t,y,d,o,u4,h.cz,u3,un,ezr,erz,m,n,u1,l,j];linarith only[ζ,s,t,y,d,o,u4,h.cz,u2,u3,un,ezr,erz,m,n,l,j];linarith only[ζ,s,t,y,d,o,u4,h.cz,u2,u3,un,ezr,erz,m,n,l,j];rcases h.ucM with j|j|j|j|⟨j,v3⟩|j|j|j;exact g0 Yf 1 x j;exact r0 Y1g 0 u5 j;linarith only[ζ,s,t,y,u6,h.cz,re,ut,ezr,erz,m,n,x,u1,l,u0,j];linarith only[ζ,s,t,y,d,o,h.cz,u2,ut,ez,ezr,erz,m,n,x,l,j];linarith only[ζ,s,t,y,d,o,u4,h.cz,u2,u3,un,ezr,erz,m,n,l,v3];linarith only[ζ,s,t,y,d,o,u4,h.cz,u3,un,ezr,erz,m,n,u1,l,j];linarith only[ζ,s,t,y,d,o,u4,h.cz,u2,u3,un,ezr,erz,m,n,l,j];linarith only[ζ,s,t,y,d,o,u4,h.cz,u2,u3,un,ezr,erz,m,n,l,j];linarith only[ζ,s,t,y,v4,v5,u2,u3,un,ez,ezr,m,n,u8,u1,l,v8]
    ·rcases fee73 with ⟨u7,l⟩|⟨u7,l,v8⟩;rcases h.zero67 with u0|u0|u0|⟨u0,v6⟩|u0|u0|u0;exact g0 Yf 1 x u0;exact r0 Y1g 0 u5 u0;rcases h.ucM with j|j|j|j|⟨j,v3⟩|j|j|j;exact g0 Yf 1 x j;exact r0 Y1g 0 u5 j;linarith only[ζ,s,t,y,d,u6,h.cz,u3,un,ezr,y1,m,n,u1,l,u0,j];linarith only[ζ,s,t,y,d,o,h.cz,u2,ut,ez,ezr,erz,m,n,x,l,j];linarith only[ζ,s,t,y,d,o,h.cz,u2,u3,un,ez,ezr,erz,m,n,l,v3];linarith only[ζ,s,t,y,d,o,h.cz,u3,un,ez,ezr,erz,m,n,u1,l,j];linarith only[ζ,s,t,y,d,o,u6,h.cz,u2,ut,ez,erz,m,n,x,l,j];linarith only[ζ,s,t,y,d,o,u6,h.cz,u2,ut,ez,erz,m,n,x,l,j];rcases h.ucM with j|j|j|j|⟨j,v3⟩|j|j|j;exact g0 Yf 1 x j;exact r0 Y1g 0 u5 j;linarith only[ζ,s,t,y,o,u6,h.cz,u3,un,ezr,y1,m,n,u1,l,v6,j];linarith only[ζ,s,t,y,d,o,h.cz,u2,ut,ez,ezr,erz,m,n,x,l,j];linarith only[ζ,s,t,y,d,o,u4,h.cz,u2,u3,un,ezr,erz,m,n,l,v3];linarith only[ζ,s,t,y,d,o,u4,h.cz,u3,un,ezr,erz,m,n,u1,l,j];linarith only[ζ,s,t,y,d,o,u4,h.cz,u2,u3,un,ezr,erz,m,n,l,j];linarith only[ζ,s,t,y,d,o,u4,h.cz,u2,u3,un,ezr,erz,m,n,l,j];linarith only[ζ,s,t,y,d,o,u4,h.cz,u3,un,ezr,erz,m,n,u1,l,u0];rcases h.ucM with j|j|j|j|⟨j,v3⟩|j|j|j;exact g0 Yf 1 x j;exact r0 Y1g 0 u5 j;linarith only[ζ,s,t,y,o,u6,h.cz,ut,ezr,erz,m,n,x,u1,l,u0,j];linarith only[ζ,s,t,y,d,o,u6,h.cz,u2,ut,ez,erz,m,n,x,l,j];linarith only[ζ,s,t,y,d,o,u4,h.cz,u2,u3,un,ezr,erz,m,n,l,v3];linarith only[ζ,s,t,y,d,o,u4,h.cz,u3,un,ezr,erz,m,n,u1,l,j];linarith only[ζ,s,t,y,d,o,u4,h.cz,u2,u3,un,ezr,erz,m,n,l,j];linarith only[ζ,s,t,y,d,o,u4,u6,h.cz,u2,ut,erz,m,n,x,l,j];rcases h.ucM with j|j|j|j|⟨j,v3⟩|j|j|j;exact g0 Yf 1 x j;exact r0 Y1g 0 u5 j;linarith only[ζ,s,t,y,o,u6,h.cz,ut,ezr,erz,m,n,x,u1,l,u0,j];linarith only[ζ,s,t,y,d,o,u6,h.cz,u2,ut,ez,erz,m,n,x,l,j];linarith only[ζ,s,t,y,d,o,u4,h.cz,u2,u3,un,ezr,erz,m,n,l,v3];linarith only[ζ,s,t,y,d,o,u4,u6,h.cz,ut,erz,m,n,x,u1,l,j];linarith only[ζ,s,t,y,d,o,u4,u6,h.cz,u2,ut,erz,m,n,x,l,j];linarith only[ζ,s,t,y,d,o,u4,u6,h.cz,u2,ut,erz,m,n,x,l,j];linarith only[ζ,s,t,y,v4,o,u2,u3,un,ez,ezr,m,n,u8,u1,l,v8]
  ·have fee73:=uih (by decide) m mix
   try simp only[ubq,auxSpec] at fee73
   rcases h.noGPay with u8|⟨u8,v0⟩|u8
   ·linarith only[d,o,u4,h.b0,h.so,az,y1,m,u8]
   ·rcases h.cash67 with x|⟨x,u5⟩
    ·exact g0 Yf 0 u8 x
    ·rcases fee73 with ⟨u7,l⟩
     ·linarith only[ζ,s,t,y,d,o,u4,u6,h.cz,y5,ezr,erz,az,m,n,u5,l]
   ·rcases h.ucJ with ⟨x,u5⟩|⟨x,u5⟩|⟨x,u5,v1,u1⟩|⟨x,u5,v1,u1⟩|⟨x,u5,v1,u1⟩|⟨x,u5,v1,u1⟩|⟨x,u5,v1,u1⟩
    ·rcases h.cash67 with u7|⟨u7,l⟩
     ·exact g0 Yf 0 x u7
     ·rcases fee73 with ⟨u0,v6⟩
      ·linarith only[ζ,s,t,y,d,o,u4,u6,h.cz,ezr,erz,az,m,n,u8,l,v6]
    ·rcases fee73 with ⟨u7,l⟩
     ·linarith only[ζ,s,t,y,o,u4,h.cz,u2,u3,un,ez,ezr,m,n,u8,u5,l]
    ·rcases fee73 with ⟨u7,l⟩
     ·linarith only[ζ,s,t,y,d,o,u6,h.cz,u2,ut,ez,erz,m,n,x,u1,l]
    ·rcases fee73 with ⟨u7,l⟩
     ·linarith only[ζ,s,t,y,v4,o,h.cz,u2,u3,un,ez,ezr,erz,m,n,u1,l]
    ·rcases fee73 with ⟨u7,l⟩
     ·linarith only[ζ,s,t,y,o,u4,u6,h.cz,ut,ez,erz,m,n,x,v1,u1,l]
    ·rcases fee73 with ⟨u7,l⟩
     ·linarith only[ζ,s,t,y,v4,v5,h.cz,u2,u3,un,ez,ezr,m,n,u8,u1,l]
    ·rcases fee73 with ⟨u7,l⟩
     ·linarith only[ζ,s,t,y,v4,o,h.cz,u2,u3,un,ez,ezr,m,n,u8,u1,l]
  ·have fee73:=uiS (by decide) m mix
   try simp only[ubq,auxSpec] at fee73
   rcases h.noGPay with u8|⟨u8,v0⟩|u8
   ·linarith only[d,o,u4,h.b0,h.so,az,y1,m,u8]
   ·rcases h.cash67 with x|⟨x,u5⟩
    ·exact g0 Yf 0 u8 x
    ·rcases fee73 with ⟨u7,l⟩
     ·linarith only[ζ,s,t,y,d,o,u4,u6,h.cz,y5,ezr,erz,az,m,n,u5,l]
   ·rcases h.ucJ with ⟨x,u5⟩|⟨x,u5⟩|⟨x,u5,v1,u1⟩|⟨x,u5,v1,u1⟩|⟨x,u5,v1,u1⟩|⟨x,u5,v1,u1⟩|⟨x,u5,v1,u1⟩
    ·rcases h.cash67 with u7|⟨u7,l⟩
     ·exact g0 Yf 0 x u7
     ·rcases fee73 with ⟨u0,v6⟩
      ·linarith only[ζ,s,t,y,d,o,u4,u6,h.cz,ezr,erz,az,m,n,u8,l,v6]
    ·rcases fee73 with ⟨u7,l⟩
     ·linarith only[ζ,s,t,y,o,u4,h.cz,u2,u3,un,ez,ezr,m,n,u8,u5,l]
    ·rcases fee73 with ⟨u7,l⟩
     ·linarith only[ζ,s,t,y,d,o,u6,h.cz,u2,ut,ez,erz,m,n,x,u1,l]
    ·rcases fee73 with ⟨u7,l⟩
     ·linarith only[ζ,s,t,y,v4,o,h.cz,u2,u3,un,ez,ezr,erz,m,n,u1,l]
    ·rcases fee73 with ⟨u7,l⟩
     ·linarith only[ζ,s,t,y,o,u4,u6,h.cz,ut,ez,erz,m,n,x,v1,u1,l]
    ·rcases fee73 with ⟨u7,l⟩
     ·linarith only[ζ,s,t,y,v4,v5,h.cz,u2,u3,un,ez,ezr,m,n,u8,u1,l]
    ·rcases fee73 with ⟨u7,l⟩
     ·linarith only[ζ,s,t,y,v4,o,h.cz,u2,u3,un,ez,ezr,m,n,u8,u1,l]
  ·have fee73:=ums (by decide) m mix
   try simp only[ubq,auxSpec] at fee73
   rcases fee73 with ⟨u8,v0,v2⟩|⟨u8,v0,v2⟩|⟨u8,v0⟩
   ·rcases h.fix with x|⟨x,u5,v1⟩
    ·obtain u7|u7:=h.byR74 63
     ·exact q1 Yh 0 o ez kwz m u7
     ·rcases h.neg hz with u0|⟨u0,v6⟩
      ·rcases h.vCases with j|⟨j,v3,w3,w1,w4,y8⟩
       ·rcases h.ucJ with ⟨u9,v7⟩|⟨u9,v7⟩|⟨u9,v7,y0,y2⟩|⟨u9,v7,y0,y2⟩|⟨u9,v7,y0,y2⟩|⟨u9,v7,y0,y2⟩|⟨u9,v7,y0,y2⟩;exact g0 Yf 1 x u9;obtain y4|y4:=ubS (ubj a) (by decide) 0;obtain y3|y3:=step53 r 128;linarith only[ζ,s,t,h.q.hK,h.cz,v9,ut,m,n,v0,v2,x,u7,u0,j,y3];linarith only[ζ,s,t,v5,h.cz,v9,ut,ay,ez,n,u8,v0,v2,x,j,v7,y4,y3];obtain y3|y3:=step53 w 0;linarith only[ζ,s,t,d,v5,h.cz,v9,ut,n,u8,v0,v2,x,u7,j,y3];linarith only[ζ,s,t,v4,o,h.b0,h.so,h.cz,v9,ut,ez,m,n,v0,v2,x,y3];linarith only[ζ,s,t,v4,o,h.b0,h.so,h.cz,y5,ut,ez,m,n,v0,v2,x,v7,y0];linarith only[ζ,s,t,v4,h.b0,h.so,h.cz,ut,ez,m,n,v0,v2,x,j,v7,y0,y2];linarith only[ζ,s,t,v4,o,h.b0,h.so,h.cz,y5,ut,ez,m,n,v0,v2,x,v7,y0];linarith only[ζ,s,t,v4,h.b0,h.so,h.cz,ut,ez,m,n,v0,v2,x,j,v7,y0,y2];linarith only[ζ,s,t,v5,o,h.b0,h.so,h.cz,ut,ez,m,n,v0,v2,x,v7,y0,y2]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
        linarith only[ζ,s,t,v5,h.cz,v9,u3,m,n,v0,v2,u0,j,w1,y8,ve]
      ·rcases h.vCases with j|⟨j,v3,w3,w1,w4,y8⟩
       ·linarith only[ζ,s,t,v5,h.cz,v9,ut,kwz,n,u8,v0,v2,x,u7,u0,j]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
        linarith only[ζ,s,t,v5,h.cz,v9,u3,kz,m,n,v0,v2,v6,j,y8,ve]
    ·rcases h.cash67 with u7|⟨u7,l⟩;exact g0 Yf 0 x u7;rcases h.uCases with u0|⟨u0,v6,y7,w5,w6⟩;obtain j|j:=h.byR74 63;exact q1 Yh 0 o ez kwz m j;obtain u9|u9:=h.byT74 0;linarith only[x,u0,u9];linarith only[ζ,s,t,v4,v5,h.b0,h.so,h.cz,v9,n,u8,v0,v2,u5,u0,j,u9];obtain j|j:=h.byR74 63;exact q1 Yh 0 o ez kwz m j;obtain u9|u9:=step53 T 10;linarith only[ζ,s,t,v4,v5,h.cz,uk,m,n,v0,v2,u5,l,u0,y7,j,u9];obtain y4|y4:=h.byT74 2;linarith only[um,u9,y4];linarith only[ζ,s,t,v4,v5,h.cz,v9,um,uk,n,u8,v0,v2,u5,j,y4]
   ·linarith only[ζ,s,t,y,v5,v9,um,ut,uv,uk,ez,kwz,m,n,v0,v2]
   ·linarith only[ζ,s,t,y,v5,h.cz,v9,um,ut,uv,uk,ez,kwz,n,u8,v0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x:=h.q.he.2
  have y:=h.q.hL
  have d:=h.q.hX
  have u0:=h.pay.pos
  have u2:=h.q.hi
  have u3:=h.pay.pole.1
  have u4:=h.q.hv.2
  have u9:=h.q.hv.1
  have v1:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨j,n⟩|⟨j,n⟩|⟨j,n,u8⟩|⟨j,n,u8⟩|⟨j,n⟩
  ·have fee73:=uib.low mix j
   rcases hf with l|l
   ·rcases fee73 with ⟨m,u1⟩
    ·linarith only[ζ,y,d,x,u2,u4,h.q.hK,h.cz,u0,v1,ut,uv,av,cm,hg,n,l,u1]
   ·rcases fee73 with ⟨m,u1⟩
    ·linarith only[ζ,y,d,x,u2,u9,h.b0,h.so,h.cz,u0,u3,un,av,cm,hg,j,n,l,u1]
  ·have fee73:=uib.one mix j (by decide)
   rcases hf with l|l
   ·rcases h.far1 hg more j with m|m
    ·rcases fee73 with ⟨s,t,v0⟩
     ·linarith only[ζ,y,x,h.b0,h.so,h.cz,u0,u3,ut,uv,cm,hg,ie,j,n,l,m,v0]
    ·rcases h.bucket hg with s|⟨s,t⟩|⟨s,t⟩|⟨s,t⟩
     ·exact g0 Yf 2 m s
     ·rcases fee73 with ⟨u5,u6,o⟩
      ·linarith only[ζ,y,d,x,u4,h.b0,h.so,h.cz,u0,u3,ut,uv,j,n,l,m,t,o]
     ·rcases fee73 with ⟨u5,u6,o⟩
      ·linarith only[ζ,y,d,x,u4,h.b0,h.so,h.cz,u0,u3,ut,uv,j,n,l,s,t,o]
     ·rcases fee73 with ⟨u5,u6,o⟩
      ·linarith only[ζ,y,d,x,h.b0,h.so,h.cz,u0,u3,ut,uv,ie,j,n,l,s,t,o]
   ·rcases h.far1 hg more j with m|m
    ·rcases fee73 with ⟨s,t,v0⟩
     ·linarith only[ζ,y,x,u2,u9,h.q.ha,h.b0,h.so,h.cz,u0,u3,av,cm,hg,j,n,l,m,v0]
    ·rcases h.bucket hg with s|⟨s,t⟩|⟨s,t⟩|⟨s,t⟩
     ·exact g0 Yf 2 m s
     ·rcases fee73 with ⟨u5,u6,o⟩
      ·linarith only[ζ,y,d,x,u2,u9,h.q.ha,h.b0,h.so,h.cz,u0,u3,av,j,n,l,m,t,o]
     ·rcases fee73 with ⟨u5,u6,o⟩
      ·linarith only[ζ,y,d,x,u2,u9,h.q.ha,h.b0,h.so,h.cz,u0,u3,av,j,n,l,s,t,o]
     ·rcases fee73 with ⟨u5,u6,o⟩
      ·linarith only[ζ,y,d,x,u2,u9,h.q.ha,h.b0,h.so,h.cz,u0,u3,av,j,n,l,s,t,o]
  ·have fee73:=uib.middle mix j (by decide) hp
   rcases id hp with l|⟨l,u7⟩|l;exact r0 Y1g 1 j l;rcases fee73 with ⟨m,u1,v2⟩|⟨m,u1⟩;linarith only[ζ,d,x,u2,u4,h.b0,h.so,h.cz,u0,ut,uv,cm,gr,her,j,u8,u7,v2];exact r0 Y1g 2 l m;rcases fee73 with ⟨m,u1,v2⟩|⟨m,u1⟩;exact r0 Y1g 3 l m;linarith only[ζ,y,d,x,u2,u4,h.cz,v1,ut,uv,av,cm,gr,her,hw,u8,l,u1]
  ·have fee73:=uib.high mix j (by decide) (by decide)
   rcases fee73 with ⟨l,u7⟩
   ·linarith only[ζ,y,d,x,u2,u4,h.cz,v1,ut,uv,av,cm,gr,her,hw,j,u8,u7]
  ·have fee73:=uib.high mix j (by decide) (by decide)
   rcases fee73 with ⟨l,u7⟩
   ·linarith only[ζ,y,d,x,u2,u4,h.cz,v1,ut,uv,av,cm,gr,her,hw,j,n,u7]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.he.2
  have n:=h.pay.pos
  have d:=h.pay.pole.1
  have u1:=h.q.hi
  have u4:=h.q.hc
  have u7:=h.q.hv.1
  have v1:=h.q.ha
  have v2:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=unO (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[ubq,auxSpec,Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with j|j
    ·have x:=j
     obtain ⟨s,v3⟩:=mixCell
     linarith only[ζ,u4,m,u1,u7,v1,h.b0,h.so,h.cz,n,d,av,hg,hk,hL,hX,wax1,j,s,v3]
    ·rcases uca nuq with x|⟨x,u2⟩
     ·have s:=j
      obtain ⟨l,u0⟩:=mixCell
      linarith only[ζ,u4,m,v2,h.b0,h.so,h.cz,n,d,ut,uv,hg,hk,hL,hX,wax1,j,l,u0]
     ·have s:=j
      obtain ⟨l,u0⟩:=mixCell
      linarith only[hg,u2,l]
   ·rcases nu with j|j
    ·have x:=j
     obtain ⟨s,v3,u6,v6⟩:=mixCell
     linarith only[ζ,u4,m,u1,u7,v1,h.b0,h.so,h.cz,n,d,av,hg,hk,wax1,wax2,wax3,j,s,v6]
    ·rcases uca nuq with x|⟨x,u2⟩
     ·have s:=j
      obtain ⟨l,u0,v4,u8⟩:=mixCell
      linarith only[ζ,u4,m,v2,h.b0,h.so,h.cz,n,d,ut,uv,hg,hk,wax1,wax2,wax3,j,l,u8]
     ·have s:=j
      obtain ⟨l,u0,v4,u8⟩:=mixCell
      linarith only[hg,u2,l]
   ·rcases nu with j|j
    ·have x:=j
     obtain ⟨s,v3,u6,v6⟩:=mixCell
     linarith only[ζ,u4,m,u1,u7,v1,h.b0,h.so,h.cz,n,d,av,hg,hk,wax1,wax2,wax3,j,s,v6]
    ·rcases uca nuq with x|⟨x,u2⟩
     ·have s:=j
      obtain ⟨l,u0,v4,u8⟩:=mixCell
      obtain o|o:=h.byR74 127;linarith only[ζ,u4,m,v2,h.b0,h.so,h.cz,n,ut,uv,hk,g0x0,wax1,wax2,wax3,j,x,u8,o];linarith only[ζ,u4,m,u1,h.b0,h.so,h.cz,n,d,ut,uv,hk,g0x0,wax1,wax2,wax3,u8,o]
     ·have s:=j
      obtain ⟨l,u0,v4,u8⟩:=mixCell
      linarith only[hg,u2,l]
   ·rcases nu with j|j
    ·have x:=j
     obtain ⟨s,v3,u6⟩:=mixCell
     linarith only[ζ,u4,m,u1,u7,v1,h.b0,h.so,h.cz,n,d,av,ue,hg,hs,lmu,xmu,wax2,j,u6]
    ·have x:=j
     obtain ⟨s,v3,u6⟩:=mixCell
     rcases h.vCases with l|⟨l,u0,v4,u8,y4,v8⟩
     ·rcases uca nuq with o|⟨o,v5⟩
      ·linarith only[ζ,u4,m,v2,h.b0,h.so,h.cz,n,um,ut,hk,g0x0,wax0,wax1,wax2,j,u6,l,o]
      ·have u5:=o
       have u9:=v5
       obtain u3|u3:=step53 w 0;linarith only[ζ,u4,u1,h.cz,n,d,h.oddLimit,un,ue,yn,hk,g0x0,wax0,wax1,wax2,u6,l,u3];rcases h.uCases with v0|⟨v0,v7,y0,y1,y3⟩;linarith only[ζ,u4,m,u7,h.b0,h.so,h.cz,n,d,re,hs,g0x0,wax0,wax1,wax2,u6,u3,v0];linarith only[ζ,u4,m,u1,h.cz,n,uk,ur,hk,g0x0,wax0,wax1,wax2,u6,l,v0,v7]
     ·have vr:=hv l
      rcases uca nuq with o|⟨o,v5⟩
      ·linarith only[ζ,u4,m,v2,h.b0,h.so,h.cz,n,d,hk,g0x0,wax0,wax1,wax2,j,u6,l,v8,o]
      ·have u5:=o
       have u9:=v5
       obtain u3|u3:=h.byR74 0;linarith only[m,vr,u3];linarith only[ζ,u4,m,u1,h.b0,h.so,h.cz,n,d,hk,g0x0,wax0,wax1,wax2,u6,l,v8,u3]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by clear ζ;omega)
   simp only[ubq,auxSpec] at y2
   have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain j|j:=nu2
   ·rcases nu with x|x;linarith only[ζ,m,u1,u7,v1,h.b0,h.so,h.cz,n,d,av,cm,hk,hX,lmu2,xmu2,g0x0,y2,y,j,x];linarith only[ζ,m,u1,u7,v1,h.b0,h.so,h.cz,n,d,av,cm,hk,lmu2,xmu2,xmu,g0x0,y2,y,j,x]
   ·rcases uca nuq2 with x|⟨x,u2⟩
    ·rcases nu with s|s;linarith only[ζ,m,u1,u7,v1,h.b0,h.so,h.cz,n,d,av,cm,hs,xmu2,lmu,xmu,g0x0,y2,y,j,s];linarith only[ζ,m,v2,h.b0,h.so,h.cz,n,d,ut,uv,cm,hk,lmu2,xmu2,g0x0,y2,y,j,x,s]
    ·rcases nu with s|s
     ·linarith only[ζ,m,u1,u7,v1,h.b0,h.so,h.cz,n,d,av,ue,cm,hs,lmu,xmu,g0x0,y2,y,u2,s]
     ·rcases h.bucket hg with l|⟨l,u0⟩|⟨l,u0⟩|⟨l,u0⟩
      ·exact g0 Yf 2 g0x0 l
      ·linarith only[ζ,m,u1,h.b0,h.so,h.cz,n,ut,uv,ue,hk,rv,xmu2,g0x0,y2,y,x,u2,s,u0]
      ·rcases h.vCases with o|⟨o,v5,y5,y6,y7,v9⟩
       ·rcases uca nuq with u5|⟨u5,u9⟩;linarith only[ζ,m,v2,h.b0,h.so,h.cz,n,um,ut,hk,xmu2,y2,y,x,u2,s,l,u0,o,u5];obtain u3|u3:=step53 w 0;linarith only[ζ,u1,h.cz,n,d,h.oddLimit,un,ue,yn,hk,xmu,y2,y,u2,l,u0,o,u5,u9,u3];rcases h.uCases with v0|⟨v0,v7,y0,y1,y3⟩;linarith only[ζ,m,u7,h.b0,h.so,h.cz,n,d,re,hs,xmu,y2,y,u2,l,u0,u5,u9,u3,v0];linarith only[ζ,m,u1,h.cz,n,uk,ur,hk,xmu,y2,y,u2,l,u0,o,u5,u9,v0,v7]
       ·have vr:=hv o
        rcases uca nuq with u5|⟨u5,u9⟩;linarith only[ζ,m,v2,h.b0,h.so,h.cz,n,d,hk,xmu2,y2,y,x,u2,s,l,u0,o,v9,u5];obtain u3|u3:=h.byR74 0;linarith only[m,vr,u3];linarith only[ζ,m,u1,h.b0,h.so,h.cz,n,d,hk,xmu,y2,y,u2,l,u0,o,v9,u5,u9,u3]
      ·linarith only[ζ,m,u1,h.b0,h.so,h.cz,n,ut,uv,ue,cm,hk,rv,xmu2,y2,y,x,u2,s,u0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have o:=h.q.hc
  have d:=h.q.he.2
  have u0:=h.q.hX
  have u2:=h.q.hL
  have u3:=h.q.hv.1
  have u4:=h.q.hv.2
  have u5:=high.w2
  have u9:=h.pay.pole.1
  have v0:=h.q.hi
  have v2:=h.pay.pos
  have v3:=h.q.ha
  have v9:=h.pay.floor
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
   ·linarith only[u3,u4,v3,h.b0,h.so,hg,hw,l,wax0]
   ·linarith only[u3,u4,v3,h.b0,h.so,hg,hw,l,wax0]
   ·rcases fee73 with ⟨j,m,x⟩
    ·linarith only[ζ,o,u0,d,u3,h.b0,h.cz,v2,u9,ut,av,hg,la,hw,l,wax0,wax1,wax2,x]
   ·rcases fee73 with ⟨j,m⟩
    ·linarith only[ζ,o,u2,u0,d,v0,u3,h.b0,h.cz,v2,u9,ut,av,hg,la,l,wax0,wax1,m]
   ·rcases fee73 with ⟨j,m,x,n⟩
    ·linarith only[ζ,o,d,v0,u3,h.b0,h.cz,v2,u9,ut,av,hg,la,l,wax0,wax1,wax2,wax3,n]
   ·rcases fee73 with ⟨j,m,x⟩
    ·obtain t|t:=step53 r 358;obtain u1|u1:=h.byR74 178;exact FQ.f9 Ys 0 d u3 u4 v3 h.b0 h.so hg l wax0 u1;exact FQ.f9 Ys 1 u3 v3 h.b0 h.so hg ie l wax0 t u1;rcases h.uCases with u1|⟨u1,u7,v5,y0,y1⟩;rcases h.vCases with u8|⟨u8,v6,y3,v7,y4,v8⟩;linarith only[ζ,o,u2,d,v0,h.b0,h.so,h.cz,v2,u9,g0x0,wax0,wax1,wax2,x,t,u1,u8];obtain v1|v1:=h.byR74 179;exact q1 Yh 1 d hg l wax0 v6 v7 v1;linarith only[ζ,o,u2,v0,h.cz,u9,v9,ie,l,g0x0,wax0,wax1,wax2,x,u1,u8,v6,v1];linarith only[ζ,o,u2,d,v0,h.b0,h.so,h.cz,v2,um,uv,hg,l,wax0,wax1,wax2,x,u7,v5]
   ·rcases h.ubv high with ⟨j,m⟩|⟨j,m,x,n⟩|⟨j,m,x,n⟩|⟨j,m,x,n,v4⟩|⟨j,m,x,n,v4⟩
    ·rcases h.cash67 with t|⟨t,s⟩
     ·exact g0 Yf 0 j t
     ·rcases fee73 with ⟨u1,u7,v5,_⟩
      ·linarith only[ζ,o,u0,d,u4,h.cz,v9,uv,av,lm,l,u5,g0x0,wax0,wax1,wax2,s,v5]
    ·rcases fee73 with ⟨t,s,u6,_⟩
     ·obtain u1|u1:=step53 p 1653;linarith only[ζ,o,u0,d,u3,u4,h.cz,ut,l,g0x0,wax0,wax1,wax2,j,m,n,u6,u1];rcases h.vCases with u8|⟨u8,v6,y3,v7,y4,v8⟩;obtain v1|v1:=step53 k 426;linarith only[ζ,o,u0,v3,h.cz,ut,lm,l,g0x0,wax0,wax1,wax2,j,x,u6,u1,u8,v1];linarith only[ζ,o,u0,d,v3,h.cz,ut,l,g0x0,wax0,wax1,wax2,j,x,n,u6,u8,v1];linarith only[ζ,o,u0,d,u4,h.cz,u9,l,u5,g0x0,wax0,wax1,wax2,n,u6,u8,v6,v8]
    ·rcases fee73 with ⟨t,s,u6,_⟩
     ·rcases h.vCases with u1|⟨u1,u7,v5,y0,y1,y5⟩;linarith only[ζ,o,u0,d,v3,h.cz,ut,lm,l,g0x0,wax0,wax1,wax2,j,m,n,u6,u1];exact q1 Yh 2 d v0 u5 x u1 u7
    ·rcases fee73 with ⟨t,s,u6,_⟩
     ·linarith only[ζ,o,u0,u3,u4,h.cz,ut,ie,lm,l,g0x0,wax0,wax1,wax2,j,m,n,u6]
    ·rcases fee73 with ⟨t,s,u6,_⟩
     ·linarith only[ζ,o,u0,u3,u4,h.cz,ut,ie,lm,l,g0x0,wax0,wax1,wax2,j,m,n,u6]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨j,m⟩|⟨j,m,x,n⟩|⟨j,m,x,n⟩|⟨j,m,x,n,v4⟩|⟨j,m,x,n,v4⟩
     ·rcases h.cash67 with t|⟨t,s⟩
      ·exact g0 Yf 0 j t
      ·rcases fee73 with ⟨u1,u7⟩
       ·linarith only[ζ,o,u2,u0,d,u4,h.cz,v9,uv,av,lm,l,u5,g0x0,wax0,y7,s,u7]
     ·rcases fee73 with ⟨t,s⟩
      ·linarith only[ζ,o,u2,u0,d,u3,u4,h.cz,ut,l,u5,g0x0,wax0,y7,j,x,n,s]
     ·rcases fee73 with ⟨t,s⟩
      ·linarith only[ζ,o,u2,u0,d,h.cz,ut,ie,lm,l,u5,high.w5,g0x0,wax0,y7,j,n,s]
     ·rcases fee73 with ⟨t,s⟩
      ·linarith only[ζ,o,u2,u0,u3,u4,h.cz,ut,ie,lm,l,g0x0,wax0,y7,j,m,n,s]
     ·rcases fee73 with ⟨t,s⟩
      ·linarith only[ζ,o,u2,u0,d,u3,h.cz,ut,ie,lm,l,g0x0,wax0,y7,j,m,n,s]
    ·rcases h.ubv high with ⟨j,m⟩|⟨j,m,x,n⟩|⟨j,m,x,n⟩|⟨j,m,x,n,v4⟩|⟨j,m,x,n,v4⟩
     ·rcases h.cash67 with t|⟨t,s⟩
      ·exact g0 Yf 0 j t
      ·rcases fee73 with ⟨u1,u7⟩
       ·linarith only[ζ,o,u2,u0,d,u4,h.cz,v9,uv,av,lm,l,u5,g0x0,wax1,ge8,s,u7]
     ·rcases fee73 with ⟨t,s⟩
      ·linarith only[ζ,o,u2,u0,d,u3,u4,h.cz,ut,l,u5,g0x0,wax1,ge8,j,x,n,s]
     ·rcases fee73 with ⟨t,s⟩
      ·linarith only[ζ,o,u2,u0,d,h.cz,ut,ie,lm,l,u5,high.w5,g0x0,wax1,ge8,j,n,s]
     ·rcases fee73 with ⟨t,s⟩
      ·linarith only[ζ,o,u2,u0,u3,u4,h.cz,ut,ie,lm,l,g0x0,wax1,ge8,j,m,n,s]
     ·rcases fee73 with ⟨t,s⟩
      ·linarith only[ζ,o,u2,u0,d,u3,h.cz,ut,ie,lm,l,g0x0,wax1,ge8,j,m,n,s]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear ζ;omega)
   simp only[ubq,auxSpec] at y2
   linarith only[ζ,u2,u0,d,v0,h.b0,h.cz,v2,u9,un,av,lm,la,l,u5,g0x0,g0x1,y,y2]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear ζ;omega)
   simp only[ubq,auxSpec] at y2
   linarith only[ζ,u2,u0,d,v0,h.b0,h.cz,v2,u9,un,av,lm,la,l,u5,g0x0,g0x1,y,y2]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear ζ;omega)
   simp only[ubq,auxSpec] at y2
   linarith only[ζ,u2,u0,d,v0,h.b0,h.cz,v2,u9,un,av,lm,la,l,u5,g0x0,g0x1,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay71PriceProofG25663x302
