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
open ProximityPrize.SubmissionBinaryLower.FQ renaming f3 → g0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f8 → r0
open ProximityPrize.SubmissionBinaryLower.LPR
section ProofsLocalPay72PriceProofG12863x363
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
theorem uCg6:MixRules62 .aux 128 ⟨30000003000,30000003000,-29999997000,7508089148,16151988220,-23660061368,-172718703,0,3273111490,30000005000,798963576,4605745889,-14250298934,2185075521,1156579993,1531915571,14393263⟩ 326579925:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have s:=h.q.hL
  have x:=h.q.hX
  have d:=h.q.hv.1
  have u0:=h.q.he.1
  have u3:=h.limit
  have u4:=h.q.hr
  have u8:=h.pay.pole.1
  have v3:=h.q.hv.2
  have v4:=h.q.hi
  have v8:=h.pay.pos
  have y0:=h.q.he.2
  have y4:=hz.hw
  have y8:=hz.hv
  have w2:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨j,l,w5,w6⟩|⟨j,l⟩|⟨j,l⟩|⟨j,l⟩|⟨j,l⟩
  ·have fee73:=uo5 (by decide) j mix
   try simp only[ubq,auxSpec] at fee73
   rcases fee73 with ⟨n,v2,v5,w1⟩|⟨n,v2,v5,w1,w7⟩;linarith only[ζ,m,v4,h.cz,v8,u8,un,ue,ezr,erz,kz,j,l,w5,w6,w1];linarith only[ζ,m,v4,v8,u8,un,ue,ezr,erz,kz,j,l,w5,w6,w1,w7]
  ·have fee73:=ukU (by decide) j mix
   try simp only[ubq,auxSpec] at fee73
   rcases h.fix with n|⟨n,v2,v5⟩
   ·rcases fee73 with ⟨u5,y⟩|⟨u5,y,y1⟩
    ·rcases h.noGPay with u1|⟨u1,v0⟩|u1
     ·exact r0 Y17 0 u0 d v3 h.b0 h.so az y4 j u1
     ·exact f0 Yd 0 n u1
     ·rcases h.ucJ with ⟨u9,u6⟩|⟨u9,u6⟩|⟨u9,u6,y5,u7⟩|⟨u9,u6,y5,u7⟩|⟨u9,u6,y5,u7⟩|⟨u9,u6,y5,u7⟩|⟨u9,u6,y5,u7⟩
      ·exact f0 Yd 0 n u9
      ·linarith only[ζ,m,s,x,d,v3,h.cz,u3,u8,ut,ez,ezr,j,l,y,u1,u6]
      ·rcases h.ucM with u2|u2|u2|u2|⟨u2,v1⟩|u2|u2|u2;exact f0 Yd 0 n u2;exact g0 Y14 0 u6 u2;linarith only[ζ,m,s,x,u0,d,u4,h.cz,ut,erz,j,l,n,y,y5,u7,u2];linarith only[ζ,m,s,x,u0,d,h.cz,u3,w2,ut,ez,erz,j,l,n,y,u2];linarith only[ζ,m,s,x,u0,u4,h.cz,u3,u8,un,ezr,erz,j,l,y,u2,v1];linarith only[ζ,m,s,x,u0,d,v3,u4,h.cz,ut,erz,j,l,n,y,y5,u2];linarith only[ζ,m,s,x,u0,d,v3,u4,h.cz,u3,ut,erz,j,l,n,y,u2];linarith only[ζ,m,s,x,u0,d,v3,u4,h.cz,u3,ut,erz,j,l,n,y,u2]
      ·rcases h.zero67 with u2|u2|u2|⟨u2,v1⟩|u2|u2|u2;exact f0 Yd 0 n u2;exact g0 Y14 0 u6 u2;rcases h.ucM with o|o|o|o|⟨o,y3⟩|o|o|o;exact f0 Yd 0 n o;exact g0 Y14 0 u6 o;linarith only[ζ,m,s,x,u0,d,u4,h.cz,ut,erz,j,l,n,y,u7,u2,o];linarith only[ζ,m,s,x,u0,d,h.cz,u3,ut,ez,erz,j,l,n,y,u7,o];linarith only[ζ,m,s,x,u0,d,h.cz,u3,u8,ut,ez,ezr,erz,j,l,y,y3];linarith only[ζ,m,s,x,u0,d,u4,h.cz,ut,ez,erz,j,l,n,y,u7,o];linarith only[ζ,m,s,x,u0,d,u4,h.cz,u3,ut,ez,erz,j,l,n,y,o];linarith only[ζ,m,s,x,u0,d,u4,h.cz,u3,ut,ez,erz,j,l,n,y,o];rcases h.ucM with o|o|o|o|⟨o,y3⟩|o|o|o;exact f0 Yd 0 n o;exact g0 Y14 0 u6 o;linarith only[ζ,m,s,x,u0,u4,h.cz,u8,un,ezr,y4,j,l,y,u7,v1,o];linarith only[ζ,m,s,x,u0,d,h.cz,u3,ut,ez,erz,j,l,n,y,u7,o];linarith only[ζ,m,s,x,u0,d,h.cz,u3,u8,ut,ez,ezr,erz,j,l,y,y3];linarith only[ζ,m,s,x,u0,d,u4,h.cz,ut,ez,erz,j,l,n,y,u7,o];linarith only[ζ,m,s,x,u0,d,u4,h.cz,u3,ut,ez,erz,j,l,n,y,o];linarith only[ζ,m,s,x,u0,d,u4,h.cz,u3,ut,ez,erz,j,l,n,y,o];linarith only[ζ,m,s,x,u0,d,u4,h.cz,ut,ez,erz,j,l,n,y,u7,u2];rcases h.ucM with o|o|o|o|⟨o,y3⟩|o|o|o;exact f0 Yd 0 n o;exact g0 Y14 0 u6 o;linarith only[ζ,m,s,x,u0,u4,h.cz,ut,ezr,erz,j,l,n,y,u7,u2,o];linarith only[ζ,m,s,x,u0,d,h.cz,u3,ut,ez,erz,j,l,n,y,u7,o];linarith only[ζ,m,s,x,u0,d,h.cz,u3,u8,ut,ez,ezr,erz,j,l,y,y3];linarith only[ζ,m,s,x,u0,d,v3,h.cz,u8,un,ezr,erz,j,l,y,u7,o];linarith only[ζ,m,s,x,u0,d,u4,h.cz,u3,ut,ez,erz,j,l,n,y,o];linarith only[ζ,m,s,x,u0,d,u4,h.cz,u3,ut,ez,erz,j,l,n,y,o];rcases h.ucM with o|o|o|o|⟨o,y3⟩|o|o|o;exact f0 Yd 0 n o;exact g0 Y14 0 u6 o;linarith only[ζ,m,s,x,u0,u4,h.cz,ut,ezr,erz,j,l,n,y,u7,u2,o];linarith only[ζ,m,s,x,u0,d,h.cz,u3,ut,ez,erz,j,l,n,y,u2,o];linarith only[ζ,m,s,x,u0,d,u4,h.cz,u3,ut,ez,erz,j,l,n,y,y3];linarith only[ζ,m,s,x,u0,d,u4,h.cz,ut,ez,erz,j,l,n,y,u7,o];linarith only[ζ,m,s,x,u0,d,u4,h.cz,u3,ut,ez,erz,j,l,n,y,o];linarith only[ζ,m,s,x,u0,d,u4,h.cz,u3,ut,ez,erz,j,l,n,y,o]
      ·linarith only[ζ,m,s,x,u0,d,u4,h.cz,ut,ez,erz,j,l,n,y,y5,u7]
      ·rcases h.vCases with u2|⟨u2,v1,v7,v9,w8,y6⟩
       ·rcases h.zero67 with o|o|o|⟨o,y3⟩|o|o|o;exact f0 Yd 0 n o;exact g0 Y14 0 u6 o;rcases h.ucM with t|t|t|t|⟨t,y2⟩|t|t|t;exact f0 Yd 0 n t;exact g0 Y14 0 u6 t;linarith only[ζ,m,s,x,u0,d,u4,h.cz,ut,erz,j,l,n,y,u7,o,t];linarith only[ζ,m,s,x,u0,d,v3,h.cz,u3,ut,erz,j,l,n,y,u7,t];linarith only[ζ,m,s,x,u0,d,v3,u4,h.cz,u3,ut,erz,j,l,n,y,y2];linarith only[ζ,m,s,x,u0,d,v3,u4,h.cz,ut,erz,j,l,n,y,u7,t];linarith only[ζ,m,s,x,u0,d,v3,u4,h.cz,u3,ut,erz,j,l,n,y,t];linarith only[ζ,m,s,x,u0,d,v3,u4,h.cz,u3,ut,erz,j,l,n,y,t];rcases h.ucM with t|t|t|t|⟨t,y2⟩|t|t|t;exact f0 Yd 0 n t;exact g0 Y14 0 u6 t;linarith only[ζ,m,s,x,u4,h.cz,ut,erz,y4,j,l,n,y,u7,u2,y3,t];linarith only[ζ,m,s,x,u0,d,v3,h.cz,u3,ut,erz,j,l,n,y,o,t];linarith only[ζ,m,s,x,u0,d,u4,h.cz,u3,ut,ez,erz,j,l,n,y,y2];linarith only[ζ,m,s,x,u0,d,v3,u4,h.cz,ut,erz,j,l,n,y,u7,t];linarith only[ζ,m,s,x,u0,d,v3,u4,h.cz,u3,ut,erz,j,l,n,y,t];linarith only[ζ,m,s,x,u0,d,v3,u4,h.cz,u3,ut,erz,j,l,n,y,t];linarith only[ζ,m,s,x,u0,d,u4,h.cz,ut,ez,erz,j,l,n,y,u7,o];rcases h.ucM with t|t|t|t|⟨t,y2⟩|t|t|t;exact f0 Yd 0 n t;exact g0 Y14 0 u6 t;linarith only[ζ,m,s,x,u4,h.cz,ut,erz,y4,j,l,n,y,u7,u2,o,t];linarith only[ζ,m,s,x,u0,d,v3,h.cz,u3,ut,erz,j,l,n,y,o,t];linarith only[ζ,m,s,x,u4,h.cz,u3,ut,ez,erz,j,l,n,y,u2,t,y2];linarith only[ζ,m,s,x,u0,d,u4,h.cz,ut,ez,erz,j,l,n,y,u7,t];linarith only[ζ,m,s,x,u0,d,u4,h.cz,u3,ut,ez,erz,j,l,n,y,t];linarith only[ζ,m,s,x,u0,d,u4,h.cz,u3,ut,ez,erz,j,l,n,y,t];rcases h.ucM with t|t|t|t|⟨t,y2⟩|t|t|t;exact f0 Yd 0 n t;exact g0 Y14 0 u6 t;linarith only[ζ,m,s,x,u4,h.cz,ut,erz,y4,j,l,n,y,u7,u2,o,t];linarith only[ζ,m,s,x,u0,d,v3,h.cz,u3,ut,erz,j,l,n,y,o,t];linarith only[ζ,m,s,x,u0,d,v3,u4,h.cz,u3,ut,erz,j,l,n,y,y2];linarith only[ζ,m,s,x,u0,d,u4,h.cz,ut,ez,erz,j,l,n,y,u7,t];linarith only[ζ,m,s,x,u0,d,u4,h.cz,u3,ut,ez,erz,j,l,n,y,t];linarith only[ζ,m,s,x,u0,d,u4,h.cz,u3,ut,ez,erz,j,l,n,y,t]
       ·obtain ⟨ve,vr,vw,_⟩:=y8 u2
        rcases h.zero67 with o|o|o|⟨o,y3⟩|o|o|o;exact f0 Yd 0 n o;exact g0 Y14 0 u6 o;linarith only[ζ,m,s,x,v4,h.cz,u8,j,l,y,u7,u2,v1,y6,ve,vr,o];linarith only[ζ,m,s,x,v4,h.cz,u8,j,l,y,u7,u2,v1,y6,ve,vr,y3];linarith only[ζ,m,s,x,v4,h.cz,u8,j,l,y,u7,u2,v1,y6,ve,vr,o];linarith only[ζ,m,s,x,v4,h.cz,u8,j,l,y,u7,u2,v1,y6,ve,vr,o];linarith only[ζ,m,s,x,v4,h.cz,u8,j,l,y,u7,u2,v1,y6,ve,vr,o]
      ·rcases h.vCases with u2|⟨u2,v1,v7,v9,w8,y6⟩
       ·rcases h.zero67 with o|o|o|⟨o,y3⟩|o|o|o;exact f0 Yd 0 n o;exact g0 Y14 0 u6 o;rcases h.ucM with t|t|t|t|⟨t,y2⟩|t|t|t;exact f0 Yd 0 n t;exact g0 Y14 0 u6 t;linarith only[ζ,m,s,x,u4,h.cz,re,ut,y4,j,l,n,y,u7,u2,o,t];linarith only[ζ,m,s,x,u0,d,h.cz,u3,ut,ez,erz,j,l,n,y,u7,t];linarith only[ζ,m,s,x,u0,d,h.cz,u3,re,ut,ez,erz,j,l,n,y,y2];linarith only[ζ,m,s,x,u0,d,h.cz,re,ut,ez,erz,j,l,n,y,u7,t];linarith only[ζ,m,s,x,u0,d,h.cz,u3,re,ut,ez,erz,j,l,n,y,t];linarith only[ζ,m,s,x,u0,d,h.cz,u3,re,ut,ez,erz,j,l,n,y,t];rcases h.ucM with t|t|t|t|⟨t,y2⟩|t|t|t;exact f0 Yd 0 n t;exact g0 Y14 0 u6 t;linarith only[ζ,m,s,x,u4,h.cz,ut,erz,y4,j,l,n,y,u7,u2,y3,t];linarith only[ζ,m,s,x,u0,d,h.cz,u3,ut,ez,erz,j,l,n,y,o,t];linarith only[ζ,m,s,x,u0,d,v3,u4,h.cz,u3,ut,erz,j,l,n,y,y2];linarith only[ζ,m,s,x,u0,d,v3,u4,h.cz,ut,erz,j,l,n,y,u7,t];linarith only[ζ,m,s,x,u0,d,v3,u4,h.cz,u3,ut,erz,j,l,n,y,t];linarith only[ζ,m,s,x,u0,d,v3,u4,h.cz,u3,ut,erz,j,l,n,y,t];linarith only[ζ,m,s,x,u0,d,u4,h.cz,ut,ez,erz,j,l,n,y,u7,o];rcases h.ucM with t|t|t|t|⟨t,y2⟩|t|t|t;exact f0 Yd 0 n t;exact g0 Y14 0 u6 t;linarith only[ζ,m,s,x,u4,h.cz,ut,erz,y4,j,l,n,y,u7,u2,o,t];linarith only[ζ,m,s,x,u0,d,h.cz,u3,ut,ez,erz,j,l,n,y,o,t];linarith only[ζ,m,s,x,u0,d,v3,u4,h.cz,u3,ut,erz,j,l,n,y,y2];linarith only[ζ,m,s,x,u0,d,u4,h.cz,ut,ez,erz,j,l,n,y,u7,t];linarith only[ζ,m,s,x,u0,d,u4,h.cz,u3,ut,ez,erz,j,l,n,y,t];linarith only[ζ,m,s,x,u0,d,v3,u4,h.cz,u3,ut,erz,j,l,n,y,t];rcases h.ucM with t|t|t|t|⟨t,y2⟩|t|t|t;exact f0 Yd 0 n t;exact g0 Y14 0 u6 t;linarith only[ζ,m,s,x,u4,h.cz,ut,erz,y4,j,l,n,y,u7,u2,o,t];linarith only[ζ,m,s,x,u0,d,h.cz,u3,ut,ez,erz,j,l,n,y,o,t];linarith only[ζ,m,s,x,u0,d,v3,u4,h.cz,u3,ut,erz,j,l,n,y,y2];linarith only[ζ,m,s,x,u0,d,v3,u4,h.cz,ut,erz,j,l,n,y,u7,t];linarith only[ζ,m,s,x,u0,d,v3,u4,h.cz,u3,ut,erz,j,l,n,y,t];linarith only[ζ,m,s,x,u0,d,v3,u4,h.cz,u3,ut,erz,j,l,n,y,t]
       ·obtain ⟨ve,vr,vw,_⟩:=y8 u2
        linarith only[ζ,m,s,x,v4,h.cz,u8,j,l,y,u1,u7,u2,v1,y6,ve,vr]
    ·rcases h.noGPay with u1|⟨u1,v0⟩|u1;exact r0 Y17 0 u0 d v3 h.b0 h.so az y4 j u1;exact f0 Yd 0 n u1;linarith only[ζ,m,s,x,u0,d,v3,h.q.ha,ut,erz,az,j,l,n,y,y1,u1]
   ·rcases h.cash67 with u5|⟨u5,y⟩;exact f0 Yd 1 n u5;rcases fee73 with ⟨u1,v0⟩|⟨u1,v0,y9⟩;linarith only[ζ,m,s,x,u0,v4,d,h.q.ha,h.cz,av,erz,az,j,l,v5,y,v0];linarith only[ζ,m,s,x,u0,v4,d,h.q.ha,av,erz,az,j,l,v5,y,v0,y9]
  ·have fee73:=uih (by decide) j mix
   try simp only[ubq,auxSpec] at fee73
   rcases h.noGPay with n|⟨n,v2⟩|n
   ·exact r0 Y17 1 u0 d v3 h.b0 h.so az y4 j n
   ·rcases h.cash67 with u5|⟨u5,y⟩
    ·exact f0 Yd 1 n u5
    ·rcases fee73 with ⟨u1,v0⟩
     ·linarith only[ζ,m,s,x,u0,v4,d,h.cz,av,yn,ya,erz,az,j,l,v2,y,v0]
   ·rcases h.ucJ with ⟨u5,y⟩|⟨u5,y⟩|⟨u5,y,y1,v6⟩|⟨u5,y,y1,v6⟩|⟨u5,y,y1,v6⟩|⟨u5,y,y1,v6⟩|⟨u5,y,y1,v6⟩
    ·rcases h.cash67 with u1|⟨u1,v0⟩
     ·exact f0 Yd 1 u5 u1
     ·rcases fee73 with ⟨u9,u6⟩
      ·linarith only[ζ,m,s,x,v4,d,h.cz,h.oddLimit,ur,yn,erz,az,y4,j,l,u5,v0,u6]
    ·rcases fee73 with ⟨u1,v0⟩
     ·linarith only[ζ,m,s,x,d,v3,h.cz,u3,u8,ut,ez,ezr,j,l,n,y,v0]
    ·rcases fee73 with ⟨u1,v0⟩
     ·linarith only[ζ,m,s,x,u0,d,h.cz,u3,ut,ez,erz,j,l,n,u5,v6,v0]
    ·rcases fee73 with ⟨u1,v0⟩
     ·linarith only[ζ,m,s,x,y0,v4,d,h.cz,u3,u8,un,ezr,j,l,n,v6,v0]
    ·rcases fee73 with ⟨u1,v0⟩
     ·linarith only[ζ,m,s,x,d,v3,u4,h.cz,ut,ez,erz,j,l,u5,y1,v6,v0]
    ·rcases h.vCases with u1|⟨u1,v0,y9,w3,w4,y7⟩
     ·rcases fee73 with ⟨u9,u6⟩
      ·linarith only[ζ,m,s,x,h.cz,u3,re,ut,ue,ez,j,l,n,u5,v6,u1,u6]
     ·obtain ⟨ve,vr,vw,_⟩:=y8 u1
      rcases fee73 with ⟨u9,u6⟩
      ·linarith only[ζ,m,s,x,v4,h.cz,u8,j,l,n,v6,u1,v0,y7,ve,vr,u6]
    ·rcases h.vCases with u1|⟨u1,v0,y9,w3,w4,y7⟩
     ·rcases fee73 with ⟨u9,u6⟩
      ·linarith only[ζ,m,s,x,h.cz,u3,re,ut,ue,ez,j,l,n,u5,v6,u1,u6]
     ·obtain ⟨ve,vr,vw,_⟩:=y8 u1
      rcases fee73 with ⟨u9,u6⟩
      ·linarith only[ζ,m,s,x,v4,h.cz,u8,j,l,n,v6,u1,v0,y7,ve,vr,u6]
  ·have fee73:=uiS (by decide) j mix
   try simp only[ubq,auxSpec] at fee73
   rcases h.noGPay with n|⟨n,v2⟩|n
   ·exact r0 Y17 2 u0 d v3 h.b0 h.so az y4 j n
   ·rcases h.cash67 with u5|⟨u5,y⟩
    ·exact f0 Yd 1 n u5
    ·rcases fee73 with ⟨u1,v0⟩
     ·linarith only[ζ,m,s,x,u0,v4,d,h.cz,av,yn,ya,erz,az,j,l,v2,y,v0]
   ·rcases h.ucJ with ⟨u5,y⟩|⟨u5,y⟩|⟨u5,y,y1,v6⟩|⟨u5,y,y1,v6⟩|⟨u5,y,y1,v6⟩|⟨u5,y,y1,v6⟩|⟨u5,y,y1,v6⟩
    ·rcases h.cash67 with u1|⟨u1,v0⟩
     ·exact f0 Yd 1 u5 u1
     ·rcases fee73 with ⟨u9,u6⟩
      ·linarith only[ζ,m,s,x,v4,d,h.cz,h.oddLimit,ur,yn,erz,az,y4,j,l,u5,v0,u6]
    ·rcases fee73 with ⟨u1,v0⟩
     ·linarith only[ζ,m,s,x,d,v3,h.cz,u3,u8,ut,ez,ezr,j,l,n,y,v0]
    ·rcases fee73 with ⟨u1,v0⟩
     ·linarith only[ζ,m,s,x,u0,d,h.cz,u3,ut,ez,erz,j,l,n,u5,v6,v0]
    ·rcases fee73 with ⟨u1,v0⟩
     ·linarith only[ζ,m,s,x,y0,v4,d,h.cz,u3,u8,un,ezr,j,l,n,v6,v0]
    ·rcases fee73 with ⟨u1,v0⟩
     ·linarith only[ζ,m,s,x,d,v3,u4,h.cz,ut,ez,erz,j,l,u5,y1,v6,v0]
    ·rcases h.vCases with u1|⟨u1,v0,y9,w3,w4,y7⟩
     ·rcases fee73 with ⟨u9,u6⟩
      ·linarith only[ζ,m,s,x,h.cz,u3,re,ut,ue,ez,j,l,n,u5,v6,u1,u6]
     ·obtain ⟨ve,vr,vw,_⟩:=y8 u1
      rcases fee73 with ⟨u9,u6⟩
      ·linarith only[ζ,m,s,x,v4,h.cz,u8,j,l,n,v6,u1,v0,y7,ve,vr,u6]
    ·rcases h.vCases with u1|⟨u1,v0,y9,w3,w4,y7⟩
     ·rcases fee73 with ⟨u9,u6⟩
      ·linarith only[ζ,m,s,x,h.cz,u3,re,ut,ue,ez,j,l,n,u5,v6,u1,u6]
     ·obtain ⟨ve,vr,vw,_⟩:=y8 u1
      rcases fee73 with ⟨u9,u6⟩
      ·linarith only[ζ,m,s,x,v4,h.cz,u8,j,l,n,v6,u1,v0,y7,ve,vr,u6]
  ·have fee73:=ums (by decide) j mix
   try simp only[ubq,auxSpec] at fee73
   rcases fee73 with ⟨n,v2,v5⟩|⟨n,v2,v5⟩|⟨n,v2⟩
   ·rcases h.vCases with u5|⟨u5,y,y1,v6,w9,w0⟩
    ·obtain u1|u1:=h.byR74 15;exact FQ.f6 Yq 0 d ez kwz j u1;rcases h.uCases with u9|⟨u9,u6,y5,u7,k0⟩;rcases h.ucJ with ⟨u2,v1⟩|⟨u2,v1⟩|⟨u2,v1,v7,v9⟩|⟨u2,v1,v7,v9⟩|⟨u2,v1,v7,v9⟩|⟨u2,v1,v7,v9⟩|⟨u2,v1,v7,v9⟩;linarith only[ζ,m,s,y0,v4,h.b0,h.so,h.cz,v8,l,n,v2,v5,u5,u1,u9,u2];obtain o|o:=ubS (ubj a) (by decide) 0;obtain t|t:=step53 w 0;linarith only[ζ,m,s,v4,h.q.hK,h.cz,v8,u8,l,n,v2,v5,u5,u1,u9,t];linarith only[ζ,m,s,d,h.b0,h.so,h.cz,v8,u8,ay,l,n,v2,v5,u1,u9,v1,o,t];obtain t|t:=step53 w 0;linarith only[ζ,m,s,v4,h.q.hK,h.cz,v8,u8,l,n,v2,v5,u5,u1,u9,t];linarith only[ζ,m,s,y0,d,h.b0,h.so,h.cz,v8,u8,ez,j,l,v2,v5,u9,t];linarith only[ζ,m,s,y0,d,h.b0,h.so,h.cz,u8,w2,ez,j,l,v2,v5,u9,v1,v7];linarith only[ζ,m,s,y0,v4,h.b0,h.so,h.cz,u8,j,l,v2,v5,u5,u9,v1,v7,v9];linarith only[ζ,m,s,y0,d,h.b0,h.so,h.cz,u8,w2,ez,j,l,v2,v5,u9,v1,v7];linarith only[ζ,m,s,y0,h.b0,h.so,h.cz,u8,ez,j,l,v2,v5,u5,u9,v1,v7,v9];linarith only[ζ,m,s,y0,d,h.b0,h.so,h.cz,u8,ez,j,l,v2,v5,u9,v1,v7,v9];rcases h.fix with u2|⟨u2,v1,v7⟩;exact f0 Yd 1 u6 u2;linarith only[ζ,m,s,y0,v4,h.cz,v8,uk,j,l,v2,v5,u5,u1,u9,y5,v7]
    ·obtain ⟨ve,vr,vw,_⟩:=y8 u5
     rcases h.neg hz with u1|⟨u1,v0⟩;linarith only[ζ,m,s,v4,h.cz,v8,u8,j,l,v2,v5,u5,v6,w0,ve,u1];linarith only[ζ,m,s,v4,h.cz,v8,u8,kz,j,l,v2,v5,u5,w0,ve,v0]
   ·rcases h.vCases with u5|⟨u5,y,y1,v6,w9,w0⟩
    ·obtain u1|u1:=h.byR74 15;exact FQ.f6 Yq 0 d ez kwz j u1;rcases h.uCases with u9|⟨u9,u6,y5,u7,k0⟩;rcases h.ucJ with ⟨u2,v1⟩|⟨u2,v1⟩|⟨u2,v1,v7,v9⟩|⟨u2,v1,v7,v9⟩|⟨u2,v1,v7,v9⟩|⟨u2,v1,v7,v9⟩|⟨u2,v1,v7,v9⟩;linarith only[ζ,m,s,x,y0,v4,h.b0,h.so,v8,l,n,v2,v5,u5,u1,u9,u2];obtain o|o:=ubS (ubj a) (by decide) 0;obtain t|t:=step53 w 0;linarith only[ζ,m,s,x,v4,h.q.hK,v8,u8,l,n,v2,v5,u5,u1,u9,t];linarith only[ζ,m,s,x,d,h.b0,h.so,v8,u8,ay,l,n,v2,v5,u1,u9,v1,o,t];obtain t|t:=step53 w 0;linarith only[ζ,m,s,x,v4,h.q.hK,v8,u8,l,n,v2,v5,u5,u1,u9,t];linarith only[ζ,m,s,x,y0,d,h.b0,h.so,v8,u8,ez,j,l,v2,v5,u9,t];linarith only[ζ,m,s,x,y0,d,h.b0,h.so,u8,w2,ez,j,l,v2,v5,u9,v1,v7];linarith only[ζ,m,s,x,y0,v4,h.b0,h.so,u8,j,l,v2,v5,u5,u9,v1,v7,v9];linarith only[ζ,m,s,x,y0,d,h.b0,h.so,u8,w2,ez,j,l,v2,v5,u9,v1,v7];linarith only[ζ,m,s,x,y0,h.b0,h.so,u8,ez,j,l,v2,v5,u5,u9,v1,v7,v9];linarith only[ζ,m,s,x,y0,d,h.b0,h.so,u8,ez,j,l,v2,v5,u9,v1,v7,v9];rcases h.fix with u2|⟨u2,v1,v7⟩;exact f0 Yd 1 u6 u2;linarith only[ζ,m,s,x,y0,v4,v8,uk,j,l,v2,v5,u5,u1,u9,y5,v7]
    ·obtain ⟨ve,vr,vw,_⟩:=y8 u5
     rcases h.neg hz with u1|⟨u1,v0⟩;linarith only[ζ,m,s,x,v4,v8,u8,j,l,v2,v5,u5,v6,w0,ve,u1];linarith only[ζ,m,s,x,v4,v8,u8,kz,j,l,v2,v5,u5,w0,ve,v0]
   ·linarith only[ζ,m,s,x,v4,h.cz,v8,ut,uv,uk,ez,kz,kwz,l,n,v2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x:=h.q.hi
  have y:=h.q.hL
  have d:=h.q.hX
  have u0:=h.pay.pos
  have u2:=h.q.hv.2
  have u7:=h.pay.pole.1
  have u8:=h.q.hv.1
  have v0:=h.pay.floor
  have v1:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨j,n⟩|⟨j,n⟩|⟨j,n,u6⟩|⟨j,n,u6⟩|⟨j,n⟩
  ·have fee73:=uib.low mix j
   rcases hf with l|l
   ·rcases fee73 with ⟨m,u1⟩
    ·linarith only[ζ,y,d,x,u2,h.q.hK,h.cz,u0,u7,v0,uv,av,cm,hg,ie,n,l,u1]
   ·rcases fee73 with ⟨m,u1⟩
    ·linarith only[ζ,y,d,x,u8,h.q.ha,h.b0,h.so,h.cz,u0,ut,av,cm,hg,ie,j,n,l,u1]
  ·have fee73:=uib.one mix j (by decide)
   rcases hf with l|l
   ·rcases h.far1 hg more j with m|m
    ·rcases fee73 with ⟨s,t,u9⟩
     ·linarith only[ζ,y,x,u2,h.b0,h.so,h.cz,u0,ut,uv,cm,hg,ie,j,n,l,m,u9]
    ·rcases h.bucket hg with s|⟨s,t⟩|⟨s,t⟩|⟨s,t⟩
     ·exact f0 Yd 2 m s
     ·rcases fee73 with ⟨u3,u4,o⟩
      ·linarith only[ζ,y,d,x,u2,h.b0,h.so,h.cz,u0,ut,uv,ie,j,n,l,m,t,o]
     ·rcases fee73 with ⟨u3,u4,o⟩
      ·linarith only[ζ,y,d,x,u2,h.b0,h.so,h.cz,u0,ut,uv,ie,j,n,l,s,t,o]
     ·rcases fee73 with ⟨u3,u4,o⟩
      ·linarith only[ζ,y,d,x,u2,h.b0,h.so,h.cz,u0,ut,uv,ie,j,n,l,s,t,o]
   ·rcases h.far1 hg more j with m|m
    ·rcases fee73 with ⟨s,t,u9⟩
     ·linarith only[ζ,y,v1,x,u8,h.q.ha,h.b0,h.so,h.cz,u0,u7,av,cm,hg,j,n,l,m,u9]
    ·rcases h.bucket hg with s|⟨s,t⟩|⟨s,t⟩|⟨s,t⟩
     ·exact f0 Yd 2 m s
     ·rcases fee73 with ⟨u3,u4,o⟩
      ·linarith only[ζ,y,d,v1,x,u8,h.q.ha,h.b0,h.so,h.cz,u0,u7,av,j,n,l,m,t,o]
     ·rcases fee73 with ⟨u3,u4,o⟩
      ·linarith only[ζ,y,d,v1,x,u8,h.q.ha,h.b0,h.so,h.cz,u0,u7,av,j,n,l,s,t,o]
     ·rcases fee73 with ⟨u3,u4,o⟩
      ·linarith only[ζ,y,d,v1,x,u8,h.q.ha,h.b0,h.so,h.cz,u0,u7,av,j,n,l,s,t,o]
  ·have fee73:=uib.middle mix j (by decide) hp
   rcases id hp with l|⟨l,u5⟩|l;exact g0 Y14 1 j l;rcases fee73 with ⟨m,u1,v2⟩|⟨m,u1⟩;linarith only[ζ,d,x,h.b0,h.so,h.cz,u0,ut,uv,cm,hg,ie,gr,her,j,u6,u5,v2];exact g0 Y14 2 l m;rcases fee73 with ⟨m,u1,v2⟩|⟨m,u1⟩;exact g0 Y14 3 l m;linarith only[ζ,y,d,x,u2,h.cz,v0,ut,uv,av,cm,ie,gr,her,hw,u6,l,u1]
  ·have fee73:=uib.high mix j (by decide) (by decide)
   rcases fee73 with ⟨l,u5⟩
   ·linarith only[ζ,y,d,x,u2,h.cz,v0,ut,uv,av,cm,ie,gr,her,hw,j,u6,u5]
  ·have fee73:=uib.high mix j (by decide) (by decide)
   rcases fee73 with ⟨l,u5⟩
   ·linarith only[ζ,y,d,x,u2,h.cz,v0,ut,uv,av,cm,ie,gr,her,hw,j,n,u5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.pay.pos
  have s:=h.q.hi
  have o:=h.q.he.1
  have u0:=h.q.hc
  have u2:=h.pay.pole.1
  have u4:=h.q.ha
  have v0:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=unO (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[ubq,auxSpec,Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with j|j
    ·have m:=j
     obtain ⟨l,u6⟩:=mixCell
     linarith only[ζ,u0,o,s,v0,u4,h.b0,h.so,h.cz,n,u2,av,hg,hk,hL,hX,wax1,j,l,u6]
    ·rcases uca nuq with m|⟨m,u1⟩
     ·have l:=j
      obtain ⟨x,d⟩:=mixCell
      linarith only[ζ,u0,s,h.q.hv.2,h.b0,h.so,h.cz,n,ut,uv,hg,ie,hk,hL,hX,wax1,j,x,d]
     ·have l:=j
      obtain ⟨x,d⟩:=mixCell
      exact FQ.f2 Y13 0 hg u1 x
   ·rcases nu with j|j
    ·have m:=j
     obtain ⟨l,u6,u7,v1⟩:=mixCell
     linarith only[ζ,u0,o,s,v0,u4,h.b0,h.so,h.cz,n,u2,av,hg,hk,wax1,wax2,wax3,j,l,v1]
    ·rcases uca nuq with m|⟨m,u1⟩
     ·have l:=j
      obtain ⟨x,d,v2,u3⟩:=mixCell
      linarith only[ζ,u0,s,h.q.hv.2,h.b0,h.so,h.cz,n,ut,uv,hg,ie,hk,wax1,wax2,wax3,j,x,u3]
     ·have l:=j
      obtain ⟨x,d,v2,u3⟩:=mixCell
      exact FQ.f2 Y13 1 hg u1 x
   ·rcases nu with j|j
    ·have m:=j
     obtain ⟨l,u6,u7,v1⟩:=mixCell
     linarith only[ζ,u0,o,s,v0,u4,h.b0,h.so,h.cz,n,u2,av,hg,hk,wax1,wax2,wax3,j,l,v1]
    ·rcases uca nuq with m|⟨m,u1⟩
     ·have l:=j
      obtain ⟨x,d,v2,u3⟩:=mixCell
      obtain u8|u8:=h.byR74 31;linarith only[ζ,u0,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,n,um,ut,hk,g0x0,wax1,wax2,wax3,j,m,u3,u8];obtain u9|u9:=step53 w 42;rcases h.fix with u5|⟨u5,v3,v4⟩;linarith only[ζ,u0,o,s,h.cz,n,ut,ie,hk,g0x0,wax1,wax2,wax3,u3,u8,u9,u5];linarith only[ζ,u0,o,s,h.cz,n,um,av,hk,g0x0,wax1,wax2,wax3,u3,u8,u9,v3,v4];obtain u5|u5:=step53 k 21;linarith only[ζ,u0,v0,h.b0,h.so,h.cz,n,um,ut,ie,hk,g0x0,wax1,wax2,wax3,u3,u8,u5];linarith only[ζ,u0,s,h.b0,h.so,h.cz,n,ut,uv,ie,hk,g0x0,wax1,wax2,wax3,u3,u9,u5]
     ·have l:=j
      obtain ⟨x,d,v2,u3⟩:=mixCell
      exact FQ.f2 Y13 2 hg u1 x
   ·rcases nu with j|j
    ·have m:=j
     obtain ⟨l,u6,u7⟩:=mixCell
     linarith only[ζ,u0,o,s,u4,h.q.hs,h.b0,h.so,h.cz,n,u2,av,hg,hk,rv,lmu,xmu,wax2,j,u7]
    ·have m:=j
     obtain ⟨l,u6,u7⟩:=mixCell
     linarith only[ζ,u0,o,s,h.q.hr,h.q.hs,h.cz,n,u2,ut,uk,rv,g0x0,wax0,wax1,wax2,u7]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by clear ζ;omega)
   simp only[ubq,auxSpec] at y2
   have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain j|j:=nu2;rcases nu with m|m;linarith only[ζ,o,s,v0,u4,h.b0,h.so,h.cz,n,u2,av,cm,hk,hX,lmu2,xmu2,g0x0,y2,y,j,m];linarith only[ζ,o,s,u4,h.b0,h.so,h.cz,n,u2,un,av,cm,hk,lmu2,xmu2,xmu,g0x0,y2,y,j,m];rcases uca nuq2 with m|⟨m,u1⟩;rcases nu with l|l;linarith only[ζ,o,s,u4,h.b0,h.so,h.cz,n,u2,un,av,cm,hs,xmu2,lmu,xmu,g0x0,y2,y,j,l];linarith only[ζ,s,h.b0,h.so,h.cz,n,u2,ut,uv,cm,ie,hk,lmu2,xmu2,g0x0,y2,y,j,m,l];rcases nu with l|l;linarith only[ζ,o,s,u4,h.b0,h.so,h.cz,n,un,ut,av,cm,hs,rv,lmu,xmu,g0x0,y2,y,u1,l];rcases h.bucket hg with x|⟨x,d⟩|⟨x,d⟩|⟨x,d⟩;exact f0 Yd 2 g0x0 x;linarith only[ζ,o,s,h.q.hr,h.q.hs,h.cz,n,u2,ut,uk,rv,xmu2,g0x0,y2,y,m,u1,l,d];linarith only[ζ,o,s,h.q.hr,h.q.hs,h.cz,n,u2,ut,uk,rv,xmu2,y2,y,m,u1,l,x,d];linarith only[ζ,o,s,h.q.hK,h.b0,h.so,h.cz,n,ut,ur,cm,hk,rv,xmu,y2,y,m,u1,l,d]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=high.eq
  have o:=h.q.hc
  have d:=h.q.hX
  have u0:=h.q.hL
  have u1:=h.q.he.1
  have u2:=h.q.hi
  have u4:=h.q.hv.1
  have u5:=h.pay.pos
  have u7:=high.w2
  have u8:=h.pay.pole.1
  have v1:=h.q.he.2
  have v3:=h.q.ha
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
   ·exact r0 Y17 3 u4 h.q.hv.2 v3 h.b0 h.so hg hw n wax0
   ·exact r0 Y17 4 u4 h.q.hv.2 v3 h.b0 h.so hg hw n wax0
   ·rcases fee73 with ⟨l,m,x⟩
    ·linarith only[ζ,o,d,u4,v3,h.b0,h.so,h.cz,u5,u8,av,hg,ie,hw,n,wax0,wax1,wax2,x]
   ·rcases fee73 with ⟨l,m⟩
    ·obtain j|j:=h.byR74 57;linarith only[ζ,o,u0,d,u4,v3,h.b0,h.cz,u5,u8,av,hg,ie,la,n,wax0,wax1,m,j];linarith only[ζ,o,u0,d,u1,u2,h.b0,h.so,h.cz,u5,ut,av,ie,n,g0x0,wax0,wax1,m,j]
   ·rcases fee73 with ⟨l,m,x,s⟩
    ·linarith only[ζ,o,u1,u2,h.b0,h.cz,u5,u8,ut,av,hg,ie,la,n,wax0,wax1,wax2,wax3,s]
   ·rcases fee73 with ⟨l,m,x⟩
    ·obtain j|j:=step53 r 89;linarith only[ζ,o,u0,u4,v3,h.b0,h.cz,u5,u8,av,hg,ie,la,n,wax0,wax1,wax2,x,j];rcases h.vCases with u3|⟨u3,u6,v4,y4,y5,y0⟩;rcases h.uCases with v0|⟨v0,y1,y3,y6,y8⟩;obtain v5|v5:=step53 a 0;linarith only[ζ,o,u0,u1,u2,h.cz,u5,u8,n,g0x0,wax0,wax1,wax2,x,j,u3,v0,v5];obtain v6|v6:=step53 k 83;linarith only[ζ,o,u0,u4,h.b0,h.so,h.cz,u5,u8,ie,g0x0,wax0,wax1,wax2,x,j,v0,v6];linarith only[ζ,o,u0,u1,u2,h.cz,u5,u8,hg,n,wax0,wax1,wax2,x,u3,v0,v5,v6];linarith only[ζ,o,u0,u1,u2,h.b0,h.so,h.cz,u5,um,hg,n,wax0,wax1,wax2,x,u3,y1,y3];linarith only[ζ,o,u0,u2,h.b0,h.so,h.cz,u5,u8,hg,ie,n,wax0,wax1,wax2,x,u3,u6,y0]
   ·rcases h.ubv high with ⟨l,m⟩|⟨l,m,x,s⟩|⟨l,m,x,s⟩|⟨l,m,x,s,v2⟩|⟨l,m,x,s,v2⟩
    ·rcases h.cash67 with j|⟨j,t⟩
     ·exact f0 Yd 1 l j
     ·rcases fee73 with ⟨u3,u6,v4,_⟩
      ·linarith only[ζ,o,d,u1,u2,h.cz,av,ie,lm,n,u7,g0x0,wax0,wax1,wax2,l,t,v4]
    ·rcases fee73 with ⟨j,t,u9,_⟩
     ·obtain u3|u3:=h.byR74 42;obtain v0|v0:=step53 p 373;exact FQ.f9 Yr 0 v1 u4 h.q.hv.2 n g0x0 wax0 m s u3 v0;linarith only[ζ,o,d,v1,u4,v3,h.cz,ut,hg,lm,u7,wax0,wax1,wax2,l,u9,u3,v0];linarith only[ζ,o,d,u2,h.cz,ut,ie,n,g0x0,wax0,wax1,wax2,l,m,x,s,u9,u3]
    ·rcases h.vCases with j|⟨j,t,u9,v7,v8,v9⟩
     ·rcases fee73 with ⟨u3,u6,v4,_⟩
      ·linarith only[ζ,o,d,v1,h.cz,ut,lm,n,high.w5,g0x0,wax0,wax1,wax2,l,m,s,j,v4]
     ·exact FQ.f6 Yq 1 v1 u2 u7 x j t
    ·rcases fee73 with ⟨j,t,u9,_⟩
     ·linarith only[ζ,o,d,u1,u4,h.cz,ut,ie,lm,n,g0x0,wax0,wax1,wax2,l,m,s,u9]
    ·rcases fee73 with ⟨j,t,u9,_⟩
     ·linarith only[ζ,o,d,u1,u4,h.cz,ut,ie,lm,n,g0x0,wax0,wax1,wax2,l,m,s,u9]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨l,m⟩|⟨l,m,x,s⟩|⟨l,m,x,s⟩|⟨l,m,x,s,v2⟩|⟨l,m,x,s,v2⟩
     ·rcases h.cash67 with j|⟨j,t⟩
      ·exact f0 Yd 1 l j
      ·rcases fee73 with ⟨u3,u6⟩
       ·linarith only[ζ,o,u0,d,u1,u2,h.cz,av,ie,lm,n,u7,g0x0,wax0,y7,l,t,u6]
     ·rcases fee73 with ⟨j,t⟩
      ·linarith only[ζ,o,u0,d,u1,u2,u4,h.cz,ut,n,u7,g0x0,wax0,y7,l,m,s,t]
     ·rcases h.vCases with j|⟨j,t,u9,v7,v8,v9⟩
      ·rcases fee73 with ⟨u3,u6⟩
       ·linarith only[ζ,o,u0,d,v1,h.cz,ut,lm,n,high.w5,g0x0,wax0,y7,l,m,s,j,u6]
      ·exact FQ.f6 Yq 1 v1 u2 u7 x j t
     ·rcases fee73 with ⟨j,t⟩
      ·linarith only[ζ,o,u0,d,u1,u4,h.cz,ut,ie,lm,n,g0x0,wax0,y7,l,m,s,t]
     ·rcases fee73 with ⟨j,t⟩
      ·linarith only[ζ,o,u0,d,u1,u4,h.cz,ut,ie,lm,n,g0x0,wax0,y7,l,m,s,t]
    ·rcases h.ubv high with ⟨l,m⟩|⟨l,m,x,s⟩|⟨l,m,x,s⟩|⟨l,m,x,s,v2⟩|⟨l,m,x,s,v2⟩
     ·rcases h.cash67 with j|⟨j,t⟩
      ·exact f0 Yd 1 l j
      ·rcases fee73 with ⟨u3,u6⟩
       ·linarith only[ζ,o,u0,d,u1,u2,h.cz,av,ie,lm,n,u7,g0x0,wax1,ge8,l,t,u6]
     ·rcases fee73 with ⟨j,t⟩
      ·linarith only[ζ,o,u0,d,u1,u2,u4,h.cz,ut,n,u7,g0x0,wax1,ge8,l,m,s,t]
     ·rcases h.vCases with j|⟨j,t,u9,v7,v8,v9⟩
      ·rcases fee73 with ⟨u3,u6⟩
       ·linarith only[ζ,o,u0,d,v1,h.cz,ut,lm,n,high.w5,g0x0,wax1,ge8,l,m,s,j,u6]
      ·exact FQ.f6 Yq 1 v1 u2 u7 x j t
     ·rcases fee73 with ⟨j,t⟩
      ·linarith only[ζ,o,u0,d,u1,u4,h.cz,ut,ie,lm,n,g0x0,wax1,ge8,l,m,s,t]
     ·rcases fee73 with ⟨j,t⟩
      ·linarith only[ζ,o,u0,d,u1,u4,h.cz,ut,ie,lm,n,g0x0,wax1,ge8,l,m,s,t]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear ζ;omega)
   simp only[ubq,auxSpec] at y2
   linarith only[ζ,u0,d,u1,u2,h.b0,h.so,h.cz,u5,u8,un,av,lm,n,u7,g0x0,g0x1,y,y2]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear ζ;omega)
   simp only[ubq,auxSpec] at y2
   linarith only[ζ,u0,d,u1,u2,h.b0,h.cz,u5,u8,ut,av,lm,la,n,u7,g0x0,g0x1,y,y2]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear ζ;omega)
   simp only[ubq,auxSpec] at y2
   linarith only[ζ,u0,d,u1,u2,h.b0,h.cz,u5,u8,ut,av,lm,la,n,u7,g0x0,g0x1,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay72PriceProofG12863x363



section ProofsLocalPay72PriceProofG12863x355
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
theorem uCg5:MixRules62 .aux 128 ⟨30000003000,30000003000,-29999997000,3190796784,19386661036,-22577441820,3190788784,0,5398527700,5000,1128872591,2031975764,-17341589694,3085961213,1258625361,1000345077,176795138⟩ 514326852:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t:=h.q.hc
  have x:=h.q.hL
  have y:=h.q.hX
  have o:=h.q.he.1
  have d:=h.q.hv.1
  have u1:=h.q.hr
  have u2:=h.q.hv.2
  have u3:=h.limit
  have v3:=h.pay.pole.1
  have v6:=h.q.hi
  have v7:=h.pay.pos
  have y0:=hz.hw
  have y2:=h.pay.floor
  have y4:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨m,n,y7,y8⟩|⟨m,n⟩|⟨m,n⟩|⟨m,n⟩|⟨m,n⟩
  ·have fee73:=uo5 (by decide) m mix
   try simp only[ubq,auxSpec] at fee73
   rcases fee73 with ⟨l,v2,v5,y1⟩|⟨l,v2,v5,y1,w0⟩;linarith only[ζ,t,v6,h.b0,h.so,h.cz,v7,v3,un,ue,ezr,kwz,m,n,y7,y8,y1];linarith only[ζ,t,v6,h.b0,h.so,v7,v3,un,ue,ezr,kwz,m,n,y7,y8,y1,w0]
  ·have fee73:=ukU (by decide) m mix
   try simp only[ubq,auxSpec] at fee73
   rcases h.fix with l|⟨l,v2,v5⟩
   ·rcases fee73 with ⟨u7,s⟩|⟨u7,s,v4⟩
    ·rcases h.noGPay with u5|⟨u5,u4⟩|u5
     ·linarith only[o,d,u2,h.b0,h.so,az,y0,m,u5]
     ·exact f0 Yd 0 l u5
     ·rcases h.ucJ with ⟨v0,u8⟩|⟨v0,u8⟩|⟨v0,u8,v8,u6⟩|⟨v0,u8,v8,u6⟩|⟨v0,u8,v8,u6⟩|⟨v0,u8,v8,u6⟩|⟨v0,u8,v8,u6⟩
      ·exact f0 Yd 0 l v0
      ·linarith only[ζ,t,x,y,d,u2,h.cz,u3,v3,ut,ez,ezr,m,n,s,u5,u8]
      ·rcases h.ucM with u0|u0|u0|u0|⟨u0,v9⟩|u0|u0|u0;exact f0 Yd 0 l u0;exact g0 Y14 0 u8 u0;linarith only[ζ,t,x,y,o,d,u1,h.cz,ut,erz,m,n,l,s,v8,u6,u0];linarith only[ζ,t,x,y,o,d,u2,h.cz,u3,y2,ut,erz,m,n,l,s,u0];linarith only[ζ,t,x,y,o,u2,u1,h.cz,u3,v3,un,ezr,m,n,s,u0,v9];linarith only[ζ,t,x,y,o,d,u2,u1,h.cz,ut,erz,m,n,l,s,v8,u0];linarith only[ζ,t,x,y,o,d,u2,u1,h.cz,u3,ut,erz,m,n,l,s,u0];linarith only[ζ,t,x,y,o,d,u2,u1,h.cz,u3,ut,erz,m,n,l,s,u0]
      ·rcases h.zero67 with u0|u0|u0|⟨u0,v9⟩|u0|u0|u0;exact f0 Yd 0 l u0;exact g0 Y14 0 u8 u0;rcases h.ucM with j|j|j|j|⟨j,u9⟩|j|j|j;exact f0 Yd 0 l j;exact g0 Y14 0 u8 j;linarith only[ζ,t,x,y,o,d,u1,h.cz,ut,erz,m,n,l,s,u6,u0,j];linarith only[ζ,t,x,y,o,d,h.cz,u3,ut,ez,erz,m,n,l,s,u6,j];linarith only[ζ,t,x,y,o,d,u1,h.cz,u3,ut,ez,erz,m,n,l,s,u9];linarith only[ζ,t,x,y,o,u2,u1,h.cz,ut,ezr,erz,m,n,l,s,u6,j];linarith only[ζ,t,x,y,o,d,u1,h.cz,u3,ut,ez,erz,m,n,l,s,j];linarith only[ζ,t,x,y,o,d,u1,h.cz,u3,ut,ez,erz,m,n,l,s,j];rcases h.ucM with j|j|j|j|⟨j,u9⟩|j|j|j;exact f0 Yd 0 l j;exact g0 Y14 0 u8 j;linarith only[ζ,t,x,y,o,u1,h.cz,ut,ezr,erz,m,n,l,s,u0,v9,j];linarith only[ζ,t,x,y,o,d,h.cz,u3,ut,ez,erz,m,n,l,s,u0,j];linarith only[ζ,t,x,y,o,d,u2,u1,h.cz,u3,ut,erz,m,n,l,s,u9];linarith only[ζ,t,x,y,o,u2,u1,h.cz,ut,ezr,erz,m,n,l,s,u6,j];linarith only[ζ,t,x,y,o,d,u2,u1,h.cz,u3,ut,erz,m,n,l,s,j];linarith only[ζ,t,x,y,o,d,u2,u1,h.cz,u3,ut,erz,m,n,l,s,j];linarith only[ζ,t,x,y,o,u2,u1,h.cz,ut,ezr,erz,m,n,l,s,u6,u0];rcases h.ucM with j|j|j|j|⟨j,u9⟩|j|j|j;exact f0 Yd 0 l j;exact g0 Y14 0 u8 j;linarith only[ζ,t,x,y,o,u1,h.cz,v3,ut,ezr,erz,m,n,s,u6,u0,j];linarith only[ζ,t,x,y,o,d,h.cz,u3,ut,ez,erz,m,n,l,s,u6,j];linarith only[ζ,t,x,y,o,d,u2,u1,h.cz,u3,ut,erz,m,n,l,s,u9];linarith only[ζ,t,x,y,o,u2,u1,h.cz,ut,ezr,erz,m,n,l,s,u6,j];linarith only[ζ,t,x,y,o,d,u2,u1,h.cz,u3,ut,erz,m,n,l,s,j];linarith only[ζ,t,x,y,o,d,u2,u1,h.cz,u3,ut,erz,m,n,l,s,j];rcases h.ucM with j|j|j|j|⟨j,u9⟩|j|j|j;exact f0 Yd 0 l j;exact g0 Y14 0 u8 j;linarith only[ζ,t,x,y,o,u1,h.cz,ut,ezr,erz,m,n,l,s,u6,u0,j];linarith only[ζ,t,x,y,o,d,h.cz,u3,ut,ez,erz,m,n,l,s,u0,j];linarith only[ζ,t,x,y,o,d,u2,u1,h.cz,u3,ut,erz,m,n,l,s,u9];linarith only[ζ,t,x,y,o,u2,u1,h.cz,ut,ezr,erz,m,n,l,s,u6,j];linarith only[ζ,t,x,y,o,d,u2,u1,h.cz,u3,ut,erz,m,n,l,s,j];linarith only[ζ,t,x,y,o,d,u2,u1,h.cz,u3,ut,erz,m,n,l,s,j]
      ·linarith only[ζ,t,x,y,d,u2,u1,h.cz,ut,ez,erz,m,n,l,s,v8,u6]
      ·rcases h.zero67 with u0|u0|u0|⟨u0,v9⟩|u0|u0|u0;exact f0 Yd 0 l u0;exact g0 Y14 0 u8 u0;rcases h.ucM with j|j|j|j|⟨j,u9⟩|j|j|j;exact f0 Yd 0 l j;exact g0 Y14 0 u8 j;linarith only[ζ,t,x,y,o,d,u1,h.cz,ut,erz,m,n,l,s,u6,u0,j];linarith only[ζ,t,x,y,o,h.cz,u3,ut,ez,erz,y0,m,n,l,s,u6,j];linarith only[ζ,t,x,y,o,d,u1,h.cz,u3,ut,ez,erz,m,n,l,s,u9];linarith only[ζ,t,x,y,o,d,u1,h.cz,ut,ez,erz,m,n,l,s,u6,j];linarith only[ζ,t,x,y,o,d,u1,h.cz,u3,ut,ez,erz,m,n,l,s,j];linarith only[ζ,t,x,y,o,d,u1,h.cz,u3,ut,ez,erz,m,n,l,s,j];rcases h.ucM with j|j|j|j|⟨j,u9⟩|j|j|j;exact f0 Yd 0 l j;exact g0 Y14 0 u8 j;linarith only[ζ,t,x,y,o,u1,h.cz,ut,ezr,erz,m,n,l,s,u6,v9,j];linarith only[ζ,t,x,y,o,d,h.cz,u3,ut,ez,erz,m,n,l,s,u0,j];linarith only[ζ,t,x,y,o,u2,u1,h.cz,u3,ut,erz,m,n,l,s,j,u9];linarith only[ζ,t,x,y,o,d,u2,u1,h.cz,ut,erz,m,n,l,s,u6,j];linarith only[ζ,t,x,y,o,d,u2,u1,h.cz,u3,ut,erz,m,n,l,s,j];linarith only[ζ,t,x,y,o,d,u2,u1,h.cz,u3,ut,erz,m,n,l,s,j];linarith only[ζ,t,x,y,o,d,u2,u1,h.cz,ut,erz,m,n,l,s,u6,u0];rcases h.ucM with j|j|j|j|⟨j,u9⟩|j|j|j;exact f0 Yd 0 l j;exact g0 Y14 0 u8 j;linarith only[ζ,t,x,y,o,u1,h.cz,v3,ut,ezr,erz,m,n,s,u6,u0,j];linarith only[ζ,t,x,y,o,d,h.cz,u3,ut,ez,erz,m,n,l,s,u0,j];linarith only[ζ,t,x,y,o,d,u2,u1,h.cz,u3,ut,erz,m,n,l,s,u9];linarith only[ζ,t,x,y,o,d,u2,u1,h.cz,ut,erz,m,n,l,s,u6,j];linarith only[ζ,t,x,y,o,d,u2,u1,h.cz,u3,ut,erz,m,n,l,s,j];linarith only[ζ,t,x,y,o,d,u2,u1,h.cz,u3,ut,erz,m,n,l,s,j];rcases h.ucM with j|j|j|j|⟨j,u9⟩|j|j|j;exact f0 Yd 0 l j;exact g0 Y14 0 u8 j;linarith only[ζ,t,x,y,o,u1,h.cz,ut,ezr,erz,m,n,l,s,u6,u0,j];linarith only[ζ,t,x,y,o,d,h.cz,u3,ut,ez,erz,m,n,l,s,u0,j];linarith only[ζ,t,x,y,o,d,u2,u1,h.cz,u3,ut,erz,m,n,l,s,u9];linarith only[ζ,t,x,y,o,d,u2,u1,h.cz,ut,erz,m,n,l,s,u6,j];linarith only[ζ,t,x,y,o,d,u2,u1,h.cz,u3,ut,erz,m,n,l,s,j];linarith only[ζ,t,x,y,o,d,u2,u1,h.cz,u3,ut,erz,m,n,l,s,j]
      ·rcases h.zero67 with u0|u0|u0|⟨u0,v9⟩|u0|u0|u0;exact f0 Yd 0 l u0;exact g0 Y14 0 u8 u0;rcases h.ucM with j|j|j|j|⟨j,u9⟩|j|j|j;exact f0 Yd 0 l j;exact g0 Y14 0 u8 j;linarith only[ζ,t,x,y,o,d,u1,h.cz,ut,erz,m,n,l,s,u6,u0,j];linarith only[ζ,t,x,y,o,h.cz,u3,ut,ez,erz,y0,m,n,l,s,u6,j];linarith only[ζ,t,x,y,o,u1,h.cz,u3,v3,un,ez,ezr,m,n,s,j,u9];linarith only[ζ,t,x,y,o,d,u1,h.cz,ut,ez,erz,m,n,l,s,u6,j];linarith only[ζ,t,x,y,o,d,u1,h.cz,u3,ut,ez,erz,m,n,l,s,j];linarith only[ζ,t,x,y,o,d,u1,h.cz,u3,ut,ez,erz,m,n,l,s,j];rcases h.ucM with j|j|j|j|⟨j,u9⟩|j|j|j;exact f0 Yd 0 l j;exact g0 Y14 0 u8 j;linarith only[ζ,t,x,y,o,u1,h.cz,ut,ezr,erz,m,n,l,s,u6,v9,j];linarith only[ζ,t,x,y,o,h.cz,u3,ut,ez,erz,y0,m,n,l,s,u0,j];linarith only[ζ,t,x,y,o,u2,u1,h.cz,u3,ut,erz,m,n,l,s,j,u9];linarith only[ζ,t,x,y,o,d,u2,u1,h.cz,ut,erz,m,n,l,s,u6,j];linarith only[ζ,t,x,y,o,d,u2,u1,h.cz,u3,ut,erz,m,n,l,s,j];linarith only[ζ,t,x,y,o,d,u2,u1,h.cz,u3,ut,erz,m,n,l,s,j];linarith only[ζ,t,x,y,o,d,u2,u1,h.cz,ut,erz,m,n,l,s,u6,u0];rcases h.ucM with j|j|j|j|⟨j,u9⟩|j|j|j;exact f0 Yd 0 l j;exact g0 Y14 0 u8 j;linarith only[ζ,t,x,y,o,u1,h.cz,v3,ut,ezr,erz,m,n,s,u6,u0,j];linarith only[ζ,t,x,y,o,d,h.cz,u3,ut,ez,erz,m,n,l,s,u0,j];linarith only[ζ,t,x,y,o,d,u2,u1,h.cz,u3,ut,erz,m,n,l,s,u9];linarith only[ζ,t,x,y,o,d,u2,u1,h.cz,ut,erz,m,n,l,s,u6,j];linarith only[ζ,t,x,y,o,d,u2,u1,h.cz,u3,ut,erz,m,n,l,s,j];linarith only[ζ,t,x,y,o,d,u2,u1,h.cz,u3,ut,erz,m,n,l,s,j];rcases h.ucM with j|j|j|j|⟨j,u9⟩|j|j|j;exact f0 Yd 0 l j;exact g0 Y14 0 u8 j;linarith only[ζ,t,x,y,o,u1,h.cz,ut,ezr,erz,m,n,l,s,u6,u0,j];linarith only[ζ,t,x,y,o,d,h.cz,u3,ut,ez,erz,m,n,l,s,u0,j];linarith only[ζ,t,x,y,o,d,u2,u1,h.cz,u3,ut,erz,m,n,l,s,u9];linarith only[ζ,t,x,y,o,d,u2,u1,h.cz,ut,erz,m,n,l,s,u6,j];linarith only[ζ,t,x,y,o,d,u2,u1,h.cz,u3,ut,erz,m,n,l,s,j];linarith only[ζ,t,x,y,o,d,u2,u1,h.cz,u3,ut,erz,m,n,l,s,j]
    ·rcases h.noGPay with u5|⟨u5,u4⟩|u5;linarith only[o,d,u2,h.b0,h.so,az,y0,m,u5];exact f0 Yd 0 l u5;linarith only[ζ,t,x,y,o,d,u2,h.q.ha,ut,erz,az,m,n,l,s,v4,u5]
   ·rcases h.cash67 with u7|⟨u7,s⟩;exact f0 Yd 1 l u7;rcases fee73 with ⟨u5,u4⟩|⟨u5,u4,w1⟩;linarith only[ζ,t,x,y,o,d,u2,u1,h.q.ha,h.cz,y2,ezr,erz,m,n,s,u4];linarith only[ζ,t,x,y,o,d,u2,u1,h.q.ha,y2,ezr,erz,m,n,s,u4,w1]
  ·have fee73:=uih (by decide) m mix
   try simp only[ubq,auxSpec] at fee73
   rcases h.noGPay with l|⟨l,v2⟩|l
   ·linarith only[o,d,u2,h.b0,h.so,az,y0,m,l]
   ·rcases h.cash67 with u7|⟨u7,s⟩
    ·exact f0 Yd 1 l u7
    ·rcases fee73 with ⟨u5,u4⟩
     ·linarith only[ζ,t,x,y,o,d,u2,u1,h.cz,y2,av,ezr,erz,m,n,s,u4]
   ·rcases h.ucJ with ⟨u7,s⟩|⟨u7,s⟩|⟨u7,s,v4,v1⟩|⟨u7,s,v4,v1⟩|⟨u7,s,v4,v1⟩|⟨u7,s,v4,v1⟩|⟨u7,s,v4,v1⟩
    ·rcases h.cash67 with u5|⟨u5,u4⟩
     ·exact f0 Yd 1 u7 u5
     ·rcases fee73 with ⟨v0,u8⟩
      ·linarith only[ζ,t,x,y,o,d,u2,h.cz,av,ezr,erz,az,m,n,l,u4,u8]
    ·rcases fee73 with ⟨u5,u4⟩
     ·linarith only[ζ,t,x,y,d,u2,h.cz,u3,v3,ut,ez,ezr,m,n,l,s,u4]
    ·rcases fee73 with ⟨u5,u4⟩
     ·linarith only[ζ,t,x,y,o,d,u2,h.cz,u3,ut,erz,m,n,l,u7,v1,u4]
    ·rcases fee73 with ⟨u5,u4⟩
     ·linarith only[ζ,t,x,y,d,u2,h.cz,u3,v3,un,ez,ezr,m,n,l,v1,u4]
    ·rcases fee73 with ⟨u5,u4⟩
     ·linarith only[ζ,t,x,y,d,u2,u1,h.cz,ut,ez,erz,m,n,u7,v4,v1,u4]
    ·rcases fee73 with ⟨u5,u4⟩
     ·linarith only[ζ,t,x,y,d,u2,h.cz,u3,v3,ut,ez,ezr,m,n,l,v1,u4]
    ·rcases fee73 with ⟨u5,u4⟩
     ·linarith only[ζ,t,x,y,d,u2,h.cz,u3,v3,ut,ez,ezr,m,n,l,v1,u4]
  ·have fee73:=uiS (by decide) m mix
   try simp only[ubq,auxSpec] at fee73
   rcases h.noGPay with l|⟨l,v2⟩|l
   ·linarith only[o,d,u2,h.b0,h.so,az,y0,m,l]
   ·rcases h.cash67 with u7|⟨u7,s⟩
    ·exact f0 Yd 1 l u7
    ·rcases fee73 with ⟨u5,u4⟩
     ·linarith only[ζ,t,x,y,o,d,u2,u1,h.cz,y2,av,ezr,erz,m,n,s,u4]
   ·rcases h.ucJ with ⟨u7,s⟩|⟨u7,s⟩|⟨u7,s,v4,v1⟩|⟨u7,s,v4,v1⟩|⟨u7,s,v4,v1⟩|⟨u7,s,v4,v1⟩|⟨u7,s,v4,v1⟩
    ·rcases h.cash67 with u5|⟨u5,u4⟩
     ·exact f0 Yd 1 u7 u5
     ·rcases fee73 with ⟨v0,u8⟩
      ·linarith only[ζ,t,x,y,o,d,u2,h.cz,av,ezr,erz,az,m,n,l,u4,u8]
    ·rcases fee73 with ⟨u5,u4⟩
     ·linarith only[ζ,t,x,y,d,u2,h.cz,u3,v3,ut,ez,ezr,m,n,l,s,u4]
    ·rcases fee73 with ⟨u5,u4⟩
     ·linarith only[ζ,t,x,y,o,d,u2,h.cz,u3,ut,erz,m,n,l,u7,v1,u4]
    ·rcases fee73 with ⟨u5,u4⟩
     ·linarith only[ζ,t,x,y,d,u2,h.cz,u3,v3,un,ez,ezr,m,n,l,v1,u4]
    ·rcases fee73 with ⟨u5,u4⟩
     ·linarith only[ζ,t,x,y,d,u2,u1,h.cz,ut,ez,erz,m,n,u7,v4,v1,u4]
    ·rcases fee73 with ⟨u5,u4⟩
     ·linarith only[ζ,t,x,y,d,u2,h.cz,u3,v3,ut,ez,ezr,m,n,l,v1,u4]
    ·rcases fee73 with ⟨u5,u4⟩
     ·linarith only[ζ,t,x,y,d,u2,h.cz,u3,v3,ut,ez,ezr,m,n,l,v1,u4]
  ·have fee73:=ums (by decide) m mix
   try simp only[ubq,auxSpec] at fee73
   rcases fee73 with ⟨l,v2,v5⟩|⟨l,v2,v5⟩|⟨l,v2⟩
   ·rcases h.fix with u7|⟨u7,s,v4⟩
    ·rcases h.neg hz with u5|⟨u5,u4⟩
     ·obtain v0|v0:=h.byR74 15
      ·exact FQ.f6 Yq 0 d ez kwz m v0
      ·rcases h.vCases with u0|⟨u0,v9,w2,y9,w3,y3⟩
       ·linarith only[ζ,t,x,v6,h.b0,h.so,h.cz,v7,ut,kwz,n,l,v2,v5,u7,v0,u0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv u0
        linarith only[ζ,t,x,v6,h.cz,v7,v3,m,n,v2,v5,u5,u0,y9,y3,ve]
     ·obtain v0|v0:=h.byR74 15
      ·linarith only[y4,d,m,u4,v0]
      ·rcases h.vCases with u0|⟨u0,v9,w2,y9,w3,y3⟩
       ·linarith only[ζ,t,x,v6,h.cz,v7,ut,kwz,n,l,v2,v5,u7,u5,v0,u0]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv u0
        obtain j|j:=h.byR74 16;linarith only[m,u4,u0,ve,j];linarith only[ζ,t,x,o,v6,h.cz,v7,v3,n,l,v2,v5,u5,u0,y3,j]
    ·rcases h.cash67 with u5|⟨u5,u4⟩;exact f0 Yd 1 u7 u5;rcases h.uCases with v0|⟨v0,u8,v8,u6,w4⟩;obtain u0|u0:=h.byR74 15;exact FQ.f6 Yq 0 d ez kwz m u0;linarith only[ζ,t,x,v6,h.b0,h.so,h.cz,v7,kwz,n,l,v2,v5,u7,s,v0,u0];obtain u0|u0:=h.byR74 15;exact FQ.f6 Yq 0 d ez kwz m u0;obtain j|j:=step53 T 10;linarith only[ζ,t,x,y4,v6,h.cz,v7,uk,m,n,v2,v5,s,u4,v0,v8,j];rcases h.neg hz with y5|⟨y5,w5⟩;obtain y6|y6:=h.byT74 2;linarith only[um,j,y6];linarith only[ζ,t,x,y4,v6,h.cz,v7,uk,m,n,v2,v5,s,v0,y5,y6];linarith only[ζ,t,x,o,v6,h.cz,v7,um,n,l,v2,v5,s,u4,v8,u0,y5]
   ·linarith only[ζ,t,x,y,y4,v6,v7,ut,uv,uk,ez,kwz,m,n,v2,v5]
   ·linarith only[ζ,t,x,y,y4,v6,h.cz,v7,ut,uv,uk,ez,kwz,n,l,v2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t:=h.q.he.2
  have y:=h.q.hX
  have o:=h.q.hL
  have d:=h.q.hv.2
  have u2:=h.q.ha
  have u3:=h.q.hi
  have u4:=h.pay.floor
  have u6:=h.pay.pos
  have u7:=h.pay.pole.1
  have v0:=h.q.hv.1
  have v1:=h.q.hK
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨n,s⟩|⟨n,s⟩|⟨n,s,v6⟩|⟨n,s,v6⟩|⟨n,s⟩
  ·have fee73:=uib.low mix n
   rcases h.fix with j|⟨j,u9,y0⟩
   ·rcases hf with l|l
    ·rcases fee73 with ⟨x,m⟩
     ·obtain u1|u1:=step53 p 5069;obtain u5|u5:=step53 w (-1286);exact FQ.f7 Y2k 0 v0 d u2 v1 u4 ie u1 u5;obtain u0|u0:=ubV hb0 (by decide) (-49);linarith only[ζ,o,y,t,v0,d,u2,v1,h.cz,u4,ut,cm,s,j,l,m,u5,u0];linarith only[ζ,o,y,t,v0,d,u2,v1,h.cz,u4,ut,cm,hg,s,j,l,m,u0];obtain u5|u5:=step53 w (-1286);rcases h.bucket hg with u0|⟨u0,v3⟩|⟨u0,v3⟩|⟨u0,v3⟩;obtain v4|v4:=step53 p 5073;obtain v5|v5:=ubV hb0 (by decide) (-49);linarith only[ζ,h.q.hc,o,y,t,v0,d,u2,v1,h.cz,u4,ut,s,j,m,u0,v4,v5];linarith only[v0,d,ut,lf,j,u5,v4,v5];obtain v5|v5:=ubV hb0 (by decide) (-49);linarith only[ζ,h.q.hc,o,y,t,v0,d,u2,v1,h.cz,u4,ut,lf,s,j,m,u0,v5];linarith only[ζ,h.q.hc,o,y,t,v0,d,h.cz,ut,hg,lf,s,j,l,m,u5,v5];linarith only[ζ,o,y,t,v0,d,u2,v1,h.cz,u4,ut,lf,s,j,l,m,u0,v3];linarith only[ζ,o,y,t,v0,d,u2,v1,h.cz,u4,ut,lf,s,j,l,m,u0,v3];linarith only[ζ,o,y,t,v0,d,u2,v1,h.cz,u4,ut,lf,s,j,l,m,u0,v3];rcases h.vCases with u0|⟨u0,v3,y4,y5,y6,y1⟩;obtain v4|v4:=ubV hb0 (by decide) (-49);linarith only[ζ,o,y,t,u2,v1,h.cz,u4,ut,cm,s,j,l,m,u1,u5,u0,v4];linarith only[ζ,o,y,t,u2,v1,h.cz,u4,ut,cm,hg,s,j,l,m,u1,u0,v4];linarith only[ζ,o,y,t,d,h.cz,u4,uk,cm,hg,lf,s,j,l,m,u0,v3,y1]
    ·rcases fee73 with ⟨x,m⟩
     ·linarith only[ζ,o,y,t,u3,u2,h.b0,h.so,h.cz,u6,u7,un,av,cm,hg,n,s,l,m]
   ·rcases hf with l|l
    ·rcases fee73 with ⟨x,m⟩
     ·linarith only[ζ,o,y,t,d,h.cz,u6,u4,um,av,uk,cm,hg,s,u9,y0,l,m]
    ·rcases fee73 with ⟨x,m⟩
     ·linarith only[ζ,o,y,t,u3,u2,h.b0,h.so,h.cz,u6,av,cm,hg,n,s,j,u9,l,m]
  ·have fee73:=uib.one mix n (by decide)
   rcases hf with j|j
   ·rcases h.far1 hg more n with l|l
    ·rcases fee73 with ⟨x,m,v9⟩
     ·linarith only[ζ,o,t,u3,d,h.b0,h.so,h.cz,u6,u7,uv,cm,hg,n,s,j,l,v9]
    ·rcases h.bucket hg with x|⟨x,m⟩|⟨x,m⟩|⟨x,m⟩
     ·exact f0 Yd 2 l x
     ·rcases fee73 with ⟨u1,v2,u8⟩
      ·linarith only[ζ,o,y,t,u3,d,h.b0,h.so,h.cz,u6,u7,uv,n,s,j,l,m,u8]
     ·rcases fee73 with ⟨u1,v2,u8⟩
      ·linarith only[ζ,o,y,t,u3,d,h.b0,h.so,h.cz,u6,u7,uv,n,s,j,x,m,u8]
     ·rcases fee73 with ⟨u1,v2,u8⟩
      ·linarith only[ζ,o,y,t,u3,d,h.b0,h.so,h.cz,u6,u7,uv,n,s,j,x,m,u8]
   ·rcases h.far1 hg more n with l|l
    ·rcases fee73 with ⟨x,m,v9⟩
     ·linarith only[ζ,o,t,u3,u2,h.b0,h.so,h.cz,u6,u7,un,av,cm,hg,n,s,j,l,v9]
    ·rcases h.bucket hg with x|⟨x,m⟩|⟨x,m⟩|⟨x,m⟩
     ·exact f0 Yd 2 l x
     ·rcases fee73 with ⟨u1,v2,u8⟩
      ·linarith only[ζ,o,y,t,u3,u2,h.b0,h.so,h.cz,u6,u7,un,av,n,s,j,l,m,u8]
     ·rcases fee73 with ⟨u1,v2,u8⟩
      ·linarith only[ζ,o,y,t,u3,u2,h.b0,h.so,h.cz,u6,u7,un,av,n,s,j,x,m,u8]
     ·rcases fee73 with ⟨u1,v2,u8⟩
      ·linarith only[ζ,o,y,t,u3,u2,h.b0,h.so,h.cz,u6,u7,un,av,n,s,j,x,m,u8]
  ·have fee73:=uib.middle mix n (by decide) hp
   rcases id hp with j|⟨j,u9⟩|j;exact g0 Y14 1 n j;rcases fee73 with ⟨l,v7,v8⟩|⟨l,v7⟩;rcases hf with x|x;linarith only[ζ,y,t,u3,d,h.b0,h.so,h.cz,u6,u7,uv,cm,hg,n,v6,u9,v8,x];rcases h.vCases with u1|⟨u1,v2,u8,y2,y7,y3⟩;linarith only[ζ,y,t,u3,h.b0,h.cz,u6,ut,av,cm,hg,ef,her,n,v6,u9,v8,x,u1];obtain u5|u5:=step53 r 129;linarith only[hg,j,x,v2,y2,u5];linarith only[ζ,y,t,u3,h.b0,h.so,h.cz,u6,u7,cm,n,v6,u9,v8,x,u1,v2,y3,u5];exact g0 Y14 2 j l;rcases fee73 with ⟨l,v7,v8⟩|⟨l,v7⟩;exact g0 Y14 3 j l;linarith only[ζ,o,y,t,u3,d,h.cz,u7,u4,uv,av,cm,gr,her,hw,v6,j,v7]
  ·have fee73:=uib.high mix n (by decide) (by decide)
   rcases fee73 with ⟨j,u9⟩
   ·linarith only[ζ,o,y,t,u3,d,h.cz,u7,u4,uv,av,cm,gr,her,hw,n,v6,u9]
  ·have fee73:=uib.high mix n (by decide) (by decide)
   rcases fee73 with ⟨j,u9⟩
   ·linarith only[ζ,o,y,t,u3,d,h.cz,u7,u4,uv,av,cm,gr,her,hw,n,s,u9]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hi
  have x:=h.pay.pos
  have o:=h.q.he.2
  have d:=h.pay.pole.1
  have u3:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=unO (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[ubq,auxSpec,Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with j|j
    ·have n:=j
     obtain ⟨m,u8⟩:=mixCell
     linarith only[ζ,u3,o,s,h.q.ha,h.b0,h.so,h.cz,x,d,un,av,hg,hk,hL,hX,wax1,j,m,u8]
    ·rcases uca nuq with n|⟨n,u1⟩
     ·have m:=j
      obtain ⟨l,u0⟩:=mixCell
      linarith only[ζ,u3,o,s,h.b0,h.so,h.cz,x,d,un,uv,hg,hk,hL,hX,wax1,j,l,u0]
     ·have m:=j
      obtain ⟨l,u0⟩:=mixCell
      linarith only[hg,u1,l]
   ·rcases nu with j|j
    ·have n:=j
     obtain ⟨m,u8,u5,v1⟩:=mixCell
     linarith only[ζ,u3,o,s,h.q.ha,h.b0,h.so,h.cz,x,d,un,av,hg,hk,wax1,wax2,wax3,j,m,v1]
    ·rcases uca nuq with n|⟨n,u1⟩
     ·have m:=j
      obtain ⟨l,u0,u9,u7⟩:=mixCell
      linarith only[ζ,u3,o,s,h.b0,h.so,h.cz,x,d,un,uv,hg,hk,wax1,wax2,wax3,j,l,u7]
     ·have m:=j
      obtain ⟨l,u0,u9,u7⟩:=mixCell
      linarith only[hg,u1,l]
   ·rcases nu with j|j
    ·have n:=j
     obtain ⟨m,u8,u5,v1⟩:=mixCell
     linarith only[ζ,u3,o,s,h.q.ha,h.b0,h.so,h.cz,x,d,un,av,hg,hk,wax1,wax2,wax3,j,m,v1]
    ·rcases uca nuq with n|⟨n,u1⟩
     ·have m:=j
      obtain ⟨l,u0,u9,u7⟩:=mixCell
      linarith only[ζ,u3,o,s,h.b0,h.so,h.cz,x,d,un,uv,hk,g0x0,wax1,wax2,wax3,j,n,u7]
     ·have m:=j
      obtain ⟨l,u0,u9,u7⟩:=mixCell
      linarith only[hg,u1,l]
   ·rcases nu with j|j
    ·have n:=j
     obtain ⟨m,u8,u5⟩:=mixCell
     linarith only[ζ,u3,o,s,h.b0,h.so,h.cz,x,d,un,av,ue,hg,hk,rv,lmu,xmu,wax2,j,u5]
    ·have n:=j
     obtain ⟨m,u8,u5⟩:=mixCell
     rcases h.vCases with l|⟨l,u0,u9,u7,v5,v2⟩
     ·linarith only[ζ,u3,s,h.q.hr,h.q.hK,h.cz,x,d,ur,ue,hk,g0x0,wax0,wax1,wax2,u5,l]
     ·have vr:=hv l
      rcases uca nuq with u2|⟨u2,v3⟩
      ·linarith only[ζ,u3,o,s,h.b0,h.so,h.cz,x,d,hk,g0x0,wax0,wax1,wax2,j,u5,l,v2,u2]
      ·have u4:=u2
       have v0:=v3
       obtain u6|u6:=h.byR74 0;linarith only[o,vr,u6];linarith only[ζ,u3,s,h.b0,h.so,h.cz,x,d,ie,hk,g0x0,wax0,wax1,wax2,u5,l,v2,u6]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by clear ζ;omega)
   simp only[ubq,auxSpec] at y2
   have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain j|j:=nu2
   ·rcases nu with n|n;linarith only[ζ,o,s,h.q.ha,h.b0,h.so,h.cz,x,d,un,av,cm,hs,hX,lmu2,xmu2,g0x0,y2,y,j,n];linarith only[ζ,o,s,h.b0,h.so,h.cz,x,d,un,uv,av,cm,hk,lmu2,xmu2,xmu,g0x0,y2,y,j,n]
   ·rcases uca nuq2 with n|⟨n,u1⟩
    ·rcases nu with m|m;linarith only[ζ,o,s,h.b0,h.so,h.cz,x,d,un,av,cm,ie,hk,lmu,xmu,g0x0,y2,y,j,n,m];linarith only[ζ,o,s,h.b0,h.so,h.cz,x,d,un,uv,cm,hk,lmu2,xmu2,g0x0,y2,y,j,n,m]
    ·rcases nu with m|m
     ·linarith only[ζ,o,s,h.b0,h.so,h.cz,x,d,un,av,ue,cm,hk,rv,lmu,xmu,g0x0,y2,y,u1,m]
     ·rcases h.bucket hg with l|⟨l,u0⟩|⟨l,u0⟩|⟨l,u0⟩
      ·exact f0 Yd 2 g0x0 l
      ·linarith only[ζ,o,s,h.b0,h.so,h.cz,x,ut,uv,ue,hk,rv,xmu2,g0x0,y2,y,n,u1,m,u0]
      ·rcases h.vCases with u2|⟨u2,v3,v6,v7,v8,v4⟩
       ·rcases uca nuq with u4|⟨u4,v0⟩;linarith only[ζ,o,s,h.b0,h.so,h.cz,x,um,ut,hk,xmu2,y2,y,n,u1,m,l,u0,u2,u4];linarith only[ζ,s,h.q.hr,h.q.hK,h.cz,x,d,ur,ue,hk,xmu,y2,y,u1,l,u0,u2,u4,v0]
       ·have vr:=hv u2
        rcases uca nuq with u4|⟨u4,v0⟩;linarith only[ζ,o,s,h.b0,h.so,h.cz,x,d,hk,xmu2,y2,y,n,u1,m,l,u0,u2,v4,u4];obtain u6|u6:=h.byR74 0;linarith only[o,vr,u6];linarith only[ζ,s,h.b0,h.so,h.cz,x,d,ie,hk,xmu,y2,y,u1,l,u0,u2,v4,u4,v0,u6]
      ·linarith only[ζ,o,s,h.b0,h.so,h.cz,x,ut,uv,ue,cm,hk,rv,xmu2,y2,y,n,u1,m,u0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t:=high.eq
  have o:=h.q.he.2
  have d:=h.q.hX
  have u0:=h.q.hc
  have u1:=h.q.hL
  have u2:=h.q.hv.1
  have u3:=high.w2
  have u5:=h.q.hv.2
  have u8:=h.q.hi
  have u9:=h.pay.pole.1
  have v0:=h.pay.pos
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
   simp only[ubq,auxSpec,Mode53.spec,ubL,ubM] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·linarith only[u2,u5,h.q.ha,h.b0,h.so,hg,hw,t,wax0]
   ·linarith only[u2,u5,h.q.ha,h.b0,h.so,hg,hw,t,wax0]
   ·rcases fee73 with ⟨j,l,x⟩
    ·linarith only[ζ,u0,d,o,u2,h.q.ha,h.b0,h.cz,v0,u9,av,hg,la,hw,t,wax0,wax1,wax2,x]
   ·rcases fee73 with ⟨j,l⟩
    ·linarith only[ζ,u0,u1,d,o,u8,h.b0,h.so,h.cz,v0,u9,un,av,hg,la,t,wax0,wax1,l]
   ·rcases fee73 with ⟨j,l,x,n⟩
    ·linarith only[ζ,u0,o,u8,u5,h.b0,h.cz,v0,u9,un,av,hg,la,t,wax0,wax1,wax2,wax3,n]
   ·rcases fee73 with ⟨j,l,x⟩
    ·linarith only[ζ,u0,u1,o,u8,u5,h.b0,h.cz,v0,u9,un,av,hg,la,t,wax0,wax1,wax2,x]
   ·rcases h.ubv high with ⟨j,l⟩|⟨j,l,x,n⟩|⟨j,l,x,n⟩|⟨j,l,x,n,v1⟩|⟨j,l,x,n,v1⟩
    ·rcases h.cash67 with m|⟨m,s⟩
     ·exact f0 Yd 1 j m
     ·rcases fee73 with ⟨u6,u7,v2,_⟩
      ·linarith only[ζ,u0,d,o,u5,h.cz,v8,uv,av,lm,t,u3,g0x0,wax0,wax1,wax2,s,v2]
    ·rcases fee73 with ⟨m,s,u4,_⟩
     ·obtain u6|u6:=step53 p 373;linarith only[ζ,u0,d,u2,u5,h.cz,ut,t,g0x0,wax0,wax1,wax2,j,l,x,n,u4,u6];rcases h.vCases with v3|⟨v3,v9,y1,y3,y4,y0⟩;obtain v4|v4:=step53 k 106;linarith only[ζ,u0,d,u2,h.q.ha,h.cz,ut,lm,u3,g0x0,wax0,wax1,wax2,j,x,u4,u6,v4];linarith only[ζ,u0,d,o,h.q.ha,h.cz,ut,t,g0x0,wax0,wax1,wax2,j,x,n,u4,v3,v4];linarith only[ζ,u0,d,o,u5,h.cz,u9,t,u3,g0x0,wax0,wax1,wax2,n,u4,v3,v9,y0]
    ·rcases h.vCases with m|⟨m,s,u4,v5,v6,v7⟩
     ·rcases fee73 with ⟨u6,u7,v2,_⟩
      ·linarith only[ζ,u0,d,o,h.cz,ut,lm,t,high.w5,g0x0,wax0,wax1,wax2,j,l,n,m,v2]
     ·exact FQ.f6 Yq 1 o u8 u3 x m s
    ·rcases fee73 with ⟨m,s,u4,_⟩
     ·linarith only[ζ,u0,d,o,u2,h.cz,ut,ie,lm,t,g0x0,wax0,wax1,wax2,j,l,n,u4]
    ·rcases fee73 with ⟨m,s,u4,_⟩
     ·linarith only[ζ,u0,d,u2,u5,h.cz,ut,ie,lm,t,g0x0,wax0,wax1,wax2,j,l,n,u4]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨j,l⟩|⟨j,l,x,n⟩|⟨j,l,x,n⟩|⟨j,l,x,n,v1⟩|⟨j,l,x,n,v1⟩
     ·rcases h.cash67 with m|⟨m,s⟩
      ·exact f0 Yd 1 j m
      ·rcases fee73 with ⟨u6,u7⟩
       ·linarith only[ζ,u0,u1,d,o,u5,h.cz,v8,uv,av,lm,t,u3,g0x0,wax0,y7,s,u7]
     ·rcases fee73 with ⟨m,s⟩
      ·linarith only[ζ,u0,u1,d,o,u2,u5,h.cz,ut,t,u3,g0x0,wax0,y7,j,x,n,s]
     ·rcases h.vCases with m|⟨m,s,u4,v5,v6,v7⟩
      ·rcases fee73 with ⟨u6,u7⟩
       ·linarith only[ζ,u0,u1,d,o,h.cz,ut,lm,t,high.w5,g0x0,wax0,y7,j,l,n,m,u7]
      ·exact FQ.f6 Yq 1 o u8 u3 x m s
     ·rcases fee73 with ⟨m,s⟩
      ·linarith only[ζ,u0,u1,d,o,u2,h.cz,ut,ie,lm,t,g0x0,wax0,y7,j,l,n,s]
     ·rcases fee73 with ⟨m,s⟩
      ·linarith only[ζ,u0,u1,d,o,u2,h.cz,ut,ie,lm,t,g0x0,wax0,y7,j,l,n,s]
    ·rcases h.ubv high with ⟨j,l⟩|⟨j,l,x,n⟩|⟨j,l,x,n⟩|⟨j,l,x,n,v1⟩|⟨j,l,x,n,v1⟩
     ·rcases h.cash67 with m|⟨m,s⟩
      ·exact f0 Yd 1 j m
      ·rcases fee73 with ⟨u6,u7⟩
       ·linarith only[ζ,u0,u1,d,o,u5,h.cz,v8,uv,av,lm,t,u3,g0x0,wax1,ge8,s,u7]
     ·rcases fee73 with ⟨m,s⟩
      ·linarith only[ζ,u0,u1,d,o,u2,u5,h.cz,ut,t,u3,g0x0,wax1,ge8,j,x,n,s]
     ·rcases h.vCases with m|⟨m,s,u4,v5,v6,v7⟩
      ·rcases fee73 with ⟨u6,u7⟩
       ·linarith only[ζ,u0,u1,d,o,h.cz,ut,lm,t,high.w5,g0x0,wax1,ge8,j,l,n,m,u7]
      ·exact FQ.f6 Yq 1 o u8 u3 x m s
     ·rcases fee73 with ⟨m,s⟩
      ·linarith only[ζ,u0,u1,d,o,u2,h.cz,ut,ie,lm,t,g0x0,wax1,ge8,j,l,n,s]
     ·rcases fee73 with ⟨m,s⟩
      ·linarith only[ζ,u0,u1,d,o,u2,h.cz,ut,ie,lm,t,g0x0,wax1,ge8,j,l,n,s]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear ζ;omega)
   simp only[ubq,auxSpec] at y2
   linarith only[ζ,u1,d,o,u8,h.b0,h.cz,v0,u9,un,av,lm,la,t,u3,g0x0,g0x1,y,y2]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear ζ;omega)
   simp only[ubq,auxSpec] at y2
   linarith only[ζ,u1,d,o,u8,h.b0,h.cz,v0,u9,un,av,lm,la,t,u3,g0x0,g0x1,y,y2]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear ζ;omega)
   simp only[ubq,auxSpec] at y2
   linarith only[ζ,u1,d,o,u8,h.b0,h.cz,v0,u9,un,av,lm,la,t,u3,g0x0,g0x1,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay72PriceProofG12863x355
