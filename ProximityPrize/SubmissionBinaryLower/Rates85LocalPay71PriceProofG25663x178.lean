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
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1 → p0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f3 → r0
open ProximityPrize.SubmissionBinaryLower.LPR
section ProofsLocalPay71PriceProofG25663x252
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
theorem uCgg:MixRules62 .aux 512 ⟨24182896868,30000003000,-25928612231,4731208599,30000008000,-30000000000,4731200599,0,7642082630,5000,1696473267,2660711447,-26726984124,30000000100,1988893509,1687315469,279887401⟩ 746032205:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t:=h.q.hc
  have x:=h.q.hL
  have y:=h.q.hX
  have o:=h.q.hv.1
  have d:=h.q.hr
  have u0:=h.q.hv.2
  have u1:=h.q.he.1
  have u3:=h.limit
  have v0:=hz.hw
  have v5:=h.pay.pos
  have v6:=h.q.hi
  have y5:=h.pay.pole.1
  have y6:=h.pay.floor
  have y8:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨n,s,y3,y4⟩|⟨n,s⟩|⟨n,s⟩|⟨n,s⟩|⟨n,s⟩
  ·have fee73:=uo5 (by decide) n mix
   try simp only[ubq,auxSpec] at fee73
   rcases fee73 with ⟨u7,v2,v4,v8⟩|⟨u7,v2,v4,v8,y9⟩;linarith only[ζ,t,v6,h.b0,h.so,h.cz,v5,y5,un,ur,ue,ezr,kwz,s,y3,y4,v8];linarith only[ζ,t,v6,h.b0,h.so,v5,y5,un,ur,ue,ezr,kwz,s,y3,y4,v8,y9]
  ·have fee73:=ukU (by decide) n mix
   try simp only[ubq,auxSpec] at fee73
   rcases h.noGPay with u7|⟨u7,v2⟩|u7
   ·linarith only[u1,o,u0,h.b0,h.so,az,v0,n,u7]
   ·rcases h.cash67 with l|⟨l,u5⟩;exact p0 Yf 0 u7 l;rcases fee73 with ⟨u6,m⟩|⟨u6,m,v3⟩;linarith only[ζ,t,x,y,u1,o,u0,d,h.b0,h.cz,y6,av,ezr,erz,n,s,u5,m];linarith only[ζ,t,x,y,u1,o,u0,d,h.b0,y6,av,ezr,erz,n,s,u5,m,v3]
   ·rcases h.ucJ with ⟨l,u5⟩|⟨l,u5⟩|⟨l,u5,u9,u4⟩|⟨l,u5,u9,u4⟩|⟨l,u5,u9,u4⟩|⟨l,u5,u9,u4⟩|⟨l,u5,u9,u4⟩
    ·rcases h.cash67 with u6|⟨u6,m⟩;exact p0 Yf 0 l u6;rcases fee73 with ⟨u2,v1⟩|⟨u2,v1,v7⟩;linarith only[ζ,t,x,y,u1,o,u0,h.b0,h.cz,av,ezr,erz,az,n,s,u7,m,v1];linarith only[ζ,t,x,y,u1,o,u0,h.b0,av,ezr,erz,az,n,s,u7,m,v1,v7]
    ·rcases fee73 with ⟨u6,m⟩|⟨u6,m,v3⟩;linarith only[ζ,t,x,y,o,u0,h.b0,h.cz,u3,re,ut,ez,n,s,u7,l,u5,m];linarith only[ζ,t,x,y,o,u0,h.b0,u3,re,ut,ez,n,s,u7,l,u5,m,v3]
    ·rcases fee73 with ⟨u6,m⟩|⟨u6,m,v3⟩;rcases h.ucM with u2|u2|u2|u2|⟨u2,v1⟩|u2|u2|u2;exact p0 Yf 1 l u2;exact r0 Y1g 0 u5 u2;linarith only[ζ,t,x,y,o,d,h.b0,h.cz,ut,ez,erz,n,s,l,u9,u4,m,u2];linarith only[ζ,t,x,y,u1,o,u0,d,h.b0,h.cz,u3,ut,erz,n,s,l,m,u2];linarith only[ζ,t,x,y,o,u0,d,h.b0,h.cz,u3,re,ut,n,s,l,m,u2,v1];linarith only[ζ,t,x,y,u1,o,u0,d,h.b0,h.cz,ut,erz,n,s,l,u9,m,u2];linarith only[ζ,t,x,y,u1,o,u0,d,h.b0,h.cz,u3,ut,erz,n,s,l,m,u2];linarith only[ζ,t,x,y,u1,o,u0,d,h.b0,h.cz,u3,ut,erz,n,s,l,m,u2];linarith only[ζ,t,x,y,u1,o,u0,d,h.b0,u3,ut,erz,n,s,l,u4,m,v3]
    ·rcases fee73 with ⟨u6,m⟩|⟨u6,m,v3⟩;rcases h.zero67 with u2|u2|u2|⟨u2,v1⟩|u2|u2|u2;exact p0 Yf 1 l u2;exact r0 Y1g 0 u5 u2;rcases h.ucM with j|j|j|j|⟨j,u8⟩|j|j|j;exact p0 Yf 1 l j;exact r0 Y1g 0 u5 j;linarith only[ζ,t,x,y,u1,d,h.b0,h.cz,ut,ez,ezr,n,s,l,u4,m,u2,j];linarith only[ζ,t,x,y,u1,h.b0,h.cz,u3,ut,ez,ezr,erz,v0,n,s,l,m,j];linarith only[ζ,t,x,y,u1,o,d,h.b0,h.cz,u3,ut,ez,n,s,l,m,j,u8];linarith only[ζ,t,x,y,u1,o,d,h.b0,h.cz,ut,ez,erz,n,s,l,u4,m,j];linarith only[ζ,t,x,y,u1,o,d,h.b0,h.cz,u3,ut,ez,erz,n,s,l,m,j];linarith only[ζ,t,x,y,u1,o,d,h.b0,h.cz,u3,ut,ez,erz,n,s,l,m,j];rcases h.ucM with j|j|j|j|⟨j,u8⟩|j|j|j;exact p0 Yf 1 l j;exact r0 Y1g 0 u5 j;linarith only[ζ,t,x,y,u1,u0,d,h.b0,h.cz,ut,ezr,n,s,l,m,u2,v1,j];linarith only[ζ,t,x,y,u1,h.b0,h.cz,u3,ut,ez,ezr,erz,v0,n,s,l,m,j];linarith only[ζ,t,x,y,u1,o,u0,d,h.b0,h.cz,u3,ut,erz,n,s,l,m,u8];linarith only[ζ,t,x,y,o,u0,d,h.b0,h.cz,ut,ez,v0,n,s,l,u4,m,j];linarith only[ζ,t,x,y,u1,o,u0,d,h.b0,h.cz,u3,ut,erz,n,s,l,m,j];linarith only[ζ,t,x,y,u1,o,u0,d,h.b0,h.cz,u3,ut,erz,n,s,l,m,j];linarith only[ζ,t,x,y,o,u0,d,h.b0,h.cz,ut,erz,v0,n,s,l,u4,m,u2];rcases h.ucM with j|j|j|j|⟨j,u8⟩|j|j|j;exact p0 Yf 1 l j;exact r0 Y1g 0 u5 j;linarith only[ζ,t,x,y,u0,d,h.b0,h.cz,ut,ez,ezr,n,s,l,u4,m,u2,j];linarith only[ζ,t,x,y,u1,o,d,h.b0,h.cz,u3,ut,ez,erz,n,s,l,m,j];linarith only[ζ,t,x,y,u1,o,u0,d,h.b0,h.cz,u3,ut,erz,n,s,l,m,u8];linarith only[ζ,t,x,y,u1,o,u0,d,h.b0,h.cz,ut,erz,n,s,l,u4,m,j];linarith only[ζ,t,x,y,u1,o,u0,d,h.b0,h.cz,u3,ut,erz,n,s,l,m,j];linarith only[ζ,t,x,y,u1,o,u0,d,h.b0,h.cz,u3,ut,erz,n,s,l,m,j];rcases h.ucM with j|j|j|j|⟨j,u8⟩|j|j|j;exact p0 Yf 1 l j;exact r0 Y1g 0 u5 j;linarith only[ζ,t,x,y,u0,d,h.b0,h.cz,ut,ez,ezr,n,s,l,u4,m,u2,j];linarith only[ζ,t,x,y,u1,o,d,h.b0,h.cz,u3,ut,ez,erz,n,s,l,m,j];linarith only[ζ,t,x,y,u1,o,u0,d,h.b0,h.cz,u3,ut,erz,n,s,l,m,u8];linarith only[ζ,t,x,y,u1,o,u0,d,h.b0,h.cz,ut,erz,n,s,l,u4,m,j];linarith only[ζ,t,x,y,u1,o,u0,d,h.b0,h.cz,u3,ut,erz,n,s,l,m,j];linarith only[ζ,t,x,y,u1,o,u0,d,h.b0,h.cz,u3,ut,erz,n,s,l,m,j];linarith only[ζ,t,x,y,o,u0,d,h.b0,u3,re,ut,n,s,u7,l,u4,m,v3]
    ·rcases fee73 with ⟨u6,m⟩|⟨u6,m,v3⟩;linarith only[ζ,t,x,y,o,u0,d,h.b0,h.cz,re,ut,erz,n,s,l,u9,u4,m];linarith only[ζ,t,x,y,o,u0,d,h.b0,re,ut,erz,n,s,l,u9,u4,m,v3]
    ·rcases fee73 with ⟨u6,m⟩|⟨u6,m,v3⟩;rcases h.zero67 with u2|u2|u2|⟨u2,v1⟩|u2|u2|u2;exact p0 Yf 1 l u2;exact r0 Y1g 0 u5 u2;rcases h.ucM with j|j|j|j|⟨j,u8⟩|j|j|j;exact p0 Yf 1 l j;exact r0 Y1g 0 u5 j;linarith only[ζ,t,x,y,u1,d,h.b0,h.cz,ut,ezr,erz,n,s,l,u4,m,u2,j];linarith only[ζ,t,x,y,u1,o,u0,d,h.b0,h.cz,u3,ut,erz,n,s,l,m,j];linarith only[ζ,t,x,y,u1,o,d,h.b0,h.cz,u3,ut,ez,n,s,l,m,j,u8];linarith only[ζ,t,x,y,u1,o,d,h.b0,h.cz,ut,ez,erz,n,s,l,u4,m,j];linarith only[ζ,t,x,y,u1,o,d,h.b0,h.cz,u3,ut,ez,erz,n,s,l,m,j];linarith only[ζ,t,x,y,u1,o,d,h.b0,h.cz,u3,ut,ez,erz,n,s,l,m,j];rcases h.ucM with j|j|j|j|⟨j,u8⟩|j|j|j;exact p0 Yf 1 l j;exact r0 Y1g 0 u5 j;linarith only[ζ,t,x,y,u0,d,h.b0,h.cz,ut,ez,ezr,n,s,l,u4,m,v1,j];linarith only[ζ,t,x,y,u1,d,h.b0,h.cz,u3,ut,ez,erz,v0,n,s,l,m,j];linarith only[ζ,t,x,y,o,u0,d,h.b0,h.cz,u3,ut,ez,v0,n,s,l,m,u8];linarith only[ζ,t,x,y,u1,o,u0,d,h.b0,h.cz,ut,v0,n,s,l,u4,m,j];linarith only[ζ,t,x,y,o,u0,d,h.b0,h.cz,u3,ut,ez,v0,n,s,l,m,j];linarith only[ζ,t,x,y,u1,o,u0,d,h.b0,h.cz,u3,ut,erz,n,s,l,m,j];linarith only[ζ,t,x,y,u1,o,u0,d,h.b0,h.cz,ut,v0,n,s,l,u4,m,u2];rcases h.ucM with j|j|j|j|⟨j,u8⟩|j|j|j;exact p0 Yf 1 l j;exact r0 Y1g 0 u5 j;linarith only[ζ,t,x,y,u0,d,h.b0,h.cz,ut,ez,ezr,n,s,l,u4,m,u2,j];linarith only[ζ,t,x,y,u1,o,d,h.b0,h.cz,u3,ut,ez,erz,n,s,l,m,j];linarith only[ζ,t,x,y,o,u0,d,h.b0,h.cz,u3,ut,ez,v0,n,s,l,m,u8];linarith only[ζ,t,x,y,u1,o,u0,d,h.b0,h.cz,ut,v0,n,s,l,u4,m,j];linarith only[ζ,t,x,y,o,u0,d,h.b0,h.cz,u3,ut,ez,v0,n,s,l,m,j];linarith only[ζ,t,x,y,u1,o,u0,d,h.b0,h.cz,u3,ut,erz,n,s,l,m,j];rcases h.ucM with j|j|j|j|⟨j,u8⟩|j|j|j;exact p0 Yf 1 l j;exact r0 Y1g 0 u5 j;linarith only[ζ,t,x,y,u0,d,h.b0,h.cz,ut,ez,ezr,n,s,l,u4,m,u2,j];linarith only[ζ,t,x,y,u1,o,d,h.b0,h.cz,u3,ut,ez,erz,n,s,l,m,j];linarith only[ζ,t,x,y,o,u0,d,h.b0,h.cz,u3,ut,ez,n,s,l,m,j,u8];linarith only[ζ,t,x,y,u1,o,u0,d,h.b0,h.cz,ut,erz,n,s,l,u4,m,j];linarith only[ζ,t,x,y,u1,o,u0,d,h.b0,h.cz,u3,ut,erz,n,s,l,m,j];linarith only[ζ,t,x,y,u1,o,u0,d,h.b0,h.cz,u3,ut,erz,n,s,l,m,j];linarith only[ζ,t,x,y,o,u0,d,h.b0,u3,ut,ez,n,s,u7,l,u4,m,v3]
    ·rcases fee73 with ⟨u6,m⟩|⟨u6,m,v3⟩;rcases h.zero67 with u2|u2|u2|⟨u2,v1⟩|u2|u2|u2;exact p0 Yf 1 l u2;exact r0 Y1g 0 u5 u2;rcases h.ucM with j|j|j|j|⟨j,u8⟩|j|j|j;exact p0 Yf 1 l j;exact r0 Y1g 0 u5 j;linarith only[ζ,t,x,y,u1,d,h.b0,h.cz,ut,ezr,erz,n,s,l,u4,m,u2,j];linarith only[ζ,t,x,y,u1,o,u0,d,h.b0,h.cz,u3,ut,erz,n,s,l,m,j];linarith only[ζ,t,x,y,u1,o,d,h.b0,h.cz,u3,ut,ez,n,s,l,m,j,u8];linarith only[ζ,t,x,y,u1,o,d,h.b0,h.cz,ut,ez,erz,n,s,l,u4,m,j];linarith only[ζ,t,x,y,u1,o,d,h.b0,h.cz,u3,ut,ez,erz,n,s,l,m,j];linarith only[ζ,t,x,y,u1,o,d,h.b0,h.cz,u3,ut,ez,erz,n,s,l,m,j];rcases h.ucM with j|j|j|j|⟨j,u8⟩|j|j|j;exact p0 Yf 1 l j;exact r0 Y1g 0 u5 j;linarith only[ζ,t,x,y,u0,d,h.b0,h.cz,ut,ez,ezr,n,s,l,u4,m,v1,j];linarith only[ζ,t,x,y,u1,h.b0,h.cz,u3,ut,ez,ezr,erz,v0,n,s,l,m,j];linarith only[ζ,t,x,y,o,u0,d,h.b0,h.cz,u3,ut,ez,n,s,l,m,j,u8];linarith only[ζ,t,x,y,u1,o,u0,d,h.b0,h.cz,ut,erz,n,s,l,u4,m,j];linarith only[ζ,t,x,y,u1,o,u0,d,h.b0,h.cz,u3,ut,erz,n,s,l,m,j];linarith only[ζ,t,x,y,u1,o,u0,d,h.b0,h.cz,u3,ut,erz,n,s,l,m,j];linarith only[ζ,t,x,y,u1,o,u0,d,h.b0,h.cz,ut,erz,n,s,l,u4,m,u2];rcases h.ucM with j|j|j|j|⟨j,u8⟩|j|j|j;exact p0 Yf 1 l j;exact r0 Y1g 0 u5 j;linarith only[ζ,t,x,y,u0,d,h.b0,h.cz,ut,ez,ezr,n,s,l,u4,m,u2,j];linarith only[ζ,t,x,y,u1,o,d,h.b0,h.cz,u3,ut,ez,erz,n,s,l,m,j];linarith only[ζ,t,x,y,o,u0,d,h.b0,h.cz,u3,ut,ez,n,s,l,m,j,u8];linarith only[ζ,t,x,y,u1,o,u0,d,h.b0,h.cz,ut,erz,n,s,l,u4,m,j];linarith only[ζ,t,x,y,o,u0,d,h.b0,h.cz,u3,ut,ez,v0,n,s,l,m,j];linarith only[ζ,t,x,y,u1,o,u0,d,h.b0,h.cz,u3,ut,erz,n,s,l,m,j];rcases h.ucM with j|j|j|j|⟨j,u8⟩|j|j|j;exact p0 Yf 1 l j;exact r0 Y1g 0 u5 j;linarith only[ζ,t,x,y,u0,d,h.b0,h.cz,ut,ez,ezr,n,s,l,u4,m,u2,j];linarith only[ζ,t,x,y,u1,o,d,h.b0,h.cz,u3,ut,ez,erz,n,s,l,m,j];linarith only[ζ,t,x,y,o,u0,d,h.b0,h.cz,u3,ut,ez,n,s,l,m,j,u8];linarith only[ζ,t,x,y,u1,o,u0,d,h.b0,h.cz,ut,erz,n,s,l,u4,m,j];linarith only[ζ,t,x,y,u1,o,u0,d,h.b0,h.cz,u3,ut,erz,n,s,l,m,j];linarith only[ζ,t,x,y,u1,o,u0,d,h.b0,h.cz,u3,ut,erz,n,s,l,m,j];linarith only[ζ,t,x,y,o,u0,d,h.b0,u3,ut,ez,n,s,u7,l,u4,m,v3]
  ·have fee73:=uih (by decide) n mix
   try simp only[ubq,auxSpec] at fee73
   rcases h.noGPay with u7|⟨u7,v2⟩|u7
   ·linarith only[u1,o,u0,h.b0,h.so,az,v0,n,u7]
   ·rcases h.cash67 with l|⟨l,u5⟩
    ·exact p0 Yf 0 u7 l
    ·rcases fee73 with ⟨u6,m⟩
     ·linarith only[ζ,t,x,y,o,u0,d,h.b0,h.cz,y6,un,ezr,az,v0,n,s,u5,m]
   ·rcases h.ucJ with ⟨l,u5⟩|⟨l,u5⟩|⟨l,u5,u9,u4⟩|⟨l,u5,u9,u4⟩|⟨l,u5,u9,u4⟩|⟨l,u5,u9,u4⟩|⟨l,u5,u9,u4⟩
    ·rcases h.cash67 with u6|⟨u6,m⟩
     ·exact p0 Yf 0 l u6
     ·rcases fee73 with ⟨u2,v1⟩
      ·linarith only[ζ,t,x,y,o,u0,h.b0,h.cz,un,ez,ezr,az,v0,n,s,u7,m,v1]
    ·rcases fee73 with ⟨u6,m⟩
     ·linarith only[ζ,t,x,y,o,u0,h.b0,h.cz,u3,re,ut,ez,n,s,u7,l,u5,m]
    ·rcases fee73 with ⟨u6,m⟩
     ·linarith only[ζ,t,x,y,u1,o,u0,d,h.b0,h.cz,u3,ut,erz,n,s,l,u4,m]
    ·rcases fee73 with ⟨u6,m⟩
     ·linarith only[ζ,t,x,y,o,u0,d,h.b0,h.cz,u3,re,ut,n,s,u7,l,u4,m]
    ·rcases fee73 with ⟨u6,m⟩
     ·linarith only[ζ,t,x,y,o,u0,d,h.b0,h.cz,re,ut,erz,n,s,l,u9,u4,m]
    ·rcases fee73 with ⟨u6,m⟩
     ·linarith only[ζ,t,x,y,o,u0,d,h.b0,h.cz,u3,ut,ez,n,s,u7,l,u4,m]
    ·rcases fee73 with ⟨u6,m⟩
     ·linarith only[ζ,t,x,y,o,u0,d,h.b0,h.cz,u3,ut,ez,n,s,u7,l,u4,m]
  ·have fee73:=uiS (by decide) n mix
   try simp only[ubq,auxSpec] at fee73
   rcases h.noGPay with u7|⟨u7,v2⟩|u7
   ·linarith only[u1,o,u0,h.b0,h.so,az,v0,n,u7]
   ·rcases h.cash67 with l|⟨l,u5⟩
    ·exact p0 Yf 0 u7 l
    ·rcases fee73 with ⟨u6,m⟩
     ·linarith only[ζ,t,x,y,o,u0,h.b0,h.cz,y6,un,av,ez,ezr,v0,n,s,u5,m]
   ·rcases h.ucJ with ⟨l,u5⟩|⟨l,u5⟩|⟨l,u5,u9,u4⟩|⟨l,u5,u9,u4⟩|⟨l,u5,u9,u4⟩|⟨l,u5,u9,u4⟩|⟨l,u5,u9,u4⟩
    ·rcases h.cash67 with u6|⟨u6,m⟩
     ·exact p0 Yf 0 l u6
     ·rcases fee73 with ⟨u2,v1⟩
      ·linarith only[ζ,t,x,y,o,u0,h.b0,h.cz,av,ez,ezr,az,v0,n,s,u7,m,v1]
    ·rcases fee73 with ⟨u6,m⟩
     ·linarith only[ζ,t,x,y,o,u0,h.b0,h.cz,u3,re,ut,ez,n,s,u7,l,u5,m]
    ·rcases fee73 with ⟨u6,m⟩
     ·linarith only[ζ,t,x,y,u1,o,u0,d,h.b0,h.cz,u3,ut,erz,n,s,l,u4,m]
    ·rcases fee73 with ⟨u6,m⟩
     ·linarith only[ζ,t,x,y,o,u0,d,h.b0,h.cz,u3,re,ut,n,s,u7,l,u4,m]
    ·rcases fee73 with ⟨u6,m⟩
     ·linarith only[ζ,t,x,y,o,u0,d,h.b0,h.cz,re,ut,erz,n,s,l,u9,u4,m]
    ·rcases fee73 with ⟨u6,m⟩
     ·linarith only[ζ,t,x,y,o,u0,d,h.b0,h.cz,u3,ut,ez,n,s,u7,l,u4,m]
    ·rcases fee73 with ⟨u6,m⟩
     ·linarith only[ζ,t,x,y,o,u0,d,h.b0,h.cz,u3,ut,ez,n,s,u7,l,u4,m]
  ·have fee73:=ums (by decide) n mix
   try simp only[ubq,auxSpec] at fee73
   rcases fee73 with ⟨u7,v2,v4⟩|⟨u7,v2,v4⟩|⟨u7,v2⟩
   ·rcases h.fix with l|⟨l,u5,u9⟩
    ·obtain u6|u6:=h.byR74 63
     ·linarith only[o,ez,kwz,n,u6]
     ·rcases h.neg hz with u2|⟨u2,v1⟩
      ·rcases h.vCases with j|⟨j,u8,w0,y7,w1,v9⟩
       ·linarith only[ζ,t,x,v6,h.q.hK,h.b0,h.cz,v5,ut,s,u7,v2,v4,l,u6,u2,j]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
        linarith only[ζ,t,x,v6,h.b0,h.cz,v5,y5,n,s,v2,v4,u2,j,y7,v9,ve]
      ·rcases h.vCases with j|⟨j,u8,w0,y7,w1,v9⟩
       ·linarith only[ζ,t,x,v6,h.b0,h.cz,v5,ut,s,u7,v2,v4,l,u6,u2,v1,j]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
        linarith only[ζ,t,x,v6,h.b0,h.cz,v5,y5,kz,n,s,v2,v4,v1,j,v9,ve]
    ·rcases h.cash67 with u6|⟨u6,m⟩;exact p0 Yf 0 l u6;rcases h.uCases with u2|⟨u2,v1,v7,w2,w3⟩;obtain j|j:=h.byR74 63;linarith only[o,ez,kwz,n,j];linarith only[ζ,t,x,v6,h.q.hK,h.b0,h.cz,v5,kwz,s,u7,v2,v4,l,u5,u2,j];obtain j|j:=h.byR74 63;linarith only[o,ez,kwz,n,j];obtain y0|y0:=step53 T 10;linarith only[ζ,t,x,y8,v6,h.b0,h.cz,uk,n,s,v2,v4,u5,m,u2,v7,j,y0];rcases h.neg hz with y1|⟨y1,w4⟩;obtain y2|y2:=h.byT74 2;linarith only[um,y0,y2];linarith only[ζ,t,x,y8,v6,h.b0,h.cz,v5,um,uk,s,v2,v4,u5,j,y1,y2];linarith only[ζ,t,x,v6,h.b0,h.cz,v5,um,kwz,s,u7,v2,v4,u5,m,v7,j,y1]
   ·linarith only[ζ,t,x,y,y8,h.b0,v5,um,ut,uv,uk,ez,kwz,n,s,v2,v4]
   ·linarith only[ζ,t,x,y,y8,h.b0,h.cz,v5,um,ut,uv,uk,ez,kwz,s,u7,v2]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.he.2
  have t:=h.q.hX
  have d:=h.q.hL
  have u0:=h.q.hv.1
  have u1:=h.q.hv.2
  have u3:=h.pay.pos
  have u5:=h.q.ha
  have v0:=h.pay.floor
  have v1:=h.q.hi
  have v2:=h.q.hK
  have v7:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨x,y⟩|⟨x,y⟩|⟨x,y,u9⟩|⟨x,y,u9⟩|⟨x,y⟩
  ·have fee73:=uib.low mix x
   rcases h.fix with j|⟨j,u7,y0⟩
   ·rcases hf with l|l
    ·rcases fee73 with ⟨s,m⟩
     ·obtain u4|u4:=step53 p 20429;obtain u2|u2:=step53 w (-5126);linarith only[u0,u1,u5,v2,v0,ie,u4,u2];obtain o|o:=ubV hb0 (by decide) (-49);linarith only[ζ,d,t,n,u0,u1,u5,v2,h.b0,h.cz,v0,ut,cm,y,j,l,m,u2,o];linarith only[ζ,d,t,n,u0,u1,u5,v2,h.b0,h.cz,v0,ut,cm,hg,y,j,l,m,o];obtain u2|u2:=step53 w (-5126);rcases h.bucket hg with o|⟨o,u6⟩|⟨o,u6⟩|⟨o,u6⟩;obtain v5|v5:=step53 p 20433;obtain v6|v6:=ubV hb0 (by decide) (-49);linarith only[ζ,h.q.hc,d,t,n,u0,u1,u5,v2,h.b0,h.cz,v0,ut,y,j,m,o,v5,v6];linarith only[u0,u1,ut,lf,j,u2,v5,v6];obtain v6|v6:=ubV hb0 (by decide) (-49);linarith only[ζ,h.q.hc,d,t,n,u0,u1,v2,h.b0,h.cz,ut,lf,y,j,l,m,o,v6];linarith only[ζ,h.q.hc,d,t,n,u0,u1,h.b0,h.cz,ut,hg,lf,y,j,l,m,u2,v6];linarith only[ζ,d,t,n,u0,u1,u5,v2,h.b0,h.cz,v0,ut,lf,y,j,l,m,o,u6];linarith only[ζ,d,t,n,u0,u1,u5,v2,h.b0,h.cz,v0,ut,lf,y,j,l,m,o,u6];linarith only[ζ,d,t,n,u0,u1,u5,v2,h.b0,h.cz,v0,ut,lf,y,j,l,m,o,u6];rcases h.vCases with o|⟨o,u6,y6,y7,y8,y1⟩;obtain v5|v5:=ubV hb0 (by decide) (-49);linarith only[ζ,d,t,n,u1,v2,h.b0,h.cz,ut,cm,y,j,l,m,u4,u2,o,v5];linarith only[ζ,d,t,n,u1,v2,h.b0,h.cz,ut,cm,hg,y,j,l,m,u4,o,v5];linarith only[ζ,d,t,n,u1,h.b0,h.cz,v0,uk,cm,hg,lf,y,j,l,m,o,u6,y1]
    ·rcases fee73 with ⟨s,m⟩
     ·linarith only[ζ,d,t,n,v1,u0,u5,h.b0,h.so,h.cz,u3,ut,cm,hg,x,y,j,l,m]
   ·rcases hf with l|l
    ·rcases fee73 with ⟨s,m⟩
     ·linarith only[ζ,d,t,n,u0,u1,h.b0,h.cz,u3,v0,um,av,uk,cm,hg,y,y0,l,m]
    ·rcases fee73 with ⟨s,m⟩
     ·linarith only[ζ,d,t,n,v1,u0,u5,h.b0,h.so,h.cz,u3,av,cm,hg,x,y,j,l,m]
  ·have fee73:=uib.one mix x (by decide)
   rcases hf with j|j
   ·rcases h.far1 hg more x with l|l
    ·rcases fee73 with ⟨s,m,v9⟩
     ·linarith only[ζ,d,n,u1,h.b0,h.so,h.cz,u3,um,ut,uv,cm,hg,x,y,j,l,v9]
    ·rcases h.bucket hg with s|⟨s,m⟩|⟨s,m⟩|⟨s,m⟩
     ·exact p0 Yf 2 l s
     ·rcases fee73 with ⟨u4,v3,u8⟩
      ·linarith only[ζ,d,t,n,u1,h.b0,h.so,h.cz,u3,um,ut,uv,x,y,j,l,m,u8]
     ·rcases fee73 with ⟨u4,v3,u8⟩
      ·linarith only[ζ,d,t,n,u1,h.b0,h.so,h.cz,u3,um,ut,uv,x,y,j,s,m,u8]
     ·rcases fee73 with ⟨u4,v3,u8⟩
      ·linarith only[ζ,d,t,n,u1,h.b0,h.so,h.cz,u3,um,ut,uv,x,y,j,s,m,u8]
   ·rcases h.far1 hg more x with l|l
    ·rcases fee73 with ⟨s,m,v9⟩
     ·linarith only[ζ,d,n,v1,u0,u5,h.b0,h.so,h.cz,u3,v7,av,cm,hg,x,y,j,l,v9]
    ·rcases h.bucket hg with s|⟨s,m⟩|⟨s,m⟩|⟨s,m⟩
     ·exact p0 Yf 2 l s
     ·rcases fee73 with ⟨u4,v3,u8⟩
      ·linarith only[ζ,d,t,n,v1,u0,u5,h.b0,h.so,h.cz,u3,v7,av,x,y,j,l,m,u8]
     ·rcases fee73 with ⟨u4,v3,u8⟩
      ·linarith only[ζ,d,t,n,v1,u0,u5,h.b0,h.so,h.cz,u3,v7,av,x,y,j,s,m,u8]
     ·rcases fee73 with ⟨u4,v3,u8⟩
      ·linarith only[ζ,d,t,n,v1,u0,u5,h.b0,h.so,h.cz,u3,v7,av,x,y,j,s,m,u8]
  ·have fee73:=uib.middle mix x (by decide) hp
   rcases id hp with j|⟨j,u7⟩|j;exact r0 Y1g 1 x j;rcases fee73 with ⟨l,v8,v4⟩|⟨l,v8⟩;rcases hf with s|s;linarith only[ζ,t,n,u1,h.b0,h.so,h.cz,u3,um,ut,uv,cm,hg,x,u9,u7,v4,s];rcases h.vCases with u4|⟨u4,v3,u8,y2,y9,y3⟩;rcases h.uCases with u2|⟨u2,y4,y5,w0,w1⟩;rcases h.bucket hg with o|⟨o,u6⟩|⟨o,u6⟩|⟨o,u6⟩;linarith only[ζ,h.q.hc,t,v1,h.b0,h.cz,u3,v7,ef,gr,her,x,u9,u7,v4,u4,u2,o];linarith only[ζ,t,n,v1,u0,u5,h.b0,h.so,h.cz,u3,v7,u9,j,u7,v4,s,u2,o,u6];linarith only[ζ,t,n,v1,u0,u5,h.b0,h.so,h.cz,u3,v7,u9,j,u7,v4,s,u2,o,u6];linarith only[ζ,t,n,v1,u0,u5,h.b0,h.so,h.cz,u3,v7,u9,j,u7,v4,s,u2,o,u6];linarith only[ζ,t,n,v1,h.b0,h.cz,u3,um,cm,hg,ef,u9,j,u7,v4,s,u4,y4,y5];obtain u2|u2:=step53 r 513;linarith only[hg,j,s,v3,y2,u2];linarith only[ζ,t,n,v1,h.b0,h.so,h.cz,u3,v7,cm,x,u9,u7,v4,s,u4,v3,y3,u2];exact r0 Y1g 2 j l;rcases fee73 with ⟨l,v8,v4⟩|⟨l,v8⟩;exact r0 Y1g 3 j l;linarith only[ζ,d,t,n,u0,u1,h.b0,h.cz,v0,um,ut,av,cm,gr,her,hw,u9,j,v8]
  ·have fee73:=uib.high mix x (by decide) (by decide)
   rcases fee73 with ⟨j,u7⟩
   ·linarith only[ζ,d,t,n,u0,u1,h.b0,h.cz,v0,um,ut,av,cm,gr,her,hw,x,u9,u7]
  ·have fee73:=uib.high mix x (by decide) (by decide)
   rcases fee73 with ⟨j,u7⟩
   ·linarith only[ζ,d,t,n,u0,u1,h.b0,h.cz,v0,um,ut,av,cm,gr,her,hw,x,y,u7]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.pay.pos
  have x:=h.q.he.2
  have u1:=h.q.hc
  have u2:=h.pay.pole.1
  have u4:=h.q.hi
  have u6:=h.q.hv.1
  have u7:=h.q.ha
  have v0:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=unO (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[ubq,auxSpec,Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with j|j
    ·have n:=j
     obtain ⟨m,u9⟩:=mixCell
     linarith only[ζ,u1,x,u4,u6,u7,h.b0,h.so,h.cz,s,u2,av,hg,hk,hL,hX,wax1,j,m,u9]
    ·rcases uca nuq with n|⟨n,d⟩
     ·have m:=j
      obtain ⟨l,o⟩:=mixCell
      linarith only[ζ,u1,x,v0,h.b0,h.so,h.cz,s,um,ut,uv,hg,hk,hL,hX,wax1,j,l,o]
     ·have m:=j
      obtain ⟨l,o⟩:=mixCell
      linarith only[hg,d,l]
   ·rcases nu with j|j
    ·have n:=j
     obtain ⟨m,u9,u3,v3⟩:=mixCell
     linarith only[ζ,u1,x,u4,u6,u7,h.b0,h.so,h.cz,s,u2,av,hg,hk,wax1,wax2,wax3,j,m,v3]
    ·rcases uca nuq with n|⟨n,d⟩
     ·have m:=j
      obtain ⟨l,o,v2,u8⟩:=mixCell
      linarith only[ζ,u1,x,v0,h.b0,h.so,h.cz,s,um,ut,uv,hg,hk,wax1,wax2,wax3,j,l,u8]
     ·have m:=j
      obtain ⟨l,o,v2,u8⟩:=mixCell
      linarith only[hg,d,l]
   ·rcases nu with j|j
    ·have n:=j
     obtain ⟨m,u9,u3,v3⟩:=mixCell
     linarith only[ζ,u1,x,u4,u6,u7,h.b0,h.so,h.cz,s,u2,av,hg,hk,wax1,wax2,wax3,j,m,v3]
    ·rcases uca nuq with n|⟨n,d⟩
     ·have m:=j
      obtain ⟨l,o,v2,u8⟩:=mixCell
      linarith only[ζ,u1,x,v0,h.b0,h.so,h.cz,s,um,ut,uv,hk,g0x0,wax1,wax2,wax3,j,n,u8]
     ·have m:=j
      obtain ⟨l,o,v2,u8⟩:=mixCell
      linarith only[hg,d,l]
   ·rcases nu with j|j
    ·have n:=j
     obtain ⟨m,u9,u3⟩:=mixCell
     linarith only[ζ,u1,x,u6,u7,h.b0,h.so,h.cz,s,u2,re,av,ue,hg,hk,lmu,xmu,wax2,j,u3]
    ·have n:=j
     obtain ⟨m,u9,u3⟩:=mixCell
     rcases h.vCases with l|⟨l,o,v2,u8,v9,v7⟩
     ·rcases uca nuq with u0|⟨u0,v6⟩
      ·linarith only[ζ,u1,x,v0,h.b0,h.so,h.cz,s,um,ut,hk,g0x0,wax0,wax1,wax2,j,u3,l,u0]
      ·have v1:=u0
       have v4:=v6
       rcases h.cash67 with u5|⟨u5,v5⟩;linarith only[ζ,u1,h.q.hr,h.q.hK,h.b0,h.cz,s,re,ut,ue,hk,g0x0,wax0,wax1,wax2,u3,l,u5];linarith only[ζ,u1,h.b0,h.cz,s,re,av,uk,ue,ie,hk,g0x0,wax0,wax1,wax2,u3,l,u5,v5]
     ·have vr:=hv l
      linarith only[ζ,u1,x,u4,h.b0,h.so,h.cz,s,u2,hk,g0x0,wax0,wax1,wax2,u3,l,v7,vr]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by clear ζ;omega)
   simp only[ubq,auxSpec] at y2
   have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain j|j:=nu2
   ·rcases nu with n|n;linarith only[ζ,x,u4,u6,u7,h.b0,h.so,h.cz,s,u2,av,cm,hs,hX,lmu2,xmu2,g0x0,y2,y,j,n];linarith only[ζ,x,u4,u6,u7,h.b0,h.so,h.cz,s,u2,av,cm,hk,lmu2,xmu2,xmu,g0x0,y2,y,j,n]
   ·rcases uca nuq2 with n|⟨n,d⟩
    ·rcases nu with m|m;linarith only[ζ,x,u4,u6,u7,h.b0,h.so,h.cz,s,u2,av,cm,hk,lmu,xmu,g0x0,y2,y,j,n,m];linarith only[ζ,x,v0,h.b0,h.so,h.cz,s,um,ut,uv,cm,hk,lmu2,xmu2,g0x0,y2,y,j,n,m]
    ·rcases nu with m|m
     ·linarith only[ζ,x,u4,u6,u7,h.b0,h.so,h.cz,s,u2,av,ue,cm,hk,lmu,xmu,g0x0,y2,y,d,m]
     ·rcases h.bucket hg with l|⟨l,o⟩|⟨l,o⟩|⟨l,o⟩
      ·exact p0 Yf 2 g0x0 l
      ·linarith only[ζ,x,v0,h.b0,h.so,h.cz,s,ut,uv,ue,hk,rv,xmu2,g0x0,y2,y,n,d,m,o]
      ·rcases h.vCases with u0|⟨u0,v6,y0,y1,y3,v8⟩
       ·rcases uca nuq with v1|⟨v1,v4⟩;linarith only[ζ,x,v0,h.b0,h.so,h.cz,s,um,ut,hk,xmu2,y2,y,n,d,m,l,o,u0,v1];rcases h.cash67 with u5|⟨u5,v5⟩;linarith only[ζ,h.q.hr,h.q.hK,h.b0,h.cz,s,re,ut,ue,hk,xmu,y2,y,d,l,o,u0,v1,v4,u5];linarith only[ζ,h.b0,h.cz,s,re,av,uk,ue,ie,hk,xmu,y2,y,d,l,o,u0,v1,v4,u5,v5]
       ·have vr:=hv u0
        linarith only[ζ,x,u4,h.b0,h.so,h.cz,s,u2,hk,xmu2,y2,y,n,d,m,l,o,u0,v8,vr]
      ·linarith only[ζ,x,h.b0,h.so,h.cz,s,re,ut,uv,ue,cm,hk,rv,xmu2,y2,y,n,d,m,o]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have x:=h.q.he.2
  have d:=h.q.hv.1
  have u0:=h.q.hc
  have u1:=h.q.hX
  have u3:=h.q.hL
  have u4:=h.q.hv.2
  have u6:=high.w2
  have u9:=h.q.ha
  have v1:=h.pay.pos
  have v2:=h.pay.pole.1
  have v3:=h.q.hi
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
   ·linarith only[d,u4,u9,h.b0,h.so,hg,hw,l,wax0]
   ·linarith only[d,u4,u9,h.b0,h.so,hg,hw,l,wax0]
   ·rcases fee73 with ⟨j,n,o⟩
    ·obtain m|m:=step53 r 511;linarith only[d,u4,u9,h.b0,h.so,hg,l,wax0,m];rcases h.uCases with u2|⟨u2,u7,v0,v6,v7⟩;obtain u5|u5:=h.byR74 255;linarith only[x,m,u5];linarith only[d,u4,h.b0,h.so,ie,hw,wax0,u5];linarith only[d,u4,h.b0,h.so,hg,hw,l,wax0,v0]
   ·rcases fee73 with ⟨j,n⟩
    ·linarith only[ζ,u0,u3,u1,x,d,u9,h.b0,h.so,h.cz,v1,v2,av,hg,la,l,wax0,wax1,n]
   ·rcases fee73 with ⟨j,n,o,s⟩
    ·linarith only[ζ,u0,x,d,u9,h.b0,h.so,h.cz,v1,v2,av,hg,la,l,wax0,wax1,wax2,wax3,s]
   ·rcases fee73 with ⟨j,n,o⟩
    ·obtain m|m:=h.byR74 178;linarith only[x,d,u4,u9,h.b0,h.so,hg,l,wax0,m];rcases h.uCases with u2|⟨u2,u7,v0,v6,v7⟩;rcases h.vCases with u5|⟨u5,v8,y0,y1,y3,y4⟩;obtain v5|v5:=step53 r 358;linarith only[d,u9,h.b0,h.so,hg,ie,l,wax0,m,v5];linarith only[ζ,u0,u3,x,v3,h.b0,h.so,h.cz,v1,v2,g0x0,wax0,wax1,wax2,o,u2,u5,v5];linarith only[ζ,u0,u3,x,v3,h.b0,h.so,h.cz,v1,v2,hg,l,wax0,wax1,wax2,o,u2,u5,v8];linarith only[ζ,u0,u3,x,v3,d,h.b0,h.so,h.cz,v1,um,hg,l,wax0,wax1,wax2,o,u7,v0]
   ·rcases h.ubv high with ⟨j,n⟩|⟨j,n,o,s⟩|⟨j,n,o,s⟩|⟨j,n,o,s,v4⟩|⟨j,n,o,s,v4⟩
    ·rcases h.cash67 with m|⟨m,t⟩
     ·exact p0 Yf 0 j m
     ·rcases fee73 with ⟨u2,u7,v0,_⟩
      ·linarith only[ζ,u0,u1,x,d,u4,h.b0,h.cz,v9,av,lm,l,u6,g0x0,wax0,wax1,wax2,t,v0]
    ·rcases fee73 with ⟨m,t,u8,_⟩
     ·obtain u2|u2:=step53 p 1653;linarith only[ζ,u0,u1,d,u4,h.b0,h.cz,ut,l,g0x0,wax0,wax1,wax2,j,n,o,s,u8,u2];obtain u5|u5:=step53 k 426;linarith only[ζ,u0,u1,x,u9,h.b0,h.cz,ut,lm,l,u6,g0x0,wax0,wax1,wax2,j,u8,u2,u5];linarith only[ζ,u0,u1,x,u4,h.b0,h.cz,ut,av,l,u6,g0x0,wax0,wax1,wax2,j,s,u8,u5]
    ·rcases fee73 with ⟨m,t,u8,_⟩
     ·rcases h.vCases with u2|⟨u2,u7,v0,v6,v7,y5⟩;linarith only[ζ,u0,u1,x,u9,h.b0,h.cz,ut,lm,l,g0x0,wax0,wax1,wax2,j,n,s,u8,u2];linarith only[x,v3,u6,o,u2,u7]
    ·rcases fee73 with ⟨m,t,u8,_⟩
     ·linarith only[ζ,u0,u1,d,u4,h.b0,h.cz,ut,ie,lm,l,g0x0,wax0,wax1,wax2,j,n,s,u8]
    ·rcases fee73 with ⟨m,t,u8,_⟩
     ·linarith only[ζ,u0,u1,x,d,h.b0,h.cz,ut,ie,lm,l,g0x0,wax0,wax1,wax2,j,n,s,u8]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨j,n⟩|⟨j,n,o,s⟩|⟨j,n,o,s⟩|⟨j,n,o,s,v4⟩|⟨j,n,o,s,v4⟩
     ·rcases h.cash67 with m|⟨m,t⟩
      ·exact p0 Yf 0 j m
      ·rcases fee73 with ⟨u2,u7⟩
       ·linarith only[ζ,u0,u3,u1,x,d,u4,h.b0,h.cz,v9,av,lm,l,u6,g0x0,wax0,y7,t,u7]
     ·rcases fee73 with ⟨m,t⟩
      ·linarith only[ζ,u0,u3,u1,x,d,u4,h.b0,h.cz,ut,l,u6,g0x0,wax0,y7,j,o,s,t]
     ·rcases fee73 with ⟨m,t⟩
      ·linarith only[ζ,u0,u3,u1,x,h.b0,h.cz,ut,ie,lm,l,u6,high.w5,g0x0,wax0,y7,j,s,t]
     ·rcases fee73 with ⟨m,t⟩
      ·linarith only[ζ,u0,u3,u1,d,u4,h.b0,h.cz,ut,ie,lm,l,g0x0,wax0,y7,j,n,s,t]
     ·rcases fee73 with ⟨m,t⟩
      ·linarith only[ζ,u0,u3,u1,x,d,h.b0,h.cz,ut,ie,lm,l,g0x0,wax0,y7,j,n,s,t]
    ·rcases h.ubv high with ⟨j,n⟩|⟨j,n,o,s⟩|⟨j,n,o,s⟩|⟨j,n,o,s,v4⟩|⟨j,n,o,s,v4⟩
     ·rcases h.cash67 with m|⟨m,t⟩
      ·exact p0 Yf 0 j m
      ·rcases fee73 with ⟨u2,u7⟩
       ·linarith only[ζ,u0,u3,u1,x,d,u4,h.b0,h.cz,v9,av,lm,l,u6,g0x0,wax1,ge8,t,u7]
     ·rcases fee73 with ⟨m,t⟩
      ·linarith only[ζ,u0,u3,u1,x,d,u4,h.b0,h.cz,ut,l,u6,g0x0,wax1,ge8,j,o,s,t]
     ·rcases fee73 with ⟨m,t⟩
      ·linarith only[ζ,u0,u3,u1,x,h.b0,h.cz,ut,ie,lm,l,u6,high.w5,g0x0,wax1,ge8,j,s,t]
     ·rcases fee73 with ⟨m,t⟩
      ·linarith only[ζ,u0,u3,u1,d,u4,h.b0,h.cz,ut,ie,lm,l,g0x0,wax1,ge8,j,n,s,t]
     ·rcases fee73 with ⟨m,t⟩
      ·linarith only[ζ,u0,u3,u1,x,d,h.b0,h.cz,ut,ie,lm,l,g0x0,wax1,ge8,j,n,s,t]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear ζ;omega)
   simp only[ubq,auxSpec] at y2
   linarith only[ζ,u3,u1,x,v3,h.b0,h.cz,v1,v2,un,av,lm,la,l,u6,g0x0,g0x1,y,y2]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear ζ;omega)
   simp only[ubq,auxSpec] at y2
   linarith only[ζ,u3,u1,x,v3,h.b0,h.cz,v1,v2,un,av,lm,la,l,u6,g0x0,g0x1,y,y2]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear ζ;omega)
   simp only[ubq,auxSpec] at y2
   linarith only[ζ,u3,u1,x,v3,h.b0,h.cz,v1,v2,un,av,lm,la,l,u6,g0x0,g0x1,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay71PriceProofG25663x252
