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
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1 → f0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f3 → g0
open ProximityPrize.SubmissionBinaryLower.LPR
section ProofsLocalPay72PriceProofA6463x179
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
theorem uCgt:Rules53 .a 128 ⟨30000003000,30000003000,-29999997000,7310845539,16287322383,-23598151923,0,0,3527081509,30000005000,818171517,1465103235,-14404479650,2226559285,1157808507,1539098281,343730452⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hc
  have t:=h.q.hL
  have o:=h.q.hX
  have u0:=h.q.hv.1
  have u1:=h.q.hr
  have u2:=h.q.he.1
  have u3:=h.limit
  have u6:=hz.hw
  have u8:=h.q.hv.2
  have v2:=h.q.hi
  have v3:=h.pay.pole.1
  have v4:=h.pay.pos
  have v6:=h.q.he.2
  have y3:=h.pay.floor
  have y4:=h.q.hp
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨l,m,u5,y6⟩|⟨l,m,u5,y6,w1⟩|⟨l,m⟩|⟨l,m,u5⟩|⟨l,m⟩|⟨l,m,u5⟩|⟨l,m,u5⟩|⟨l,m⟩
  ·linarith only[ζ,s,v2,h.b0,h.so,h.cz,v4,v3,un,ue,ezr,erz,l,m,u5,y6]
  ·linarith only[ζ,s,v2,h.b0,h.so,v4,v3,un,ue,ezr,erz,l,m,u5,y6,w1]
  ·rcases h.fix with x|⟨x,y7,y8⟩
   ·rcases h.noGPay with d|⟨d,v8⟩|d
    ·exact FQ.f8 Y16 0 u2 u0 u8 h.b0 h.so az u6 l d
    ·exact f0 Yd 0 x d
    ·rcases h.ucJ with ⟨v1,u9⟩|⟨v1,u9⟩|⟨v1,u9,y1,u7⟩|⟨v1,u9,y1,u7⟩|⟨v1,u9,y1,u7⟩|⟨v1,u9,y1,u7⟩|⟨v1,u9,y1,u7⟩
     ·exact f0 Yd 0 x v1
     ·linarith only[ζ,s,t,o,u0,u8,h.cz,u3,v3,ut,ez,ezr,l,m,d,u9]
     ·rcases h.ucM with y|y|y|y|⟨y,u4⟩|y|y|y;exact f0 Yd 0 x y;exact g0 Y1 0 u9 y;linarith only[ζ,s,t,o,u2,u0,u1,h.cz,ut,erz,l,m,x,y1,u7,y];obtain n|n:=step53 r 21;obtain j|j:=ubS y4 (by decide) 10;linarith only[ζ,s,t,o,u2,u0,u8,h.cz,u3,ut,erz,l,m,x,y,j];exact FQ.f2 Y24 0 u2 n j;linarith only[ζ,s,t,o,u2,u0,h.cz,y3,ut,ez,erz,l,m,x,y,n];linarith only[ζ,s,t,o,u2,h.cz,u3,v3,un,ezr,erz,u6,l,m,y,u4];linarith only[ζ,s,t,o,u2,u0,u8,u1,h.cz,ut,erz,l,m,x,y1,y];linarith only[ζ,s,t,o,u2,u0,u8,u1,h.cz,u3,ut,erz,l,m,x,y];linarith only[ζ,s,t,o,u2,u0,u8,u1,h.cz,u3,ut,erz,l,m,x,y]
     ·rcases h.zero67 with y|y|y|⟨y,u4⟩|y|y|y;exact f0 Yd 0 x y;exact g0 Y1 0 u9 y;rcases h.ucM with n|n|n|n|⟨n,v9⟩|n|n|n;exact f0 Yd 0 x n;exact g0 Y1 0 u9 n;linarith only[ζ,s,t,o,u2,u0,u1,h.cz,ut,erz,l,m,x,u7,y,n];linarith only[ζ,s,t,o,u2,u0,h.cz,u3,ut,ez,erz,l,m,x,u7,n];linarith only[ζ,s,t,o,u2,h.cz,u3,v3,un,ezr,erz,u6,l,m,n,v9];linarith only[ζ,s,t,o,u2,u0,u1,h.cz,ut,ez,erz,l,m,x,u7,n];linarith only[ζ,s,t,o,u2,u0,u1,h.cz,u3,ut,ez,erz,l,m,x,n];linarith only[ζ,s,t,o,u2,u0,u1,h.cz,u3,ut,ez,erz,l,m,x,n];rcases h.ucM with n|n|n|n|⟨n,v9⟩|n|n|n;exact f0 Yd 0 x n;exact g0 Y1 0 u9 n;linarith only[ζ,s,t,o,u2,u1,h.cz,v3,un,ezr,u6,l,m,y,u4,n];linarith only[ζ,s,t,o,u2,h.cz,u3,ut,ez,erz,u6,l,m,x,y,n];linarith only[ζ,s,t,o,u2,u8,h.cz,u3,v3,ut,ezr,erz,u6,l,m,v9];linarith only[ζ,s,t,o,u2,u8,h.cz,v3,un,ezr,erz,u6,l,m,y,n];linarith only[ζ,s,t,o,u2,u8,h.cz,u3,v3,ut,ezr,erz,u6,l,m,n];linarith only[ζ,s,t,o,u2,u0,u1,h.cz,u3,ut,ez,erz,l,m,x,n];linarith only[ζ,s,t,o,u2,u8,h.cz,v3,un,ezr,erz,u6,l,m,u7,y];rcases h.ucM with n|n|n|n|⟨n,v9⟩|n|n|n;exact f0 Yd 0 x n;exact g0 Y1 0 u9 n;linarith only[ζ,s,t,o,u2,u1,h.cz,ut,ezr,erz,l,m,x,u7,y,n];linarith only[ζ,s,t,o,u2,u0,h.cz,u3,ut,ez,erz,l,m,x,u7,n];linarith only[ζ,s,t,o,u2,u8,h.cz,u3,v3,ut,ezr,erz,u6,l,m,v9];linarith only[ζ,s,t,o,u2,u8,h.cz,v3,un,ezr,erz,u6,l,m,u7,n];linarith only[ζ,s,t,o,u2,u8,h.cz,u3,v3,ut,ezr,erz,u6,l,m,n];linarith only[ζ,s,t,o,u2,u0,u1,h.cz,u3,ut,ez,erz,l,m,x,n];linarith only[ζ,s,t,o,u2,u0,u1,h.cz,u3,ut,ez,erz,l,m,x,y]
     ·linarith only[ζ,s,t,o,u0,h.cz,ut,ez,ezr,erz,u6,l,m,x,y1,u7]
     ·rcases h.vCases with y|⟨y,u4,v0,v5,y9,y2⟩
      ·rcases h.zero67 with n|n|n|⟨n,v9⟩|n|n|n;exact f0 Yd 0 x n;exact g0 Y1 0 u9 n;rcases h.ucM with j|j|j|j|⟨j,y0⟩|j|j|j;exact f0 Yd 0 x j;exact g0 Y1 0 u9 j;linarith only[ζ,s,t,o,u2,u0,u1,h.cz,ut,erz,l,m,x,u7,n,j];linarith only[ζ,s,t,o,u2,u0,u8,h.cz,u3,ut,erz,l,m,x,u7,j];linarith only[ζ,s,t,o,u1,h.cz,u3,re,ut,u6,l,m,x,y,j,y0];linarith only[ζ,s,t,o,u2,u0,u8,u1,h.cz,ut,erz,l,m,x,u7,j];linarith only[ζ,s,t,o,u2,u0,u8,u1,h.cz,u3,ut,erz,l,m,x,j];linarith only[ζ,s,t,o,u2,u0,u8,u1,h.cz,u3,ut,erz,l,m,x,j];rcases h.ucM with j|j|j|j|⟨j,y0⟩|j|j|j;exact f0 Yd 0 x j;exact g0 Y1 0 u9 j;linarith only[ζ,s,t,o,u1,h.cz,ut,erz,u6,l,m,x,y,n,v9,j];linarith only[ζ,s,t,o,u8,h.cz,u3,ut,erz,u6,l,m,x,y,n,j];linarith only[ζ,s,t,o,u1,h.cz,u3,ut,ez,erz,l,m,x,y,j,y0];linarith only[ζ,s,t,o,u1,h.cz,ut,ez,erz,u6,l,m,x,u7,y,j];linarith only[ζ,s,t,o,u1,h.cz,u3,ut,ez,erz,u6,l,m,x,y,j];linarith only[ζ,s,t,o,u1,h.cz,u3,ut,ez,erz,u6,l,m,x,y,j];linarith only[ζ,s,t,o,u1,h.cz,ut,ez,erz,u6,l,m,x,u7,y,n];rcases h.ucM with j|j|j|j|⟨j,y0⟩|j|j|j;exact f0 Yd 0 x j;exact g0 Y1 0 u9 j;linarith only[ζ,s,t,o,u2,u1,h.cz,ut,erz,l,m,x,u7,y,n,j];linarith only[ζ,s,t,o,u2,u0,u8,h.cz,u3,ut,erz,l,m,x,n,j];linarith only[ζ,s,t,o,u1,h.cz,u3,ut,ez,erz,u6,l,m,x,y,y0];linarith only[ζ,s,t,o,u1,h.cz,ut,ez,erz,u6,l,m,x,u7,y,j];linarith only[ζ,s,t,o,u1,h.cz,u3,ut,ez,erz,u6,l,m,x,y,j];linarith only[ζ,s,t,o,u1,h.cz,u3,ut,ez,erz,u6,l,m,x,y,j];linarith only[ζ,s,t,o,u1,h.cz,u3,ut,ez,erz,u6,l,m,x,y,n]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y
       rcases h.zero67 with n|n|n|⟨n,v9⟩|n|n|n;exact f0 Yd 0 x n;exact g0 Y1 0 u9 n;linarith only[ζ,s,t,o,v2,h.cz,v3,l,m,u7,y,u4,y2,ve,vr,n];linarith only[ζ,s,t,o,v2,h.cz,v3,l,m,u7,y,u4,y2,ve,vr,v9];linarith only[ζ,s,t,o,v2,h.cz,v3,l,m,u7,y,u4,y2,ve,vr,n];linarith only[ζ,s,t,o,v2,h.cz,v3,l,m,u7,y,u4,y2,ve,vr,n];linarith only[ζ,s,t,o,v2,h.cz,v3,l,m,u7,y,u4,y2,ve,vr,n]
     ·rcases h.vCases with y|⟨y,u4,v0,v5,y9,y2⟩
      ·rcases h.zero67 with n|n|n|⟨n,v9⟩|n|n|n;exact f0 Yd 0 x n;exact g0 Y1 0 u9 n;rcases h.ucM with j|j|j|j|⟨j,y0⟩|j|j|j;exact f0 Yd 0 x j;exact g0 Y1 0 u9 j;linarith only[ζ,s,t,o,u2,u0,u1,h.cz,ut,erz,l,m,x,u7,n,j];linarith only[ζ,s,t,o,u2,u0,u8,h.cz,u3,ut,erz,l,m,x,u7,j];linarith only[ζ,s,t,o,u8,u1,h.cz,u3,ut,erz,l,m,x,y,j,y0];linarith only[ζ,s,t,o,u2,u0,u8,u1,h.cz,ut,erz,l,m,x,u7,j];linarith only[ζ,s,t,o,u2,u0,u8,u1,h.cz,u3,ut,erz,l,m,x,j];linarith only[ζ,s,t,o,u2,u0,u8,u1,h.cz,u3,ut,erz,l,m,x,j];rcases h.ucM with j|j|j|j|⟨j,y0⟩|j|j|j;exact f0 Yd 0 x j;exact g0 Y1 0 u9 j;linarith only[ζ,s,t,o,u1,h.cz,ut,erz,u6,l,m,x,u7,y,v9,j];linarith only[ζ,s,t,o,u2,u0,u8,h.cz,u3,ut,erz,l,m,x,n,j];linarith only[ζ,s,t,o,u1,h.cz,u3,ut,ez,erz,l,m,x,y,j,y0];linarith only[ζ,s,t,o,u1,h.cz,ut,ez,erz,u6,l,m,x,u7,y,j];linarith only[ζ,s,t,o,u1,h.cz,u3,ut,ez,erz,u6,l,m,x,y,j];linarith only[ζ,s,t,o,u1,h.cz,u3,ut,ez,erz,u6,l,m,x,y,j];linarith only[ζ,s,t,o,u1,h.cz,ut,ez,erz,u6,l,m,x,u7,y,n];rcases h.ucM with j|j|j|j|⟨j,y0⟩|j|j|j;exact f0 Yd 0 x j;exact g0 Y1 0 u9 j;linarith only[ζ,s,t,o,u1,h.cz,re,ut,erz,l,m,x,u7,y,n,j];linarith only[ζ,s,t,o,u2,u0,u8,h.cz,u3,ut,erz,l,m,x,n,j];linarith only[ζ,s,t,o,u1,h.cz,u3,ut,ez,erz,u6,l,m,x,y,y0];linarith only[ζ,s,t,o,u1,h.cz,ut,ez,erz,u6,l,m,x,u7,y,j];linarith only[ζ,s,t,o,u1,h.cz,u3,ut,ez,erz,u6,l,m,x,y,j];linarith only[ζ,s,t,o,u1,h.cz,u3,ut,ez,erz,u6,l,m,x,y,j];linarith only[ζ,s,t,o,u1,h.cz,u3,ut,ez,erz,u6,l,m,x,y,n]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y
       linarith only[ζ,s,t,o,h.b0,h.bi,h.cz,v3,l,m,d,u7,y,u4,y2,ve,vr]
   ·rcases h.cash67 with d|⟨d,v8⟩;exact f0 Yd 1 x d;linarith only[ζ,s,t,o,u2,u0,u8,u1,h.q.ha,h.cz,y3,ezr,erz,l,m,v8]
  ·rcases h.fix with x|⟨x,y7,y8⟩;rcases h.noGPay with d|⟨d,v8⟩|d;exact FQ.f8 Y16 0 u2 u0 u8 h.b0 h.so az u6 l d;exact f0 Yd 0 x d;linarith only[ζ,s,t,o,u2,u0,u8,h.q.ha,ut,erz,az,l,m,u5,x,d];rcases h.cash67 with d|⟨d,v8⟩;exact f0 Yd 1 x d;linarith only[ζ,s,t,o,u2,u0,u8,u1,h.q.ha,y3,ezr,erz,l,m,u5,v8]
  ·linarith only[ζ,s,t,o,u2,u0,u8,u1,h.q.ha,h.cz,y3,rb,ezr,erz,l,m]
  ·rcases h.vCases with x|⟨x,y7,y8,w0,w2,y5⟩
   ·rcases h.fix with d|⟨d,v8,w3⟩;obtain v1|v1:=ubS y4 (by decide) 15;linarith only[u0,ez,kwz,l,v1];rcases h.ucJ with ⟨y,u4⟩|⟨y,u4⟩|⟨y,u4,v0,v5⟩|⟨y,u4,v0,v5⟩|⟨y,u4,v0,v5⟩|⟨y,u4,v0,v5⟩|⟨y,u4,v0,v5⟩;exact f0 Yd 0 d y;obtain n|n:=ubS (ubj a) (by decide) 0;obtain j|j:=step53 w 0;linarith only[ζ,s,t,v2,h.q.hK,h.cz,v4,ut,l,m,u5,x,d,v1,j];linarith only[ζ,s,t,u0,h.b0,h.so,h.cz,v4,ut,ay,l,m,u5,d,v1,u4,n,j];obtain j|j:=step53 w 0;linarith only[ζ,s,t,v2,h.q.hK,h.cz,v4,ut,l,m,u5,x,d,v1,j];linarith only[ζ,s,t,v6,u0,h.b0,h.so,h.cz,v4,ut,ez,l,m,u5,d,j];linarith only[ζ,s,t,v6,u0,h.b0,h.so,h.cz,y3,ut,ez,l,m,u5,d,u4,v0];linarith only[ζ,s,t,v6,v2,h.b0,h.so,h.cz,ut,l,m,u5,x,d,u4,v0,v5];linarith only[ζ,s,t,v6,u0,h.b0,h.so,h.cz,y3,ut,ez,l,m,u5,d,u4,v0];linarith only[ζ,s,t,v6,h.b0,h.so,h.cz,ut,ez,l,m,u5,x,d,u4,v0,v5];linarith only[ζ,s,t,v6,u0,h.b0,h.so,h.cz,ut,ez,l,m,u5,d,u4,v0,v5];rcases h.cash67 with v1|⟨v1,u9⟩;exact f0 Yd 1 d v1;rcases h.uCases with y|⟨y,u4,v0,v5,y9⟩;obtain n|n:=ubS y4 (by decide) 15;linarith only[u0,ez,kwz,l,n];obtain j|j:=h.byT74 0;exact FQ.f2 Y24 1 d y j;linarith only[ζ,s,t,v6,v2,h.b0,h.so,h.cz,v4,l,m,u5,x,y,n,j];obtain n|n:=ubS y4 (by decide) 15;linarith only[u0,ez,kwz,l,n];obtain j|j:=step53 T 10;obtain v7|v7:=step53 r 33;linarith only[ζ,s,t,v6,v2,h.cz,uk,l,m,u5,x,u9,y,v0,j,v7];linarith only[ζ,s,t,v6,v2,h.cz,v4,uk,l,m,u5,x,u9,y,v0,v7];obtain v7|v7:=h.byT74 2;exact FQ.f2 Y24 2 um j v7;linarith only[ζ,s,t,v6,v2,h.cz,v4,um,uk,m,u5,x,n,v7]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv x
    rcases h.neg hz with d|⟨d,v8⟩;linarith only[ζ,s,t,v2,h.cz,v4,v3,l,m,u5,x,w0,y5,ve,d];linarith only[ζ,s,t,v2,h.cz,v4,v3,kz,l,m,u5,x,y5,ve,v8]
  ·rcases h.vCases with x|⟨x,y7,y8,w0,w2,y5⟩
   ·rcases h.fix with d|⟨d,v8,w3⟩;obtain v1|v1:=ubS y4 (by decide) 15;linarith only[u0,ez,kwz,l,v1];rcases h.ucJ with ⟨y,u4⟩|⟨y,u4⟩|⟨y,u4,v0,v5⟩|⟨y,u4,v0,v5⟩|⟨y,u4,v0,v5⟩|⟨y,u4,v0,v5⟩|⟨y,u4,v0,v5⟩;exact f0 Yd 0 d y;obtain n|n:=ubS (ubj a) (by decide) 0;obtain j|j:=step53 w 0;linarith only[ζ,s,t,o,v2,h.q.hK,v4,ut,l,m,u5,x,d,v1,j];linarith only[ζ,s,t,o,u0,h.b0,h.so,v4,ut,ay,l,m,u5,d,v1,u4,n,j];obtain j|j:=step53 w 0;linarith only[ζ,s,t,o,v2,h.q.hK,v4,ut,l,m,u5,x,d,v1,j];linarith only[ζ,s,t,o,v6,u0,h.b0,h.so,v4,ut,ez,l,m,u5,d,j];linarith only[ζ,s,t,o,v6,u0,h.b0,h.so,y3,ut,ez,l,m,u5,d,u4,v0];linarith only[ζ,s,t,o,v6,v2,h.b0,h.so,ut,l,m,u5,x,d,u4,v0,v5];linarith only[ζ,s,t,o,v6,u0,h.b0,h.so,y3,ut,ez,l,m,u5,d,u4,v0];linarith only[ζ,s,t,o,v6,h.b0,h.so,ut,ez,l,m,u5,x,d,u4,v0,v5];linarith only[ζ,s,t,o,v6,u0,h.b0,h.so,ut,ez,l,m,u5,d,u4,v0,v5];rcases h.cash67 with v1|⟨v1,u9⟩;exact f0 Yd 1 d v1;rcases h.uCases with y|⟨y,u4,v0,v5,y9⟩;obtain n|n:=ubS y4 (by decide) 15;linarith only[u0,ez,kwz,l,n];obtain j|j:=h.byT74 0;exact FQ.f2 Y24 1 d y j;linarith only[ζ,s,t,o,v6,v2,h.b0,h.so,v4,l,m,u5,x,y,n,j];obtain n|n:=ubS y4 (by decide) 15;linarith only[u0,ez,kwz,l,n];obtain j|j:=step53 T 10;obtain v7|v7:=step53 r 33;linarith only[ζ,s,t,o,v6,v2,uk,l,m,u5,x,u9,y,v0,j,v7];linarith only[ζ,s,t,o,v6,v2,v4,uk,l,m,u5,x,u9,y,v0,v7];obtain v7|v7:=h.byT74 2;exact FQ.f2 Y24 2 um j v7;linarith only[ζ,s,t,o,v6,v2,v4,um,uk,m,u5,x,n,v7]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv x
    rcases h.neg hz with d|⟨d,v8⟩;linarith only[ζ,s,t,o,v2,v4,v3,l,m,u5,x,w0,y5,ve,d];linarith only[ζ,s,t,o,v2,v4,v3,kz,l,m,u5,x,y5,ve,v8]
  ·linarith only[ζ,s,t,o,v2,h.cz,v4,ut,uv,uk,ez,kz,kwz,l,m]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hX
  have t:=h.q.hi
  have x:=h.pay.pos
  have y:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases ucN cost hp with ⟨l,j⟩|⟨l,j,n⟩|⟨l,j,n⟩|⟨l,j⟩;rcases hf with m|m;linarith only[ζ,h.q.hL,s,t,h.q.hK,h.cz,x,y,un,uv,cm,hg,ie,j,m];linarith only[ζ,h.q.hL,s,h.q.he.1,t,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,x,y,av,cm,hg,l,j,m];rcases hf with m|m;linarith only[ζ,h.q.hL,s,t,h.b0,h.so,h.cz,x,y,ut,uv,cm,hg,ie,l,n,m];linarith only[ζ,h.q.hL,s,h.q.he.1,t,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,x,y,av,cm,hg,j,n,m];linarith only[ζ,s,t,h.b0,h.so,h.cz,x,ut,uv,cm,hg,ie,gr,her,l,j,n];linarith only[ζ,h.q.hL,s,h.q.he.2,t,h.cz,y,h.pay.floor,uv,av,cm,ie,gr,her,hw,l,j]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.hi
  have m:=h.pay.pos
  have n:=h.pay.pole.1
  have s:=h.q.hc
  have x:=h.q.he.1
  have u1:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with j|j;linarith only[ζ,s,x,l,u1,h.q.ha,h.b0,h.so,h.cz,m,n,av,hg,hk,hL,hX,wax0,wax1,j];linarith only[ζ,s,l,h.b0,h.so,h.cz,m,n,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,j];rcases nu with j|j;linarith only[ζ,s,x,l,u1,h.q.ha,h.b0,h.so,h.cz,m,n,av,hg,hk,wax0,wax1,wax2,wax3,j];linarith only[ζ,s,l,h.b0,h.so,h.cz,m,n,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,j];rcases nu with j|j;linarith only[ζ,s,x,l,u1,h.q.ha,h.b0,h.so,h.cz,m,n,av,hg,hk,wax0,wax1,wax2,wax3,j];linarith only[ζ,s,l,h.b0,h.so,h.cz,m,n,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,j];linarith only[ζ,s,x,l,h.b0,h.so,h.cz,m,n,un,ur,hk,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j;linarith only[ζ,x,l,u1,h.q.ha,h.b0,h.so,h.cz,m,n,av,cm,hk,hX,lmu,xmu,g0x0,y,j];rcases uca nuq with o|⟨o,u2⟩;linarith only[ζ,l,h.b0,h.so,h.cz,m,n,ut,uv,cm,ie,hk,lmu,xmu,g0x0,y,j,o];rcases h.bucket hg with d|⟨d,u0⟩|⟨d,u0⟩|⟨d,u0⟩;exact f0 Yd 2 g0x0 d;linarith only[ζ,x,l,h.b0,h.so,h.cz,m,n,un,ur,hk,rv,xmu,g0x0,y,o,u2,u0];linarith only[ζ,x,l,h.b0,h.so,h.cz,m,n,un,ur,hk,rv,xmu,y,o,u2,d,u0];linarith only[ζ,l,h.b0,h.so,h.cz,m,n,ut,ur,cm,ie,hk,rv,xmu,y,j,o,u0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have m:=h.q.hc
  have s:=h.q.hX
  have t:=h.pay.pole.1
  have x:=h.pay.pos
  have o:=h.q.hL
  have d:=h.q.hi
  have u0:=h.q.hv.1
  have u1:=h.q.he.1
  have u5:=h.q.ha
  have u6:=high.w2
  have u9:=h.q.hv.2
  have v3:=h.q.he.2
  have y0:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun ζ=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact FQ.f8 Y16 1 u0 u9 u5 h.b0 h.so hg hw j wax0
   ·exact FQ.f8 Y16 2 u0 u9 u5 h.b0 h.so hg hw j wax0
   ·linarith only[ζ,m,s,u0,u5,h.b0,h.so,h.cz,x,t,av,hg,ie,hw,j,wax0,wax1,wax2]
   ·linarith only[ζ,m,o,s,u1,d,u0,u5,h.b0,h.so,h.cz,x,t,av,hg,j,wax0,wax1]
   ·linarith only[ζ,m,u1,d,u0,u5,h.b0,h.so,h.cz,x,t,av,hg,j,wax0,wax1,wax2,wax3]
   ·obtain n|n:=step53 r 89;linarith only[ζ,m,o,u0,h.b0,h.cz,x,t,un,av,hg,ie,la,j,wax0,wax1,wax2,n];rcases h.vCases with l|⟨l,u7,v4,v5,v6,v2⟩;rcases h.uCases with u3|⟨u3,v7,v8,y1,y2⟩;obtain v0|v0:=step53 a 0;linarith only[ζ,m,o,u1,d,h.cz,x,t,j,g0x0,wax0,wax1,wax2,n,l,u3,v0];obtain v1|v1:=step53 k 83;linarith only[ζ,m,o,u0,h.b0,h.so,h.cz,x,t,ie,g0x0,wax0,wax1,wax2,n,u3,v1];linarith only[ζ,m,o,u1,d,h.cz,x,t,hg,j,wax0,wax1,wax2,l,u3,v0,v1];linarith only[ζ,m,o,u1,d,h.b0,h.so,h.cz,x,um,hg,j,wax0,wax1,wax2,l,v7,v8];linarith only[ζ,m,o,d,h.b0,h.so,h.cz,x,t,hg,ie,j,wax0,wax1,wax2,l,u7,v2]
   ·rcases h.ubv high with ⟨n,u2⟩|⟨n,u2,u8,u4⟩|⟨n,u2,u8,u4⟩|⟨n,u2,u8,u4,v9⟩|⟨n,u2,u8,u4,v9⟩;rcases h.cash67 with l|⟨l,u7⟩;exact f0 Yd 1 n l;linarith only[ζ,m,s,u1,d,h.cz,y0,av,ie,lm,j,u6,g0x0,wax0,wax1,wax2,u7];obtain l|l:=h.byR74 42;obtain u3|u3:=step53 p 373;exact FQ.f9 Yr 0 v3 u0 u9 j g0x0 wax0 u2 u4 l u3;linarith only[ζ,m,s,v3,u5,h.cz,ut,hg,lm,j,u6,wax0,wax1,wax2,n,l,u3];linarith only[ζ,m,s,d,h.cz,ut,ie,j,g0x0,wax0,wax1,wax2,n,u2,u8,u4,l];rcases h.vCases with l|⟨l,u7,v4,v5,v6,v2⟩;linarith only[ζ,m,s,v3,h.cz,ut,lm,j,high.w5,g0x0,wax0,wax1,wax2,n,u2,u4,l];linarith only[v3,d,u6,u8,l,u7];linarith only[ζ,m,s,u1,u0,h.cz,ut,ie,lm,j,g0x0,wax0,wax1,wax2,n,u2,u4];linarith only[ζ,m,s,u1,u0,h.cz,ut,ie,lm,j,g0x0,wax0,wax1,wax2,n,u2,u4]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[ζ,m,o,s,u9,u5,h.cz,t,y0,av,ie,lm,j,u6,g0x0,wax0,wax1]
    ·linarith only[ζ,m,o,s,u9,u5,h.cz,t,y0,av,ie,lm,j,u6,g0x0,wax1,ge8]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,o,s,u1,d,h.b0,h.so,h.cz,x,t,un,av,lm,j,u6,g0x0,g0x1,y]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,o,s,u1,d,h.b0,h.so,h.cz,x,t,un,av,lm,j,u6,g0x0,g0x1,y]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,o,s,u1,d,u0,u5,h.b0,h.so,h.cz,x,t,av,j,u6,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay72PriceProofA6463x179


section ProofsLocalPay72PriceProofA6463x145tr9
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
theorem uCgs:Rules53 .a 64 ⟨28656829914,25235834608,-39999997000,8308083378,15830823148,-24138906126,30270926,0,7857908337,40000000120,547032887,1476703011,-14695770659,3888662032,878322637,486941752,648110337⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hc
  have t:=h.q.hL
  have o:=h.q.hX
  have d:=h.q.he.1
  have u0:=h.q.hr
  have u2:=h.limit
  have u3:=h.q.hi
  have u6:=h.q.hv.1
  have v2:=h.pay.pos
  have v5:=h.pay.pole.1
  have v7:=h.q.hv.2
  have v9:=h.q.he.2
  have w0:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨j,m,u8,y2⟩|⟨j,m,u8,y2,y6⟩|⟨j,m⟩|⟨j,m,u8⟩|⟨j,m⟩|⟨j,m,u8⟩|⟨j,m,u8⟩|⟨j,m⟩
  ·linarith only[ζ,s,u3,h.q.hK,h.bi,h.cz,v2,v5,un,ue,ezr,erz,j,m,u8,y2]
  ·linarith only[ζ,s,u3,h.q.hK,h.bi,v2,v5,un,ue,ezr,erz,j,m,u8,y2,y6]
  ·rcases h.fix with l|⟨l,y7,y8⟩
   ·rcases h.noGPay with u5|⟨u5,y1⟩|u5
    ·linarith only[ζ,s,t,o,d,u6,v7,h.bi,h.cz,v2,ut,erz,az,j,m,l,u5]
    ·exact f0 Yy 0 l u5
    ·rcases h.ucJ with ⟨u9,u7⟩|⟨u9,u7⟩|⟨u9,u7,v6,u4⟩|⟨u9,u7,v6,u4⟩|⟨u9,u7,v6,u4⟩|⟨u9,u7,v6,u4⟩|⟨u9,u7,v6,u4⟩
     ·exact f0 Yy 0 l u9
     ·linarith only[ζ,s,t,o,u3,h.bi,h.cz,u2,v5,un,uv,ez,ezr,j,m,u5,u7]
     ·rcases h.ucM with y|y|y|y|⟨y,v0⟩|y|y|y;exact f0 Yy 0 l y;exact g0 Y1 0 u7 y;linarith only[ζ,s,t,o,d,u3,u6,h.bi,h.cz,v5,un,ezr,erz,j,m,u4,y];linarith only[ζ,s,t,o,d,u6,v7,h.bi,h.cz,u2,ut,ezr,erz,j,m,l,y];linarith only[ζ,s,t,o,d,u6,h.bi,h.cz,u2,v5,un,ez,ezr,erz,j,m,v0];linarith only[ζ,s,t,o,d,u6,h.bi,h.cz,ut,ez,ezr,erz,j,m,l,v6,y];linarith only[ζ,s,t,o,d,u6,h.bi,h.cz,u2,v5,un,ez,ezr,erz,j,m,y];linarith only[ζ,s,t,o,d,u6,h.bi,h.cz,u2,v5,un,ez,ezr,erz,j,m,y]
     ·rcases h.zero66 with y|y|y|y
      ·exact f0 Yy 0 l y
      ·exact g0 Y1 0 u7 y
      ·rcases h.vCases with u1|⟨u1,y0,w2,w3,w4,y9⟩
       ·rcases h.zero67 with x|x|x|⟨x,v3⟩|x|x|x;exact f0 Yy 0 l x;exact g0 Y1 0 u7 x;rcases h.ucM with n|n|n|n|⟨n,v1⟩|n|n|n;exact f0 Yy 0 l n;exact g0 Y1 0 u7 n;linarith only[ζ,s,t,o,d,u3,u6,u0,h.bi,h.cz,ut,erz,j,m,l,x,n];linarith only[ζ,s,t,o,d,u6,u0,h.bi,h.cz,u2,ut,ez,erz,j,m,l,n];linarith only[ζ,s,t,o,d,u0,h.bi,h.cz,u2,ut,ez,erz,j,m,l,u1,v1];linarith only[ζ,s,t,o,u0,h.bi,h.cz,ut,erz,j,m,l,v6,u4,y,u1,n];linarith only[ζ,s,t,o,d,u0,h.bi,h.cz,u2,ut,ez,erz,j,m,l,u1,n];linarith only[ζ,s,t,o,d,u0,h.bi,h.cz,u2,ut,ez,erz,j,m,l,u1,n];rcases h.ucM with n|n|n|n|⟨n,v1⟩|n|n|n;exact f0 Yy 0 l n;exact g0 Y1 0 u7 n;linarith only[ζ,s,t,o,u3,u0,h.bi,h.cz,ut,erz,j,m,l,y,u1,v3,n];linarith only[ζ,s,t,o,d,u6,u0,h.bi,h.cz,u2,ut,ez,erz,j,m,l,n];linarith only[ζ,s,t,o,d,u0,h.bi,h.cz,u2,ut,ez,erz,j,m,l,u1,v1];linarith only[ζ,s,t,o,u0,h.bi,h.cz,ut,erz,j,m,l,v6,u4,y,u1,n];linarith only[ζ,s,t,o,d,u0,h.bi,h.cz,u2,ut,ez,erz,j,m,l,u1,n];linarith only[ζ,s,t,o,d,u0,h.bi,h.cz,u2,ut,ez,erz,j,m,l,u1,n];linarith only[ζ,s,t,o,u3,u0,h.bi,h.cz,ut,erz,j,m,l,u4,y,u1,x];rcases h.ucM with n|n|n|n|⟨n,v1⟩|n|n|n;exact f0 Yy 0 l n;exact g0 Y1 0 u7 n;linarith only[ζ,s,t,o,u0,h.bi,h.cz,ut,erz,j,m,l,u4,y,u1,x,n];linarith only[ζ,s,t,o,d,u6,u0,h.bi,h.cz,u2,ut,ez,erz,j,m,l,n];linarith only[ζ,s,t,o,d,u0,h.bi,h.cz,u2,ut,ez,erz,j,m,l,u1,v1];linarith only[ζ,s,t,o,u0,h.bi,h.cz,ut,erz,j,m,l,v6,u4,y,u1,n];linarith only[ζ,s,t,o,d,u0,h.bi,h.cz,u2,ut,ez,erz,j,m,l,u1,n];linarith only[ζ,s,t,o,d,u0,h.bi,h.cz,u2,ut,ez,erz,j,m,l,u1,n];rcases h.ucM with n|n|n|n|⟨n,v1⟩|n|n|n;exact f0 Yy 0 l n;exact g0 Y1 0 u7 n;linarith only[ζ,s,t,o,u0,h.bi,h.cz,ut,erz,j,m,l,u4,y,u1,x,n];linarith only[ζ,s,t,o,d,u6,u0,h.bi,h.cz,u2,ut,ez,erz,j,m,l,n];linarith only[ζ,s,t,o,d,u0,h.bi,h.cz,u2,ut,ez,erz,j,m,l,u1,v1];linarith only[ζ,s,t,o,u0,h.bi,h.cz,ut,erz,j,m,l,v6,u4,y,u1,n];linarith only[ζ,s,t,o,d,u0,h.bi,h.cz,u2,ut,ez,erz,j,m,l,u1,n];linarith only[ζ,s,t,o,d,u0,h.bi,h.cz,u2,ut,ez,erz,j,m,l,u1,n]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv u1
        linarith only[ζ,s,t,o,u3,h.bi,h.cz,v5,j,m,u4,y,u1,y0,y9,vr,vw]
      ·rcases h.zero67 with u1|u1|u1|⟨u1,y0⟩|u1|u1|u1;exact f0 Yy 0 l u1;exact g0 Y1 0 u7 u1;linarith only[ζ,s,t,o,d,u3,u6,h.bi,h.cz,ut,ezr,erz,j,m,l,y,u1];linarith only[ζ,s,t,o,d,u3,u0,h.bi,h.cz,ut,ezr,erz,j,m,l,y,y0];linarith only[ζ,s,t,o,d,u3,u6,h.bi,h.cz,v5,un,ezr,erz,j,m,u4,u1];linarith only[ζ,s,t,o,d,u0,h.bi,h.cz,v5,ut,ezr,erz,j,m,u4,y,u1];linarith only[ζ,s,t,o,d,u0,h.bi,h.cz,ut,ezr,erz,j,m,l,v6,y,u1]
     ·linarith only[ζ,s,t,o,d,u6,v7,h.bi,h.cz,ut,ezr,erz,j,m,l,v6,u4]
     ·rcases h.vCases with y|⟨y,v0,v4,v8,y4,y3⟩
      ·rcases h.neg hz with u1|⟨u1,y0⟩;rcases h.zero67 with x|x|x|⟨x,v3⟩|x|x|x;exact f0 Yy 0 l x;exact g0 Y1 0 u7 x;rcases h.ucM with n|n|n|n|⟨n,v1⟩|n|n|n;exact f0 Yy 0 l n;exact g0 Y1 0 u7 n;linarith only[ζ,s,t,o,u3,h.bi,h.cz,re,ut,erz,hz.hw,j,m,l,y,x,n];linarith only[ζ,s,t,o,d,u6,h.bi,h.cz,u2,re,ut,ez,erz,j,m,l,n];linarith only[ζ,s,t,o,d,h.bi,h.cz,u2,re,ut,ez,erz,j,m,l,y,v1];linarith only[ζ,s,t,o,d,h.bi,h.cz,re,ut,ez,erz,j,m,l,u4,y,n];linarith only[ζ,s,t,o,d,h.bi,h.cz,u2,re,ut,ez,erz,j,m,l,y,n];linarith only[ζ,s,t,o,d,h.bi,h.cz,u2,re,ut,ez,erz,j,m,l,y,n];rcases h.ucM with n|n|n|n|⟨n,v1⟩|n|n|n;exact f0 Yy 0 l n;exact g0 Y1 0 u7 n;linarith only[ζ,s,t,o,u0,h.bi,h.cz,re,ut,ue,erz,j,m,l,y,v3,n];linarith only[ζ,s,t,o,d,u6,h.bi,h.cz,u2,re,ut,ez,erz,j,m,l,n];linarith only[ζ,s,t,o,d,u0,h.bi,h.cz,u2,ut,ez,erz,j,m,l,y,v1];linarith only[ζ,s,t,o,d,u0,h.bi,h.cz,ut,ez,erz,j,m,l,u4,y,n];linarith only[ζ,s,t,o,d,u0,h.bi,h.cz,u2,ut,ez,erz,j,m,l,y,n];linarith only[ζ,s,t,o,d,u0,h.bi,h.cz,u2,ut,ez,erz,j,m,l,y,n];linarith only[ζ,s,t,o,d,u0,h.bi,h.cz,ut,ez,erz,j,m,l,u4,y,x];rcases h.ucM with n|n|n|n|⟨n,v1⟩|n|n|n;exact f0 Yy 0 l n;exact g0 Y1 0 u7 n;linarith only[ζ,s,t,o,u0,h.bi,h.cz,re,ut,erz,j,m,l,u4,y,x,n];linarith only[ζ,s,t,o,d,u6,h.bi,h.cz,u2,re,ut,ez,erz,j,m,l,n];linarith only[ζ,s,t,o,d,u0,h.bi,h.cz,u2,ut,ez,erz,j,m,l,y,v1];linarith only[ζ,s,t,o,d,u0,h.bi,h.cz,ut,ez,erz,j,m,l,u4,y,n];linarith only[ζ,s,t,o,d,u0,h.bi,h.cz,u2,ut,ez,erz,j,m,l,y,n];linarith only[ζ,s,t,o,d,u0,h.bi,h.cz,u2,ut,ez,erz,j,m,l,y,n];rcases h.ucM with n|n|n|n|⟨n,v1⟩|n|n|n;exact f0 Yy 0 l n;exact g0 Y1 0 u7 n;linarith only[ζ,s,t,o,u0,h.bi,h.cz,re,ut,erz,j,m,l,u4,y,x,n];linarith only[ζ,s,t,o,d,u6,h.bi,h.cz,u2,re,ut,ez,erz,j,m,l,n];linarith only[ζ,s,t,o,d,u0,h.bi,h.cz,u2,ut,ez,erz,j,m,l,y,v1];linarith only[ζ,s,t,o,d,u0,h.bi,h.cz,ut,ez,erz,j,m,l,u4,y,n];linarith only[ζ,s,t,o,d,u0,h.bi,h.cz,u2,ut,ez,erz,j,m,l,y,n];linarith only[ζ,s,t,o,d,u0,h.bi,h.cz,u2,ut,ez,erz,j,m,l,y,n];rcases h.zero67 with x|x|x|⟨x,v3⟩|x|x|x;exact f0 Yy 0 l x;exact g0 Y1 0 u7 x;linarith only[ζ,s,t,o,u3,u0,h.bi,h.cz,u2,re,ut,j,m,l,y,u1,x];linarith only[ζ,s,t,o,u3,u0,h.bi,h.cz,u2,re,ut,j,m,l,y,u1,v3];linarith only[ζ,s,t,o,d,u3,h.q.ha,h.bi,h.cz,re,ut,j,m,l,y,u1,x];linarith only[ζ,s,t,o,d,u3,h.bi,h.cz,u2,re,ut,j,m,l,y,u1,x];linarith only[ζ,s,t,o,u0,h.bi,h.cz,u2,re,ut,ue,j,m,l,y,u1,x]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y
       linarith only[ζ,s,t,o,u3,h.bi,h.cz,v5,j,m,u5,u4,y,v0,y3,ve,vr]
     ·rcases h.vCases with y|⟨y,v0,v4,v8,y4,y3⟩
      ·rcases h.zero67 with u1|u1|u1|⟨u1,y0⟩|u1|u1|u1;exact f0 Yy 0 l u1;exact g0 Y1 0 u7 u1;rcases h.ucM with x|x|x|x|⟨x,v3⟩|x|x|x;exact f0 Yy 0 l x;exact g0 Y1 0 u7 x;linarith only[ζ,s,t,o,u3,h.bi,h.cz,re,ut,erz,hz.hw,j,m,l,y,u1,x];linarith only[ζ,s,t,o,d,u6,v7,u0,h.bi,h.cz,u2,ut,erz,j,m,l,x];linarith only[ζ,s,t,o,v7,u0,h.bi,h.cz,u2,re,ut,erz,j,m,l,y,v3];linarith only[ζ,s,t,o,d,h.bi,h.cz,re,ut,ez,erz,j,m,l,u4,y,x];linarith only[ζ,s,t,o,v7,u0,h.bi,h.cz,u2,re,ut,erz,j,m,l,y,x];linarith only[ζ,s,t,o,d,v7,u0,h.bi,h.cz,u2,ut,erz,j,m,l,y,x];rcases h.ucM with x|x|x|x|⟨x,v3⟩|x|x|x;exact f0 Yy 0 l x;exact g0 Y1 0 u7 x;linarith only[ζ,s,t,o,u0,h.bi,h.cz,re,ut,ue,erz,j,m,l,y,y0,x];linarith only[ζ,s,t,o,d,u6,v7,u0,h.bi,h.cz,u2,ut,erz,j,m,l,x];linarith only[ζ,s,t,o,d,u0,h.bi,h.cz,u2,ut,ez,erz,j,m,l,y,v3];linarith only[ζ,s,t,o,d,u0,h.bi,h.cz,ut,ez,erz,j,m,l,u4,y,x];linarith only[ζ,s,t,o,d,u0,h.bi,h.cz,u2,ut,ez,erz,j,m,l,y,x];linarith only[ζ,s,t,o,d,u0,h.bi,h.cz,u2,ut,ez,erz,j,m,l,y,x];linarith only[ζ,s,t,o,d,u0,h.bi,h.cz,ut,ez,erz,j,m,l,u4,y,u1];rcases h.ucM with x|x|x|x|⟨x,v3⟩|x|x|x;exact f0 Yy 0 l x;exact g0 Y1 0 u7 x;linarith only[ζ,s,t,o,u0,h.bi,h.cz,re,ut,erz,j,m,l,u4,y,u1,x];linarith only[ζ,s,t,o,d,u6,v7,u0,h.bi,h.cz,u2,ut,erz,j,m,l,x];linarith only[ζ,s,t,o,d,u0,h.bi,h.cz,u2,ut,ez,erz,j,m,l,y,v3];linarith only[ζ,s,t,o,d,u0,h.bi,h.cz,ut,ez,erz,j,m,l,u4,y,x];linarith only[ζ,s,t,o,d,u0,h.bi,h.cz,u2,ut,ez,erz,j,m,l,y,x];linarith only[ζ,s,t,o,d,u0,h.bi,h.cz,u2,ut,ez,erz,j,m,l,y,x];rcases h.ucM with x|x|x|x|⟨x,v3⟩|x|x|x;exact f0 Yy 0 l x;exact g0 Y1 0 u7 x;linarith only[ζ,s,t,o,u0,h.bi,h.cz,re,ut,erz,j,m,l,u4,y,u1,x];linarith only[ζ,s,t,o,d,u6,v7,u0,h.bi,h.cz,u2,ut,erz,j,m,l,x];linarith only[ζ,s,t,o,d,u0,h.bi,h.cz,u2,ut,ez,erz,j,m,l,y,v3];linarith only[ζ,s,t,o,d,u0,h.bi,h.cz,ut,ez,erz,j,m,l,u4,y,x];linarith only[ζ,s,t,o,d,u0,h.bi,h.cz,u2,ut,ez,erz,j,m,l,y,x];linarith only[ζ,s,t,o,d,u0,h.bi,h.cz,u2,ut,ez,erz,j,m,l,y,x]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y
       linarith only[ζ,s,t,o,u3,h.bi,h.cz,v5,j,m,u5,u4,y,v0,y3,ve,vr]
   ·rcases h.cash67 with u5|⟨u5,y1⟩;exact f0 Yy 1 l u5;linarith only[ζ,s,t,o,d,u3,u6,h.q.ha,h.bi,h.cz,w0,ue,ezr,erz,j,m,y1]
  ·linarith only[ζ,s,t,o,d,u6,v7,u0,h.bi,w0,av,rb,ezr,erz,j,m,u8]
  ·linarith only[ζ,s,t,o,d,u6,v7,u0,h.bi,h.cz,w0,av,rb,ezr,erz,j,m]
  ·rcases h.vCases with l|⟨l,y7,y8,w1,w5,y5⟩
   ·rcases h.fix with u5|⟨u5,y1,w6⟩;obtain u9|u9:=h.byR74 7;linarith only[u6,ez,kwz,j,u9];rcases h.ucJ with ⟨y,v0⟩|⟨y,v0⟩|⟨y,v0,v4,v8⟩|⟨y,v0,v4,v8⟩|⟨y,v0,v4,v8⟩|⟨y,v0,v4,v8⟩|⟨y,v0,v4,v8⟩;exact f0 Yy 0 u5 y;obtain u1|u1:=ubS (ubj a) (by decide) 0;obtain x|x:=step53 r 16;linarith only[ζ,s,t,u3,h.q.hK,h.bi,h.cz,v2,ut,j,m,u8,l,u5,u9,x];linarith only[ζ,s,t,v9,u3,h.bi,h.cz,v2,ut,ay,j,m,u8,l,u5,v0,u1,x];obtain x|x:=step53 w 0;linarith only[ζ,s,t,u3,h.q.hK,h.bi,h.cz,v2,ut,j,m,u8,l,u5,u9,x];linarith only[ζ,s,t,v9,u6,h.b0,h.so,h.cz,v2,ut,ez,j,m,u8,u5,x];linarith only[ζ,s,t,v9,u3,h.bi,h.so,h.cz,v2,ut,j,m,u8,l,u5,v0,v4];linarith only[ζ,s,t,v9,u3,h.b0,h.so,h.cz,ut,j,m,u8,l,u5,v0,v4,v8];linarith only[ζ,s,t,v9,u3,h.bi,h.so,h.cz,v2,ut,j,m,u8,l,u5,v0,v4];linarith only[ζ,s,t,v9,u3,h.b0,h.so,h.cz,ut,j,m,u8,l,u5,v0,v4,v8];linarith only[ζ,s,t,v9,h.b0,h.bi,h.so,h.cz,ut,j,m,u8,l,u5,v0,v4,v8];rcases h.cash67 with u9|⟨u9,u7⟩;exact f0 Yy 1 u5 u9;rcases h.uCases with y|⟨y,v0,v4,v8,y4⟩;obtain u1|u1:=h.byR74 7;linarith only[u6,ez,kwz,j,u1];obtain x|x:=h.byT74 0;exact FQ.f2 Y27 0 u5 y x;linarith only[ζ,s,t,v9,u3,h.bi,h.so,h.cz,v2,j,m,u8,l,y,u1,x];obtain u1|u1:=h.byR74 7;linarith only[u6,ez,kwz,j,u1];obtain x|x:=step53 T 10;linarith only[ζ,s,t,v9,u3,h.bi,h.cz,uk,j,m,u8,l,u7,y,v4,u1,x];linarith only[ζ,s,t,v9,u3,h.bi,h.cz,v2,um,uk,j,m,u8,l,u1,x]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv l
    rcases h.neg hz with u5|⟨u5,y1⟩;linarith only[ζ,s,t,u3,h.bi,h.cz,v2,v5,j,m,u8,l,w1,y5,ve,u5];obtain u9|u9:=h.byR74 8;linarith only[j,l,ve,y1,u9];linarith only[ζ,s,t,d,u3,h.bi,h.cz,v2,v5,j,m,u8,l,y5,u5,u9]
  ·linarith only[ζ,s,t,o,u3,h.bi,v2,ut,uv,uk,ez,kz,kwz,j,m,u8]
  ·linarith only[ζ,s,t,o,u3,h.bi,h.cz,v2,ut,uv,uk,ez,kz,kwz,j,m]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hX
  have t:=h.q.hi
  have x:=h.pay.pos
  have y:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases ucN cost hp with ⟨l,j⟩|⟨l,j,n⟩|⟨l,j,n⟩|⟨l,j⟩;rcases hf with m|m;linarith only[ζ,h.q.hL,s,t,h.q.hv.2,h.bi,h.cz,x,y,h.pay.floor,uv,av,uk,cm,hg,ie,j,m];linarith only[ζ,h.q.hL,s,h.q.he.1,t,h.b0,h.so,h.cz,x,y,un,av,cm,hg,ie,l,j,m];rcases hf with m|m;linarith only[ζ,h.q.hL,s,t,h.bi,h.so,h.cz,x,y,ut,uv,cm,hg,ie,l,n,m];linarith only[ζ,h.q.hL,s,h.q.he.1,t,h.b0,h.so,h.cz,x,y,un,av,cm,hg,ie,j,n,m];linarith only[ζ,s,t,h.bi,h.so,h.cz,x,ut,uv,cm,hg,ie,gr,her,l,j,n];linarith only[ζ,h.q.hL,s,t,h.q.hv.2,h.bi,h.cz,y,h.pay.floor,uv,av,cm,ie,gr,her,hw,l,j]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.hi
  have m:=h.pay.pos
  have n:=h.pay.pole.1
  have s:=h.q.hc
  have u1:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with j|j;linarith only[ζ,s,u1,l,h.b0,h.so,h.cz,m,n,un,av,hg,ie,hs,hL,hX,wax0,wax1,j];linarith only[ζ,s,l,h.bi,h.so,h.cz,m,n,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,j];rcases nu with j|j;linarith only[ζ,s,u1,l,h.b0,h.so,h.cz,m,n,un,av,hg,ie,hs,wax0,wax1,wax2,wax3,j];linarith only[ζ,s,l,h.bi,h.so,h.cz,m,n,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,j];rcases nu with j|j;linarith only[ζ,s,u1,l,h.b0,h.so,h.cz,m,n,un,av,hg,ie,hs,wax0,wax1,wax2,wax3,j];linarith only[ζ,s,l,h.bi,h.so,h.cz,m,n,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,j];linarith only[ζ,s,l,h.q.hr,h.bi,h.cz,m,n,uk,ur,ie,hk,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j;linarith only[ζ,u1,l,h.q.ha,h.b0,h.so,h.cz,m,n,av,ur,cm,ie,hs,lmu,xmu,g0x0,y,j];rcases uca nuq with x|⟨x,u0⟩;linarith only[ζ,l,h.bi,h.so,h.cz,m,n,ut,uv,cm,ie,hk,lmu,xmu,g0x0,y,j,x];rcases h.bucket hg with o|⟨o,d⟩|⟨o,d⟩|⟨o,d⟩;exact f0 Yy 2 g0x0 o;linarith only[ζ,l,h.q.hr,h.bi,h.cz,m,n,uk,ur,ie,hk,rv,xmu,g0x0,y,x,u0,d];linarith only[ζ,l,h.q.hr,h.bi,h.cz,m,n,uk,ur,ie,hk,rv,xmu,y,x,u0,o,d];linarith only[ζ,l,h.bi,h.so,h.cz,m,n,un,uk,ue,cm,ie,hk,xmu,y,x,u0,d]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have s:=h.q.hc
  have t:=h.q.hX
  have x:=h.q.hi
  have o:=h.q.he.1
  have u2:=h.q.hv.1
  have u3:=h.pay.pos
  have u4:=h.q.hL
  have u6:=h.pay.pole.1
  have v1:=h.q.hv.2
  have v2:=h.q.ha
  have v5:=h.q.he.2
  have v6:=high.w2
  have y6:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun ζ=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact FQ.f8 Y29 0 u2 v1 v2 h.b0 h.so hg hw j wax0
   ·exact FQ.f8 Y29 1 u2 v1 v2 h.b0 h.so hg hw j wax0
   ·linarith only[ζ,s,t,u2,h.b0,h.so,h.cz,u3,u6,un,av,hg,ie,hw,j,wax0,wax1,wax2]
   ·linarith only[ζ,s,u4,t,o,x,h.b0,h.so,h.cz,u3,u6,un,av,hg,ie,j,wax0,wax1]
   ·linarith only[ζ,s,o,x,h.b0,h.so,h.cz,u3,u6,un,av,hg,ie,j,wax0,wax1,wax2,wax3]
   ·obtain n|n:=h.byR74 22;obtain l|l:=step53 r 44;exact FQ.f8 Y29 2 u2 v1 v2 h.b0 h.so hg j wax0 l;rcases h.vCases with m|⟨m,v4,y1,v8,y2,v9⟩;linarith only[ζ,s,u4,x,h.b0,h.cz,u3,ut,av,hg,la,j,wax0,wax1,wax2,n,l,m];linarith only[v5,hg,j,wax0,n,v4,v8];rcases h.uCases with l|⟨l,v0,y0,y3,y4⟩;linarith only[ζ,s,u4,o,x,h.bi,h.so,h.cz,u3,u6,ie,g0x0,wax0,wax1,wax2,n,l];obtain m|m:=step53 r 46;exact FQ.f9 Y2a 0 u2 h.b0 h.so hg ie j wax0 n y0 m;linarith only[ζ,s,u4,o,x,h.bi,h.so,h.cz,u3,uv,g0x0,wax0,wax1,wax2,l,v0,m]
   ·rcases h.ubv high with ⟨n,d⟩|⟨n,d,u7,u0⟩|⟨n,d,u7,u0⟩|⟨n,d,u7,u0,y5⟩|⟨n,d,u7,u0,y5⟩;rcases h.cash67 with l|⟨l,v0⟩;exact f0 Yy 1 n l;linarith only[ζ,s,t,o,x,h.bi,h.cz,y6,av,ie,lm,j,v6,g0x0,wax0,wax1,wax2,v0];obtain l|l:=h.byR74 21;obtain m|m:=step53 r 42;exact FQ.f7 Y28 0 u2 v1 v2 hg lm j d m;rcases h.vCases with u1|⟨u1,u8,v7,v3,y8,y9⟩;obtain u9|u9:=step53 p 158;exact FQ.f9 Y2a 1 v5 u2 v1 j g0x0 wax0 d u0 l u9;obtain u5|u5:=step53 k 53;linarith only[ζ,s,t,h.bi,h.cz,ut,j,g0x0,wax0,wax1,wax2,n,u7,l,m,u1,u9,u5];linarith only[ζ,s,t,x,v2,h.bi,h.cz,ut,j,g0x0,wax1,wax2,n,u0,l,m,u1,u5];exact FQ.f7 Y28 1 v5 v1 hg j v6 l u1 u8;rcases h.vCases with m|⟨m,v4,y1,v8,y2,v9⟩;rcases h.ueM high with ⟨u1,u8⟩|u1|⟨u1,u8,v7,v3⟩|⟨u1,u8,v7,v3⟩;exact f0 Yy 0 n u1;linarith only[ζ,s,t,o,x,h.bi,h.cz,ut,j,g0x0,wax0,wax1,wax2,n,u0,l,m,u1];obtain u9|u9:=ubS (ubj a) (by decide) 0;exact FQ.f2 Y27 1 ay u8 u9;obtain u5|u5:=step53 p 189;linarith only[ζ,s,t,h.bi,h.cz,ut,ie,j,g0x0,wax0,wax1,wax2,n,d,l,m,v3,u5];linarith only[ζ,s,t,o,x,h.bi,h.cz,ut,g0x0,wax0,wax1,wax2,n,d,l,m,u8,u5];linarith only[ζ,s,t,x,h.bi,h.cz,ut,j,g0x0,wax0,wax1,wax2,n,d,l,m,v7,v3];linarith only[ζ,s,t,x,h.bi,h.cz,u6,ie,j,g0x0,wax0,wax1,wax2,u0,l,m,v4,v9];rcases h.vCases with l|⟨l,v0,y0,y3,y4,w0⟩;obtain m|m:=step53 k 53;exact FQ.f8 Y29 3 v5 lm j g0x0 wax0 d l m;linarith only[ζ,s,t,x,v2,h.bi,h.cz,ut,j,g0x0,wax0,wax1,wax2,n,u7,u0,l,m];linarith only[v5,x,v6,u7,l,v0];linarith only[ζ,s,t,o,u2,h.bi,h.cz,ut,ie,lm,j,g0x0,wax0,wax1,wax2,n,d,u0];linarith only[ζ,s,t,o,u2,h.bi,h.cz,ut,ie,lm,j,g0x0,wax0,wax1,wax2,n,d,u0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[ζ,s,u4,t,o,x,h.bi,h.cz,y6,ut,av,ie,lm,j,v6,g0x0,wax0,wax1]
    ·linarith only[ζ,s,u4,t,o,x,h.bi,h.cz,y6,ut,av,ie,lm,j,v6,g0x0,wax1,ge8]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,u4,t,o,x,h.b0,h.so,h.cz,u3,u6,un,av,ie,lm,j,g0x0,g0x1,y]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,u4,t,o,x,h.b0,h.so,h.cz,u3,u6,un,av,ie,lm,j,g0x0,g0x1,y]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,u4,t,o,x,h.b0,h.so,h.cz,u3,u6,un,av,ie,lm,j,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay72PriceProofA6463x145tr9

section ProofsLocalPay71PriceProofA6463x183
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
theorem uCgY:Rules53 .a 512 ⟨27843561767,30000003000,-29999997000,6312647538,17390205442,-23702836980,782101259,0,3558134681,5000,908615435,1352544232,-15324306193,30000000100,1241315727,1691468797,352309526⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have s:=h.q.hL
  have x:=h.q.hX
  have y:=h.q.he.1
  have d:=h.q.hv.1
  have u0:=h.q.hr
  have u1:=h.limit
  have u4:=h.pay.pole.1
  have u6:=h.q.hv.2
  have u9:=hz.hw
  have v2:=h.pay.pos
  have v4:=h.q.hi
  have v6:=h.q.he.2
  have y0:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨l,m,u7,y2⟩|⟨l,m,u7,y2,y6⟩|⟨l,m⟩|⟨l,m,u7⟩|⟨l,m⟩|⟨l,m,u7⟩|⟨l,m,u7⟩|⟨l,m⟩
  ·linarith only[ζ,n,v4,h.q.hK,h.b0,h.cz,v2,un,ut,ue,ezr,erz,l,m,u7,y2]
  ·linarith only[ζ,n,v4,h.q.hK,h.b0,v2,un,ut,ue,ezr,erz,l,m,u7,y2,y6]
  ·rcases h.noGPay with u8|⟨u8,y1⟩|u8
   ·linarith only[y,d,u6,h.b0,h.so,az,u9,l,u8]
   ·rcases h.cash67 with t|⟨t,u3⟩;exact f0 Yf 0 u8 t;obtain o|o:=h.byT74 258;linarith only[ζ,n,s,x,y,d,h.q.ha,h.b0,h.cz,y0,ezr,erz,az,l,m,u3,o];linarith only[ζ,n,s,x,y,d,u6,u0,h.q.ha,h.b0,h.cz,y0,ezr,erz,l,m,o]
   ·rcases h.ucJ with ⟨t,u3⟩|⟨t,u3⟩|⟨t,u3,v7,u2⟩|⟨t,u3,v7,u2⟩|⟨t,u3,v7,u2⟩|⟨t,u3,v7,u2⟩|⟨t,u3,v7,u2⟩
    ·rcases h.cash67 with o|⟨o,v0⟩;exact f0 Yf 0 t o;linarith only[ζ,n,s,x,y,d,h.b0,h.cz,av,ez,ezr,erz,az,l,m,u8,v0]
    ·linarith only[ζ,n,s,x,y,u0,h.b0,h.cz,u1,ut,ez,ezr,l,m,u8,t,u3]
    ·rcases h.ucM with o|o|o|o|⟨o,v0⟩|o|o|o;exact f0 Yf 1 t o;exact g0 Y1 0 u3 o;linarith only[ζ,n,s,x,d,h.b0,h.cz,u4,un,ezr,erz,u9,l,m,v7,u2,o];linarith only[ζ,n,s,x,y,d,h.b0,h.cz,u1,y0,ut,ez,erz,l,m,t,o];linarith only[ζ,n,s,x,y,u0,h.b0,h.cz,u1,u4,un,ez,ezr,l,m,o,v0];linarith only[ζ,n,s,x,y,d,u6,u0,h.b0,h.cz,ut,erz,l,m,t,v7,o];linarith only[ζ,n,s,x,y,d,u0,h.b0,h.cz,u1,ut,ez,erz,l,m,t,o];linarith only[ζ,n,s,x,y,d,u6,u0,h.b0,h.cz,u1,ut,erz,l,m,t,o]
    ·rcases h.zero67 with o|o|o|⟨o,v0⟩|o|o|o;exact f0 Yf 1 t o;exact g0 Y1 0 u3 o;rcases h.ucM with j|j|j|j|⟨j,u5⟩|j|j|j;exact f0 Yf 1 t j;exact g0 Y1 0 u3 j;linarith only[ζ,n,s,x,y,u0,h.b0,h.cz,u4,un,ezr,u9,l,m,u2,o,j];linarith only[ζ,n,s,x,y,d,h.b0,h.cz,u1,ut,ez,erz,l,m,t,u2,j];linarith only[ζ,n,s,x,y,d,h.b0,h.cz,u1,u4,un,ez,ezr,l,m,j,u5];linarith only[ζ,n,s,x,y,u0,h.b0,h.cz,u4,un,ez,ezr,u9,l,m,u2,j];linarith only[ζ,n,s,x,y,h.b0,h.cz,u1,u4,ut,ez,ezr,erz,u9,l,m,j];linarith only[ζ,n,s,x,y,h.b0,h.cz,u1,u4,ut,ez,ezr,erz,u9,l,m,j];rcases h.ucM with j|j|j|j|⟨j,u5⟩|j|j|j;exact f0 Yf 1 t j;exact g0 Y1 0 u3 j;linarith only[ζ,n,s,x,y,u0,h.b0,h.cz,ut,ezr,erz,l,m,t,u2,v0,j];linarith only[ζ,n,s,x,y,d,h.b0,h.cz,u1,ut,ez,erz,l,m,t,u2,j];linarith only[ζ,n,s,x,y,d,u0,h.b0,h.cz,u1,ut,ez,erz,l,m,t,u5];linarith only[ζ,n,s,x,y,d,u0,h.b0,h.cz,ut,ez,erz,l,m,t,u2,j];linarith only[ζ,n,s,x,y,d,u0,h.b0,h.cz,u1,ut,ez,erz,l,m,t,j];linarith only[ζ,n,s,x,y,d,u0,h.b0,h.cz,u1,ut,ez,erz,l,m,t,j];linarith only[ζ,n,s,x,y,d,u0,h.b0,h.cz,ut,ez,erz,l,m,t,u2,o];rcases h.ucM with j|j|j|j|⟨j,u5⟩|j|j|j;exact f0 Yf 1 t j;exact g0 Y1 0 u3 j;linarith only[ζ,n,s,x,y,u0,h.b0,h.cz,ut,ezr,erz,l,m,t,u2,o,j];linarith only[ζ,n,s,x,y,d,h.b0,h.cz,u1,ut,ez,erz,l,m,t,u2,j];linarith only[ζ,n,s,x,y,d,u0,h.b0,h.cz,u1,ut,ez,erz,l,m,t,u5];linarith only[ζ,n,s,x,y,d,u0,h.b0,h.cz,ut,ez,erz,l,m,t,u2,j];linarith only[ζ,n,s,x,y,d,u0,h.b0,h.cz,u1,ut,ez,erz,l,m,t,j];linarith only[ζ,n,s,x,y,d,u0,h.b0,h.cz,u1,ut,ez,erz,l,m,t,j];rcases h.ucM with j|j|j|j|⟨j,u5⟩|j|j|j;exact f0 Yf 1 t j;exact g0 Y1 0 u3 j;linarith only[ζ,n,s,x,y,u0,h.b0,h.cz,ut,ezr,erz,l,m,t,u2,o,j];linarith only[ζ,n,s,x,y,h.b0,h.cz,u1,ut,ez,erz,u9,l,m,t,o,j];linarith only[ζ,n,s,x,y,d,u0,h.b0,h.cz,u1,ut,ez,erz,l,m,t,u5];linarith only[ζ,n,s,x,y,d,u0,h.b0,h.cz,ut,ez,erz,l,m,t,u2,j];linarith only[ζ,n,s,x,y,d,u0,h.b0,h.cz,u1,ut,ez,erz,l,m,t,j];linarith only[ζ,n,s,x,y,d,u0,h.b0,h.cz,u1,ut,ez,erz,l,m,t,j]
    ·linarith only[ζ,n,s,x,y,d,u0,h.b0,h.cz,ut,ez,erz,l,m,t,v7,u2]
    ·rcases h.zero67 with o|o|o|⟨o,v0⟩|o|o|o;exact f0 Yf 1 t o;exact g0 Y1 0 u3 o;rcases h.ucM with j|j|j|j|⟨j,u5⟩|j|j|j;exact f0 Yf 1 t j;exact g0 Y1 0 u3 j;linarith only[ζ,n,s,x,y,d,u0,h.b0,h.cz,ut,erz,l,m,t,u2,o,j];linarith only[ζ,n,s,x,y,d,u6,h.b0,h.cz,u1,ut,erz,l,m,t,u2,j];linarith only[ζ,n,s,x,y,d,u0,h.b0,h.cz,u1,ut,ez,erz,l,m,t,u5];linarith only[ζ,n,s,x,y,d,u0,h.b0,h.cz,ut,ez,erz,l,m,t,u2,j];linarith only[ζ,n,s,x,y,d,u0,h.b0,h.cz,u1,ut,ez,erz,l,m,t,j];linarith only[ζ,n,s,x,y,d,u0,h.b0,h.cz,u1,ut,ez,erz,l,m,t,j];rcases h.ucM with j|j|j|j|⟨j,u5⟩|j|j|j;exact f0 Yf 1 t j;exact g0 Y1 0 u3 j;linarith only[ζ,n,s,x,y,u0,h.b0,h.cz,u4,un,ezr,u9,l,m,o,v0,j];linarith only[ζ,n,s,x,y,d,h.b0,h.cz,u1,ut,ez,erz,l,m,t,o,j];linarith only[ζ,n,s,x,y,u6,u0,h.b0,h.cz,u1,u4,un,ezr,l,m,j,u5];linarith only[ζ,n,s,x,y,u6,h.b0,h.cz,u4,ut,ezr,erz,u9,l,m,u2,j];linarith only[ζ,n,s,x,y,u6,h.b0,h.cz,u1,u4,ut,ezr,erz,u9,l,m,j];linarith only[ζ,n,s,x,y,u6,h.b0,h.cz,u1,u4,ut,ezr,erz,u9,l,m,j];linarith only[ζ,n,s,x,y,d,u6,h.b0,h.cz,u4,ut,ezr,erz,l,m,u2,o];rcases h.ucM with j|j|j|j|⟨j,u5⟩|j|j|j;exact f0 Yf 1 t j;exact g0 Y1 0 u3 j;linarith only[ζ,n,s,x,y,u0,h.b0,h.cz,ut,ezr,erz,l,m,t,u2,o,j];linarith only[ζ,n,s,x,y,d,h.b0,h.cz,u1,ut,ez,erz,l,m,t,o,j];linarith only[ζ,n,s,x,y,u6,u0,h.b0,h.cz,u1,u4,un,ezr,l,m,j,u5];linarith only[ζ,n,s,x,y,d,u6,h.b0,h.cz,u4,ut,ezr,erz,l,m,u2,j];linarith only[ζ,n,s,x,y,d,u6,u0,h.b0,h.cz,u1,ut,erz,l,m,t,j];linarith only[ζ,n,s,x,y,d,u6,u0,h.b0,h.cz,u1,ut,erz,l,m,t,j];rcases h.ucM with j|j|j|j|⟨j,u5⟩|j|j|j;exact f0 Yf 1 t j;exact g0 Y1 0 u3 j;linarith only[ζ,n,s,x,y,u0,h.b0,h.cz,ut,ezr,erz,l,m,t,u2,o,j];linarith only[ζ,n,s,x,y,d,h.b0,h.cz,u1,ut,ez,erz,l,m,t,o,j];linarith only[ζ,n,s,x,y,u6,u0,h.b0,h.cz,u1,u4,un,ezr,l,m,j,u5];linarith only[ζ,n,s,x,y,d,u6,u0,h.b0,h.cz,ut,erz,l,m,t,u2,j];linarith only[ζ,n,s,x,y,d,u6,u0,h.b0,h.cz,u1,ut,erz,l,m,t,j];linarith only[ζ,n,s,x,y,d,u6,u0,h.b0,h.cz,u1,ut,erz,l,m,t,j]
    ·rcases h.zero67 with o|o|o|⟨o,v0⟩|o|o|o;exact f0 Yf 1 t o;exact g0 Y1 0 u3 o;rcases h.ucM with j|j|j|j|⟨j,u5⟩|j|j|j;exact f0 Yf 1 t j;exact g0 Y1 0 u3 j;linarith only[ζ,n,s,x,y,d,u0,h.b0,h.cz,ut,erz,l,m,t,u2,o,j];linarith only[ζ,n,s,x,y,d,h.b0,h.cz,u1,ut,ez,erz,l,m,t,u2,j];linarith only[ζ,n,s,x,y,d,u0,h.b0,h.cz,u1,ut,ez,erz,l,m,t,u5];linarith only[ζ,n,s,x,y,d,u0,h.b0,h.cz,ut,ez,erz,l,m,t,u2,j];linarith only[ζ,n,s,x,y,d,u0,h.b0,h.cz,u1,ut,ez,erz,l,m,t,j];linarith only[ζ,n,s,x,y,d,u0,h.b0,h.cz,u1,ut,ez,erz,l,m,t,j];rcases h.ucM with j|j|j|j|⟨j,u5⟩|j|j|j;exact f0 Yf 1 t j;exact g0 Y1 0 u3 j;linarith only[ζ,n,s,x,y,u0,h.b0,h.cz,u4,un,ezr,u9,l,m,u2,v0,j];linarith only[ζ,n,s,x,y,d,h.b0,h.cz,u1,ut,ez,erz,l,m,t,o,j];linarith only[ζ,n,s,x,y,u6,u0,h.b0,h.cz,u1,u4,un,ezr,l,m,j,u5];linarith only[ζ,n,s,x,y,u6,h.b0,h.cz,u4,ut,ezr,erz,u9,l,m,u2,j];linarith only[ζ,n,s,x,y,u6,h.b0,h.cz,u1,u4,ut,ezr,erz,u9,l,m,j];linarith only[ζ,n,s,x,y,d,u6,u0,h.b0,h.cz,u1,ut,erz,l,m,t,j];linarith only[ζ,n,s,x,y,d,u0,h.b0,h.cz,ut,ez,erz,l,m,t,u2,o];rcases h.ucM with j|j|j|j|⟨j,u5⟩|j|j|j;exact f0 Yf 1 t j;exact g0 Y1 0 u3 j;linarith only[ζ,n,s,x,y,u0,h.b0,h.cz,ut,ezr,erz,l,m,t,u2,o,j];linarith only[ζ,n,s,x,y,d,h.b0,h.cz,u1,ut,ez,erz,l,m,t,o,j];linarith only[ζ,n,s,x,y,u6,u0,h.b0,h.cz,u1,u4,un,ezr,l,m,j,u5];linarith only[ζ,n,s,x,y,d,h.b0,h.cz,u4,ut,ez,ezr,erz,l,m,u2,j];linarith only[ζ,n,s,x,y,d,h.b0,h.cz,u1,u4,ut,ez,ezr,erz,l,m,j];linarith only[ζ,n,s,x,y,d,h.b0,h.cz,u1,u4,ut,ez,ezr,erz,l,m,j];rcases h.ucM with j|j|j|j|⟨j,u5⟩|j|j|j;exact f0 Yf 1 t j;exact g0 Y1 0 u3 j;linarith only[ζ,n,s,x,y,u0,h.b0,h.cz,ut,ezr,erz,l,m,t,u2,o,j];linarith only[ζ,n,s,x,y,d,h.b0,h.cz,u1,ut,ez,erz,l,m,t,o,j];linarith only[ζ,n,s,x,y,d,u6,u0,h.b0,h.cz,u1,ut,erz,l,m,t,u5];linarith only[ζ,n,s,x,y,d,h.b0,h.cz,u4,ut,ez,ezr,erz,l,m,u2,j];linarith only[ζ,n,s,x,y,d,h.b0,h.cz,u1,u4,ut,ez,ezr,erz,l,m,j];linarith only[ζ,n,s,x,y,d,u0,h.b0,h.cz,u1,ut,ez,erz,l,m,t,j]
  ·linarith only[ζ,n,s,x,y,d,u6,u0,h.q.ha,h.b0,y0,rb,ezr,erz,l,m,u7]
  ·linarith only[ζ,n,s,x,y,d,u6,u0,h.q.ha,h.b0,h.cz,y0,rb,ezr,erz,l,m]
  ·rcases h.fix with u8|⟨u8,y1,w0⟩
   ·obtain t|t:=h.byR74 63
    ·linarith only[d,ez,kwz,l,t]
    ·rcases h.neg hz with o|⟨o,v0⟩
     ·rcases h.vCases with j|⟨j,u5,y7,y5,y8,y3⟩
      ·rcases h.ucJ with ⟨v3,v1⟩|⟨v3,v1⟩|⟨v3,v1,v5,v8⟩|⟨v3,v1,v5,v8⟩|⟨v3,v1,v5,v8⟩|⟨v3,v1,v5,v8⟩|⟨v3,v1,v5,v8⟩;exact f0 Yf 1 u8 v3;obtain v9|v9:=ubS (ubj a) (by decide) 0;linarith only[ζ,n,s,v4,h.b0,h.so,h.cz,v2,ut,ay,l,m,u7,u8,t,j,v1,v9];obtain y4|y4:=step53 w 0;linarith only[ζ,n,s,y,v4,h.b0,h.cz,v2,ut,l,m,u7,u8,t,j,y4];linarith only[ζ,n,s,v6,d,h.b0,h.so,h.cz,v2,ut,ez,l,m,u7,u8,y4];linarith only[ζ,n,s,v6,d,h.b0,h.so,h.cz,y0,ut,ez,l,m,u7,u8,v1,v5];linarith only[ζ,n,s,v6,h.b0,h.so,h.cz,ut,ez,l,m,u7,u8,j,v1,v5,v8];linarith only[ζ,n,s,v6,d,h.b0,h.so,h.cz,y0,ut,ez,l,m,u7,u8,v1,v5];linarith only[ζ,n,s,v6,h.b0,h.so,h.cz,ut,ez,l,m,u7,u8,j,v1,v5,v8];linarith only[ζ,n,s,v6,d,h.b0,h.so,h.cz,ut,ez,l,m,u7,u8,v1,v5,v8]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
       linarith only[ζ,n,s,v4,h.b0,h.cz,v2,u4,l,m,u7,o,j,y5,y3,ve]
     ·rcases h.vCases with j|⟨j,u5,y7,y5,y8,y3⟩
      ·linarith only[ζ,n,s,v4,h.b0,h.cz,v2,ut,kwz,l,m,u7,u8,t,o,j]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
       linarith only[ζ,n,s,v4,h.b0,h.cz,v2,u4,kz,l,m,u7,v0,j,y3,ve]
   ·rcases h.cash67 with t|⟨t,u3⟩;exact f0 Yf 0 u8 t;rcases h.uCases with o|⟨o,v0,y9,w1,w2⟩;obtain j|j:=h.byR74 63;linarith only[d,ez,kwz,l,j];linarith only[ζ,n,s,v6,v4,h.b0,h.so,h.cz,v2,l,m,u7,u8,y1,o,j];obtain j|j:=h.byR74 63;linarith only[d,ez,kwz,l,j];obtain v3|v3:=step53 T 10;linarith only[ζ,n,s,v6,v4,h.b0,h.cz,v2,uk,l,m,u7,y1,u3,o,y9,v3];obtain v9|v9:=h.byT74 2;linarith only[um,v3,v9];linarith only[ζ,n,s,v6,v4,h.b0,h.cz,v2,um,uk,l,m,u7,y1,j,v9]
  ·linarith only[ζ,n,s,x,v6,v4,h.b0,v2,ut,uv,uk,ez,kwz,l,m,u7]
  ·linarith only[ζ,n,s,x,v6,v4,h.b0,h.cz,v2,ut,uv,uk,ez,kwz,l,m]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hX
  have t:=h.q.he.2
  have x:=h.q.hi
  have y:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  refine LB fun ζ=>?_
  rcases ucN cost hp with ⟨l,j⟩|⟨l,j,n⟩|⟨l,j,n⟩|⟨l,j⟩;rcases hf with m|m;linarith only[ζ,h.q.hL,s,t,x,h.b0,h.cz,y,h.pay.floor,ut,uv,av,uk,cm,hg,ie,j,m];linarith only[ζ,h.q.hL,s,t,x,h.q.ha,h.b0,h.so,h.cz,y,h.pay.pole.1,un,av,cm,hg,l,j,m];rcases hf with m|m;linarith only[ζ,h.q.hL,s,t,x,h.b0,h.so,h.cz,y,ut,uv,cm,hg,ie,l,n,m];linarith only[ζ,h.q.hL,s,t,x,h.q.ha,h.b0,h.so,h.cz,y,h.pay.pole.1,un,av,cm,hg,j,n,m];linarith only[ζ,s,t,x,h.b0,h.so,h.cz,y,ut,uv,cm,ie,gr,her,l,j,n];linarith only[ζ,h.q.hL,s,t,x,h.b0,h.cz,h.pay.floor,ut,uv,av,cm,ie,gr,her,hw,l,j]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.he.2
  have n:=h.pay.pos
  have s:=h.q.hi
  have x:=h.pay.pole.1
  have u0:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with j|j;linarith only[ζ,u0,m,s,h.q.ha,h.b0,h.so,h.cz,n,x,un,av,hg,hs,hL,hX,wax0,wax1,j];linarith only[ζ,u0,m,s,h.b0,h.so,h.cz,n,x,uv,hg,ie,hk,hL,hX,wax0,wax1,j]
   ·rcases nu with j|j;linarith only[ζ,u0,m,s,h.q.ha,h.b0,h.so,h.cz,n,x,un,av,hg,hs,wax0,wax1,wax2,wax3,j];linarith only[ζ,u0,m,s,h.b0,h.so,h.cz,n,x,uv,hg,ie,hk,wax0,wax1,wax2,wax3,j]
   ·rcases nu with j|j;linarith only[ζ,u0,m,s,h.q.ha,h.b0,h.so,h.cz,n,x,un,av,hg,hs,wax0,wax1,wax2,wax3,j];linarith only[ζ,u0,m,s,h.b0,h.so,h.cz,n,x,uv,hg,ie,hk,wax0,wax1,wax2,wax3,j]
   ·rcases h.vCases with j|⟨j,u8,u9,v0,v1,u5⟩
    ·obtain l|l:=step53 w 0;linarith only[ζ,u0,s,h.b0,h.cz,n,x,un,uk,ue,hk,g0x0,wax0,wax1,wax2,j,l];rcases h.uCases with o|⟨o,d,v2,v3,v4⟩;linarith only[ζ,u0,m,h.q.hv.1,h.b0,h.so,h.cz,n,x,re,hs,g0x0,wax0,wax1,wax2,l,o];linarith only[ζ,u0,m,s,h.b0,h.cz,n,uk,ur,g0x0,wax0,wax1,wax2,j,l,o,d]
    ·have vr:=hv j
     obtain l|l:=h.byR74 0;linarith only[m,vr,l];linarith only[ζ,u0,m,s,h.b0,h.so,h.cz,n,x,hk,g0x0,wax0,wax1,wax2,j,u5,l]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j
   ·linarith only[ζ,m,s,h.q.ha,h.b0,h.so,h.cz,n,x,un,av,cm,hk,hX,lmu,xmu,g0x0,y,j]
   ·rcases uca nuq with l|⟨l,u2⟩
    ·linarith only[ζ,m,s,h.b0,h.so,h.cz,n,x,uv,cm,ie,hk,lmu,xmu,g0x0,y,j,l]
    ·rcases h.bucket hg with o|⟨o,d⟩|⟨o,d⟩|⟨o,d⟩
     ·exact f0 Yf 2 g0x0 o
     ·linarith only[ζ,m,s,h.b0,h.so,h.cz,n,ut,uv,ue,hk,rv,xmu,g0x0,y,l,u2,d]
     ·rcases h.vCases with u3|⟨u3,v5,v6,v7,v8,u6⟩
      ·obtain u1|u1:=step53 w 0;linarith only[ζ,s,h.b0,h.cz,n,x,un,uk,ue,hk,xmu,y,l,u2,o,d,u3,u1];rcases h.uCases with u4|⟨u4,u7,v9,y0,y1⟩;linarith only[ζ,m,h.q.hv.1,h.b0,h.so,h.cz,n,x,re,hs,xmu,y,l,u2,o,d,u1,u4];linarith only[ζ,m,s,h.b0,h.cz,n,uk,ur,xmu,y,l,u2,o,d,u3,u1,u4,u7]
      ·have vr:=hv u3
       obtain u1|u1:=h.byR74 0;linarith only[m,vr,u1];linarith only[ζ,m,s,h.b0,h.so,h.cz,n,x,hk,xmu,y,l,u2,o,d,u3,u6,u1]
     ·linarith only[ζ,m,s,h.b0,h.so,h.cz,n,ut,uv,ue,cm,hk,rv,xmu,y,l,u2,d]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=high.eq
  have m:=h.q.he.2
  have n:=h.q.hc
  have s:=h.q.hX
  have d:=h.q.hv.1
  have u1:=h.pay.pos
  have u2:=h.q.hL
  have u3:=h.q.hi
  have u6:=high.w2
  have u7:=h.pay.pole.1
  have u8:=h.q.hv.2
  have u9:=h.q.ha
  have v5:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun ζ=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[d,u8,u9,h.b0,h.so,hg,hw,l,wax0]
   ·linarith only[d,u8,u9,h.b0,h.so,hg,hw,l,wax0]
   ·linarith only[ζ,n,s,m,d,h.b0,h.cz,u1,u7,ut,av,hg,la,hw,l,wax0,wax1,wax2]
   ·obtain j|j:=h.byR74 230;linarith only[ζ,n,u2,s,m,u3,h.b0,h.cz,u1,u7,un,av,hg,la,l,wax0,wax1,j];linarith only[ζ,n,u2,s,m,u3,h.b0,h.so,h.cz,u1,ut,uv,ie,g0x0,wax0,wax1,j]
   ·linarith only[ζ,n,m,u3,h.b0,h.cz,u1,u7,un,av,hg,ie,la,l,wax0,wax1,wax2,wax3]
   ·obtain j|j:=h.byR74 179;rcases h.vCases with x|⟨x,v0,v6,v1,v7,v8⟩;obtain o|o:=step53 r 358;obtain t|t:=h.byR74 178;linarith only[m,d,u8,u9,h.b0,h.so,hg,l,wax0,t];linarith only[d,u9,h.b0,h.so,hg,ie,l,wax0,o,t];rcases h.uCases with t|⟨t,y3,v9,y4,y5⟩;linarith only[ζ,n,u2,m,u3,h.b0,h.so,h.cz,u1,u7,g0x0,wax0,wax1,wax2,x,o,t];linarith only[m,d,u8,h.b0,h.so,hg,l,wax0,j,v9];linarith only[m,hg,l,wax0,j,v0,v1];linarith only[ζ,n,u2,m,u3,h.b0,h.so,h.cz,u1,ut,uv,ie,g0x0,wax0,wax1,wax2,j]
   ·rcases h.ubv high with ⟨j,u4⟩|⟨j,u4,u5,u0⟩|⟨j,u4,u5,u0⟩|⟨j,u4,u5,u0,y0⟩|⟨j,u4,u5,u0,y0⟩;rcases h.cash67 with x|⟨x,v0⟩;exact f0 Yf 0 j x;rcases h.vCases with o|⟨o,v2,y1,y2,v3,v4⟩;obtain t|t:=h.byT74 174;linarith only[ζ,n,s,m,u9,h.b0,h.cz,v5,av,lm,l,g0x0,wax0,wax1,wax2,v0,o,t];linarith only[ζ,n,s,m,d,u8,h.b0,h.cz,v5,av,lm,l,u6,g0x0,wax0,wax1,wax2,t];exact f0 Yf 0 j v3;obtain x|x:=step53 p 1653;linarith only[ζ,n,s,m,d,h.b0,h.cz,ut,ie,l,g0x0,wax0,wax1,wax2,j,u5,u0,x];rcases h.vCases with o|⟨o,v2,y1,y2,v3,v4⟩;obtain t|t:=step53 k 426;linarith only[ζ,n,s,u9,h.b0,h.cz,ut,lm,u6,g0x0,wax0,wax1,wax2,j,u5,x,o,t];linarith only[ζ,n,s,m,u9,h.b0,h.cz,ut,l,g0x0,wax0,wax1,wax2,j,u5,u0,o,t];linarith only[ζ,n,s,m,u8,h.b0,h.cz,u7,l,u6,g0x0,wax0,wax1,wax2,u0,o,v2,v4];rcases h.vCases with x|⟨x,v0,v6,v1,v7,v8⟩;linarith only[ζ,n,s,m,h.b0,h.cz,ut,lm,l,high.w5,g0x0,wax0,wax1,wax2,j,u4,u0,x];linarith only[m,u3,u6,u5,x,v0];linarith only[ζ,n,s,d,u8,h.b0,h.cz,ut,ie,lm,l,g0x0,wax0,wax1,wax2,j,u4,u0];linarith only[ζ,n,s,m,d,h.b0,h.cz,ut,ie,lm,l,g0x0,wax0,wax1,wax2,j,u4,u0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[ζ,n,u2,s,m,d,h.b0,h.cz,v5,ut,av,ie,lm,l,u6,g0x0,wax0,wax1]
    ·linarith only[ζ,n,u2,s,m,d,h.b0,h.cz,v5,ut,av,ie,lm,l,u6,g0x0,wax1,ge8]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,u2,s,m,u3,h.b0,h.cz,u1,u7,un,av,lm,la,l,u6,g0x0,g0x1,y]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,u2,s,m,u3,h.b0,h.cz,u1,u7,un,av,lm,la,l,u6,g0x0,g0x1,y]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,u2,s,m,u3,h.b0,h.cz,u1,u7,un,av,lm,la,l,u6,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay71PriceProofA6463x183
