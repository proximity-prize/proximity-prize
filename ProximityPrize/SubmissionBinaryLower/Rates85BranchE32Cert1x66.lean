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
open ProximityPrize.SubmissionBinaryLower.FQ renaming f6 → q1
open ProximityPrize.SubmissionBinaryLower.LPR
section ProofsLocalPay72PriceProofF6463x81tr1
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
theorem uCg4:Rules53 .f 64 ⟨28091377886,26704594742,-30444914684,6402957724,18452356975,-24855314299,-2235014276,0,4885921767,40000000120,548192364,994008374,-12788673296,10,887551958,285720709,279376785⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have n:=h.q.hL
  have s:=h.q.hX
  have y:=h.q.hr
  have d:=h.limit
  have u0:=h.q.he.1
  have u1:=h.q.hv.1
  have u2:=h.q.hi
  have u3:=h.q.hv.2
  have v1:=h.pay.pos
  have v2:=h.q.he.2
  have v3:=h.pay.pole.1
  have v5:=hz.hw
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -64 ∨ 0≤4*(k-r+w):=by omega
  refine LB fun ζ=>?_
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[ζ,m,u2,h.q.hs,h.bi,h.cz,v1,v3,un,ue,ezr,erz,t0,l0,x0,y0]
  ·rcases h.fix with l|⟨l,v6,y7⟩
   ·rcases h.noGPay with u8|⟨u8,v9⟩|u8
    ·linarith only[ζ,m,n,s,u0,u1,u3,h.bi,h.cz,v1,ut,erz,az,t0,y0,l,u8]
    ·exact g0 Yy 0 l u8
    ·rcases h.ucJ with ⟨u5,u4⟩|⟨u5,u4⟩|⟨u5,u4,u9,u6⟩|⟨u5,u4,u9,u6⟩|⟨u5,u4,u9,u6⟩|⟨u5,u4,u9,u6⟩|⟨u5,u4,u9,u6⟩
     ·exact g0 Yy 0 l u5
     ·linarith only[ζ,m,n,s,v2,u2,h.bi,h.cz,d,v3,un,ez,ezr,t0,y0,u8,u4]
     ·rcases h.ucM with x|x|x|x|⟨x,y1⟩|x|x|x;exact g0 Yy 0 l x;exact p0 Y1 0 u4 x;linarith only[ζ,m,n,s,u2,u1,h.bi,h.cz,v3,un,ezr,erz,v5,t0,y0,u6,x];linarith only[ζ,m,n,s,u0,u1,u3,y,h.bi,h.cz,d,ut,erz,t0,y0,l,x];linarith only[ζ,m,n,s,u1,y,h.bi,h.cz,d,ut,ezr,erz,t0,y0,l,x,y1];linarith only[ζ,m,n,s,u0,u1,u3,y,h.bi,h.cz,ut,erz,t0,y0,l,u9,x];linarith only[ζ,m,n,s,u1,u3,y,h.bi,h.cz,d,ut,ezr,erz,t0,y0,l,x];linarith only[ζ,m,n,s,u0,u1,u3,y,h.bi,h.cz,d,ut,erz,t0,y0,l,x]
     ·rcases h.zero66 with x|x|x|x;exact g0 Yy 0 l x;exact p0 Y1 0 u4 x;rcases h.zero67 with j|j|j|⟨j,v0⟩|j|j|j;exact g0 Yy 0 l j;exact p0 Y1 0 u4 j;rcases h.ucM with t|t|t|t|⟨t,u7⟩|t|t|t;exact g0 Yy 0 l t;exact p0 Y1 0 u4 t;linarith only[ζ,m,n,s,u0,u2,y,h.bi,h.cz,ut,erz,v5,t0,y0,l,j,t];linarith only[ζ,m,n,s,u0,u3,y,h.bi,h.cz,d,ut,erz,v5,t0,y0,l,t];linarith only[ζ,m,n,s,y,h.bi,h.cz,d,ut,ezr,erz,t0,y0,l,x,t,u7];linarith only[ζ,m,n,s,u0,y,h.bi,h.cz,ut,ezr,erz,t0,y0,l,u9,u6,t];linarith only[ζ,m,n,s,u3,y,h.bi,h.cz,d,ut,ezr,erz,t0,y0,l,x,t];linarith only[ζ,m,n,s,u0,u1,u3,y,h.bi,h.cz,d,ut,erz,t0,y0,l,t];rcases h.ucM with t|t|t|t|⟨t,u7⟩|t|t|t;exact g0 Yy 0 l t;exact p0 Y1 0 u4 t;linarith only[ζ,m,n,s,u2,y,h.bi,h.cz,ut,ezr,erz,t0,y0,l,x,v0,t];linarith only[ζ,m,n,s,u0,u3,y,h.bi,h.cz,d,ut,erz,v5,t0,y0,l,t];linarith only[ζ,m,n,s,u3,y,h.bi,h.cz,d,ut,ezr,erz,t0,y0,l,x,u7];linarith only[ζ,m,n,s,u0,y,h.bi,h.cz,ut,ezr,erz,t0,y0,l,u9,u6,t];linarith only[ζ,m,n,s,u3,y,h.bi,h.cz,d,ut,ezr,erz,t0,y0,l,x,t];linarith only[ζ,m,n,s,u3,y,h.bi,h.cz,d,ut,erz,v5,t0,y0,l,x,t];linarith only[ζ,m,n,s,u2,y,h.bi,h.cz,ut,av,erz,t0,y0,l,u6,x,j];rcases h.ucM with t|t|t|t|⟨t,u7⟩|t|t|t;exact g0 Yy 0 l t;exact p0 Y1 0 u4 t;linarith only[ζ,m,n,s,u2,y,h.bi,h.cz,ut,ezr,erz,t0,y0,l,x,j,t];linarith only[ζ,m,n,s,u0,u3,y,h.bi,h.cz,d,ut,erz,v5,t0,y0,l,t];linarith only[ζ,m,n,s,u3,y,h.bi,h.cz,d,ut,ezr,erz,t0,y0,l,x,u7];linarith only[ζ,m,n,s,u0,y,h.bi,h.cz,ut,ezr,erz,t0,y0,l,u9,u6,t];linarith only[ζ,m,n,s,u3,y,h.bi,h.cz,d,ut,ezr,erz,t0,y0,l,x,t];linarith only[ζ,m,n,s,u3,y,h.bi,h.cz,d,ut,erz,v5,t0,y0,l,x,t];linarith only[ζ,m,n,s,u0,u1,u3,y,h.bi,h.cz,d,ut,erz,t0,y0,l,j];rcases h.zero67 with j|j|j|⟨j,v0⟩|j|j|j;exact g0 Yy 0 l j;exact p0 Y1 0 u4 j;linarith only[ζ,m,n,s,u0,u2,u1,y,h.bi,h.cz,ut,erz,t0,y0,l,x,j];linarith only[ζ,m,n,s,u2,u1,y,h.bi,h.cz,ut,ezr,erz,t0,y0,l,x,v0];linarith only[ζ,m,n,s,y,h.q.ha,h.bi,h.cz,ut,ezr,erz,t0,y0,l,u9,u6,j];linarith only[ζ,m,n,s,y,h.bi,h.cz,re,ut,ue,ezr,erz,t0,y0,l,x,j];linarith only[ζ,m,n,s,y,h.bi,h.cz,re,ut,ezr,erz,t0,y0,l,u9,x,j]
     ·linarith only[ζ,m,n,s,u1,y,h.bi,h.cz,re,ut,ez,erz,t0,y0,l,u9,u6]
     ·rcases h.neg hz with x|⟨x,y1⟩
      ·rcases h.vCases with j|⟨j,v0,y5,y4,y6,y2⟩
       ·rcases h.zero67 with t|t|t|⟨t,u7⟩|t|t|t;exact g0 Yy 0 l t;exact p0 Y1 0 u4 t;rcases h.ucM with o|o|o|o|⟨o,y3⟩|o|o|o;exact g0 Yy 0 l o;exact p0 Y1 0 u4 o;linarith only[ζ,m,n,s,u0,u2,u1,y,h.bi,h.cz,ut,erz,t0,y0,l,t,o];linarith only[ζ,m,n,s,u0,u1,u3,y,h.bi,h.cz,d,ut,erz,t0,y0,l,o];linarith only[ζ,m,n,s,u3,y,h.bi,h.cz,d,re,ut,erz,t0,y0,l,j,y3];linarith only[ζ,m,n,s,u0,u1,u3,y,h.bi,h.cz,ut,erz,t0,y0,l,u6,o];linarith only[ζ,m,n,s,u0,u3,h.bi,h.cz,d,re,ut,erz,t0,y0,l,j,o];linarith only[ζ,m,n,s,h.bi,h.cz,d,re,ut,ez,erz,v5,t0,y0,l,j,o];rcases h.ucM with o|o|o|o|⟨o,y3⟩|o|o|o;exact g0 Yy 0 l o;exact p0 Y1 0 u4 o;linarith only[ζ,m,n,s,y,h.bi,h.cz,re,ut,ue,erz,t0,y0,l,j,u7,o];linarith only[ζ,m,n,s,u0,u1,u3,y,h.bi,h.cz,d,ut,erz,t0,y0,l,o];linarith only[ζ,m,n,s,y,h.bi,h.cz,d,re,ut,ez,erz,t0,y0,l,j,y3];linarith only[ζ,m,n,s,u0,u1,u3,y,h.bi,h.cz,ut,erz,t0,y0,l,u6,o];linarith only[ζ,m,n,s,u3,y,h.bi,h.cz,d,ut,ez,erz,t0,y0,l,j,o];linarith only[ζ,m,n,s,u0,u1,u3,y,h.bi,h.cz,d,ut,erz,t0,y0,l,o];linarith only[ζ,m,n,s,u0,u1,u3,y,h.bi,h.cz,ut,erz,t0,y0,l,u6,t];rcases h.ucM with o|o|o|o|⟨o,y3⟩|o|o|o;exact g0 Yy 0 l o;exact p0 Y1 0 u4 o;linarith only[ζ,m,n,s,y,h.bi,h.cz,re,ut,erz,t0,y0,l,x,j,t,o];linarith only[ζ,m,n,s,u0,u1,u3,h.bi,h.cz,d,re,ut,erz,t0,y0,l,o];linarith only[ζ,m,n,s,y,h.bi,h.cz,d,re,ut,ez,erz,t0,y0,l,j,y3];linarith only[ζ,m,n,s,u0,u1,u3,y,h.bi,h.cz,ut,erz,t0,y0,l,u6,o];linarith only[ζ,m,n,s,u3,y,h.bi,h.cz,d,ut,ez,erz,t0,y0,l,j,o];linarith only[ζ,m,n,s,u0,u1,u3,y,h.bi,h.cz,d,ut,erz,t0,y0,l,o];linarith only[ζ,m,n,s,y,h.bi,h.cz,d,ut,ez,erz,v5,t0,y0,l,j,t]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
        linarith only[ζ,m,n,s,u2,h.bi,h.cz,v3,t0,y0,u6,x,j,v0,y2,ve,vr]
      ·rcases h.zero67 with j|j|j|⟨j,v0⟩|j|j|j;exact g0 Yy 0 l j;exact p0 Y1 0 u4 j;linarith only[ζ,m,n,s,u0,u2,y,h.bi,h.cz,d,v3,un,ezr,t0,y0,x,j];linarith only[ζ,m,n,s,u2,y,h.bi,h.cz,d,v3,un,ue,ezr,t0,y0,x,v0];linarith only[ζ,m,n,s,u0,u2,y,h.q.ha,h.bi,h.cz,v3,un,ezr,t0,y0,x,j];linarith only[ζ,m,n,s,u0,u2,h.bi,h.cz,d,v3,un,ue,ezr,t0,y0,x,j];linarith only[ζ,m,n,s,u2,y,h.bi,h.cz,d,v3,un,ue,ezr,t0,y0,x,j]
     ·rcases h.zero67 with x|x|x|⟨x,y1⟩|x|x|x;exact g0 Yy 0 l x;exact p0 Y1 0 u4 x;rcases h.ucM with j|j|j|j|⟨j,v0⟩|j|j|j;exact g0 Yy 0 l j;exact p0 Y1 0 u4 j;linarith only[ζ,m,n,s,u0,u2,u1,y,h.bi,h.cz,ut,erz,t0,y0,l,x,j];linarith only[ζ,m,n,s,u0,u1,y,h.bi,h.cz,d,ut,ez,erz,t0,y0,l,j];linarith only[ζ,m,n,s,u1,y,h.bi,h.cz,d,ut,ezr,erz,t0,y0,l,j,v0];linarith only[ζ,m,n,s,u0,h.bi,h.cz,v3,un,ez,ezr,erz,v5,t0,y0,u6,j];linarith only[ζ,m,n,s,u0,y,h.bi,h.cz,d,ut,ez,ezr,erz,t0,y0,l,j];linarith only[ζ,m,n,s,u0,h.bi,h.cz,d,v3,un,ez,ezr,erz,v5,t0,y0,j];rcases h.ucM with j|j|j|j|⟨j,v0⟩|j|j|j;exact g0 Yy 0 l j;exact p0 Y1 0 u4 j;linarith only[ζ,m,n,s,u2,u1,y,h.bi,h.cz,ut,ezr,erz,t0,y0,l,y1,j];linarith only[ζ,m,n,s,u0,u3,y,h.bi,h.cz,d,ut,erz,v5,t0,y0,l,j];linarith only[ζ,m,n,s,u1,y,h.bi,h.cz,d,ut,ez,ezr,erz,t0,y0,l,v0];linarith only[ζ,m,n,s,u0,u1,u3,y,h.bi,h.cz,ut,erz,t0,y0,l,u6,j];linarith only[ζ,m,n,s,u0,y,h.bi,h.cz,d,ut,ez,ezr,erz,t0,y0,l,j];linarith only[ζ,m,n,s,u0,u1,y,h.bi,h.cz,d,ut,ez,erz,t0,y0,l,j];linarith only[ζ,m,n,s,u0,u1,u3,y,h.bi,h.cz,ut,erz,t0,y0,l,u6,x];rcases h.ucM with j|j|j|j|⟨j,v0⟩|j|j|j;exact g0 Yy 0 l j;exact p0 Y1 0 u4 j;linarith only[ζ,m,n,s,u2,u1,y,h.bi,h.cz,ut,ezr,erz,t0,y0,l,x,j];linarith only[ζ,m,n,s,u0,u1,y,h.bi,h.cz,d,ut,ez,erz,t0,y0,l,j];linarith only[ζ,m,n,s,y,h.bi,h.cz,d,re,ut,ez,ezr,erz,t0,y0,l,v0];linarith only[ζ,m,n,s,u0,u1,u3,y,h.bi,h.cz,ut,erz,t0,y0,l,u6,j];linarith only[ζ,m,n,s,u1,u3,y,h.bi,h.cz,d,ut,ezr,erz,t0,y0,l,j];linarith only[ζ,m,n,s,u0,u1,u3,y,h.bi,h.cz,d,ut,erz,t0,y0,l,j];linarith only[ζ,m,n,s,u0,u1,u3,y,h.bi,h.cz,d,ut,erz,t0,y0,l,x]
   ·rcases h.cash67 with u8|⟨u8,v9⟩;exact g0 Yy 1 l u8;linarith only[ζ,m,n,s,u0,u1,y,h.bi,h.cz,h.pay.floor,ur,ezr,erz,az,t0,y0,v9]
  ·have tf:4*(k-r+w)≤ -64:=by clear ζ;omega
   rcases h.fix with l|⟨l,v6,y7⟩
   ·obtain u8|u8:=h.byR74 7
    ·linarith only[u1,ez,kwz,tf,u8]
    ·obtain u5|u5:=ubV hb0 (by decide) (-2)
     ·linarith only[ζ,m,n,s,v2,u2,h.bi,h.cz,v1,ut,ez,kz,kwz,y0,l,u5]
     ·rcases h.neg hz with x|⟨x,y1⟩
      ·rcases h.vCases with j|⟨j,v0,y5,y4,y6,y2⟩
       ·rcases h.ucJ with ⟨t,u7⟩|⟨t,u7⟩|⟨t,u7,v7,v8⟩|⟨t,u7,v7,v8⟩|⟨t,u7,v7,v8⟩|⟨t,u7,v7,v8⟩|⟨t,u7,v7,v8⟩;exact g0 Yy 0 l t;obtain o|o:=ubS (ubj a) (by decide) 0;linarith only[ζ,m,n,s,u2,h.b0,h.so,h.cz,v1,ut,ay,y0,l,u8,u5,j,u7,o];obtain v4|v4:=step53 w 0;linarith only[ζ,m,n,s,u0,u2,h.bi,h.cz,v1,ut,y0,l,u8,u5,j,v4];linarith only[ζ,m,n,s,v2,u1,h.b0,h.so,h.cz,v1,ut,ez,tf,y0,l,v4];linarith only[ζ,m,n,s,v2,u2,h.b0,h.so,h.cz,v1,ut,tf,y0,l,j,u7,v7];linarith only[ζ,m,n,s,v2,u2,h.b0,h.so,h.cz,ut,tf,y0,l,j,u7,v7,v8];linarith only[ζ,m,n,s,v2,u2,h.b0,h.so,h.cz,v1,ut,tf,y0,l,j,u7,v7];linarith only[ζ,m,n,s,v2,u2,h.b0,h.so,h.cz,ut,tf,y0,l,j,u7,v7,v8];linarith only[ζ,m,n,s,v2,h.b0,h.so,h.cz,ut,ez,tf,y0,l,j,u7,v7,v8]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
        linarith only[ζ,m,n,s,u2,h.bi,h.cz,v1,v3,tf,y0,x,j,y4,y2,ve]
      ·rcases h.vCases with j|⟨j,v0,y5,y4,y6,y2⟩
       ·linarith only[ζ,m,n,s,u2,h.bi,h.cz,v1,ut,kwz,y0,l,u8,u5,x,j]
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
        linarith only[ζ,m,n,s,u2,h.bi,h.cz,v1,v3,kz,tf,y0,y1,j,y2,ve]
   ·rcases h.cash67 with u8|⟨u8,v9⟩;exact g0 Yy 1 l u8;rcases h.uCases with u5|⟨u5,u4,u9,u6,y8⟩;obtain x|x:=h.byR74 7;linarith only[u1,ez,kwz,tf,x];obtain j|j:=h.byT74 0;linarith only[l,u5,j];obtain t|t:=ubV hb0 (by decide) (-2);linarith only[ζ,m,n,s,v2,u2,h.q.hK,h.bi,h.cz,v1,kwz,y0,v6,u5,j,t];linarith only[ζ,m,n,s,v2,u2,h.b0,h.so,h.cz,v1,y0,v6,u5,x,j,t];obtain x|x:=h.byR74 7;linarith only[u1,ez,kwz,tf,x];obtain j|j:=step53 T 15;rcases h.neg hz with t|⟨t,u7⟩;obtain o|o:=step53 T 10;linarith only[ζ,m,n,s,v2,u2,h.bi,h.cz,uk,tf,y0,v6,v9,u5,u9,t,o];obtain v4|v4:=h.byT74 2;linarith only[um,o,v4];linarith only[ζ,m,n,s,v2,u2,h.bi,h.cz,v1,uk,tf,y0,v6,u5,t,v4];obtain o|o:=h.byT74 3;obtain v4|v4:=ubV hb0 (by decide) (-2);linarith only[ζ,m,n,s,v2,u2,h.bi,h.cz,um,kwz,y0,v6,v9,u9,t,o,v4];linarith only[ζ,m,n,s,u2,h.bi,h.cz,um,kwz,y0,v6,v9,u9,x,t,o,v4];linarith only[u5,j,o];obtain t|t:=h.byT74 3;linarith only[um,j,t];obtain o|o:=ubV hb0 (by decide) (-2);linarith only[ζ,m,n,s,v2,u2,h.bi,h.cz,v1,um,uk,kwz,y0,v6,t,o];linarith only[ζ,m,n,s,v2,u2,h.bi,h.cz,v1,um,uk,y0,v6,x,t,o]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hL
  have t:=h.q.hX
  have x:=h.q.hi
  have y:=h.pay.pos
  have u0:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨n,j⟩|⟨n,j⟩;rcases h.fix with l|⟨l,u1,u2⟩;rcases hf with d|d;rcases more (by clear ζ;omega) with m|m;linarith only[ζ,s,t,u0,x,h.q.ha,h.b0,h.so,h.cz,y,ut,cm,hg,ie,j,l,d,m];linarith only[ζ,s,t,x,h.b0,h.so,h.cz,y,ut,uv,cm,hg,ie,n,j,l,m];rcases more (by clear ζ;omega) with m|m;linarith only[ζ,s,t,u0,x,h.q.ha,h.b0,h.so,h.cz,y,ut,cm,hg,ie,n,j,l,m];linarith only[ζ,s,t,x,h.b0,h.so,h.cz,y,ut,uv,cm,hg,ie,n,j,l,m];rcases h.cash67 with d|⟨d,u3⟩;exact g0 Yy 1 l d;rcases hf with m|m;rcases more (by clear ζ;omega) with o|o;linarith only[ζ,s,t,u0,x,h.q.ha,h.b0,h.so,h.cz,y,av,cm,hg,j,l,u1,m,o];linarith only[ζ,s,t,u0,x,h.b0,h.so,h.cz,y,um,cm,hg,n,j,l,u1,o];rcases more (by clear ζ;omega) with o|o;linarith only[ζ,s,t,u0,x,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,y,av,cm,hg,n,j,l,o];linarith only[ζ,s,t,u0,x,h.b0,h.so,h.cz,y,um,cm,hg,n,j,l,u1,o];linarith only[ζ,s,t,x,h.b0,h.so,h.cz,y,um,ut,uv,cm,hg,ie,gr,n,j]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.hi
  have m:=h.pay.pos
  have n:=h.q.he.1
  have s:=h.pay.pole.1
  have x:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with j|j;linarith only[ζ,x,n,l,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,m,s,av,hg,hk,hL,hX,wax0,wax1,j];linarith only[ζ,x,l,h.b0,h.so,h.cz,m,um,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,j];rcases nu with j|j;linarith only[ζ,x,n,l,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,m,s,av,hg,hk,wax0,wax1,wax2,wax3,j];linarith only[ζ,x,l,h.b0,h.so,h.cz,m,um,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,j];rcases nu with j|j;linarith only[ζ,x,n,l,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,m,s,av,hg,hk,wax0,wax1,wax2,wax3,j];linarith only[ζ,x,l,h.b0,h.so,h.cz,m,um,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,j];linarith only[ζ,x,n,l,h.q.hr,h.q.hs,h.bi,h.cz,m,s,ue,ie,hk,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j;linarith only[ζ,n,l,h.q.ha,h.b0,h.so,h.cz,m,s,av,ur,cm,ie,hs,lmu,xmu,g0x0,y,j];rcases uca nuq with o|⟨o,u1⟩;linarith only[ζ,l,h.b0,h.so,h.cz,m,um,ut,uv,cm,ie,hk,lmu,xmu,g0x0,y,j,o];rcases h.bucket hg with d|⟨d,u0⟩|⟨d,u0⟩|⟨d,u0⟩;exact g0 Yy 2 g0x0 d;linarith only[ζ,n,l,h.q.hr,h.q.hs,h.bi,h.cz,m,s,ue,ie,hk,xmu,g0x0,y,o,u1,u0];linarith only[ζ,n,l,h.q.hr,h.q.hs,h.bi,h.cz,m,s,ue,ie,hk,xmu,y,o,u1,d,u0];linarith only[ζ,n,l,h.q.hs,h.bi,h.cz,m,s,ue,cm,ie,hk,xmu,y,j,o,u1,u0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have n:=h.q.hc
  have t:=h.q.hX
  have o:=h.q.hv.1
  have u0:=h.q.hi
  have u1:=h.q.he.1
  have u3:=h.pay.pos
  have u4:=h.q.hL
  have u7:=h.q.hv.2
  have u8:=h.q.ha
  have u9:=h.pay.pole.1
  have v0:=high.w2
  have v4:=h.pay.floor
  have y2:=h.q.he.2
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
   ·exact FQ.f8 Y29 0 o u7 u8 h.b0 h.so hg hw j wax0
   ·exact FQ.f8 Y29 1 o u7 u8 h.b0 h.so hg hw j wax0
   ·linarith only[ζ,n,t,o,h.b0,h.so,h.cz,u3,ut,av,hg,ie,la,hw,j,wax0,wax1,wax2]
   ·obtain s|s:=step53 r 57;linarith only[ζ,n,u4,t,o,h.b0,h.cz,u3,u9,un,av,hg,ie,la,j,wax0,wax1,s];rcases h.uCases with l|⟨l,u5,v7,v9,y0⟩;rcases h.vCases with m|⟨m,v8,y3,y4,y5,y1⟩;obtain x|x:=step53 k 35;linarith only[ζ,n,u4,t,o,h.b0,h.so,h.cz,u3,u9,ie,g0x0,wax0,wax1,s,l,x];linarith only[ζ,n,u4,t,u1,u0,h.bi,h.cz,u3,u9,g0x0,wax0,wax1,s,l,m,x];linarith only[ζ,n,u4,t,u0,h.b0,h.so,h.cz,u3,u9,hg,ie,j,wax0,wax1,l,m,v8];linarith only[ζ,n,u4,t,u1,u0,h.b0,h.so,h.cz,u3,um,uv,hg,j,wax0,wax1,u5,v7]
   ·linarith only[ζ,n,u1,u0,o,h.b0,h.cz,u3,u9,ut,av,hg,la,j,wax0,wax1,wax2,wax3]
   ·obtain s|s:=h.byR74 22;obtain l|l:=step53 r 44;exact FQ.f8 Y29 2 o u7 u8 h.b0 h.so hg j wax0 l;linarith only[ζ,n,u4,o,u8,h.b0,h.cz,u3,ut,av,hg,la,j,wax0,wax1,wax2,s,l];rcases h.uCases with l|⟨l,u5,v7,v9,y0⟩;linarith only[ζ,n,u4,u1,u0,h.b0,h.so,h.cz,u3,u9,ie,g0x0,wax0,wax1,wax2,s,l];obtain m|m:=step53 r 46;exact FQ.f9 Y2a 0 o h.b0 h.so hg ie j wax0 s v7 m;linarith only[ζ,n,u4,u1,u0,h.b0,h.so,h.cz,u3,uv,g0x0,wax0,wax1,wax2,l,u5,m]
   ·rcases h.ubv high with ⟨s,u2⟩|⟨s,u2,v3,u6⟩|⟨s,u2,v3,u6⟩|⟨s,u2,v3,u6,y6⟩|⟨s,u2,v3,u6,y6⟩;rcases h.cash67 with l|⟨l,u5⟩;exact g0 Yy 1 s l;obtain m|m:=h.byR74 21;obtain x|x:=h.byT74 23;obtain d|d:=step53 r 42;linarith only[o,u7,u8,hg,ie,lm,d];linarith only[ζ,n,t,h.bi,h.cz,v4,av,lm,j,v0,g0x0,wax0,wax1,wax2,u5,m,x,d];obtain d|d:=step53 r 42;linarith only[o,u7,u8,hg,ie,lm,d];linarith only[ζ,n,t,u7,h.bi,h.cz,v4,av,lm,j,v0,g0x0,wax0,wax1,wax2,u5,m,d];rcases h.uCases with x|⟨x,v1,v5,v6,y8⟩;linarith only[ζ,n,t,u1,u0,h.bi,h.cz,v4,ie,lm,j,g0x0,wax0,wax1,wax2,u5,m,x];obtain d|d:=step53 k 53;linarith only[ζ,n,t,o,h.bi,h.cz,v4,um,ie,j,high.w5,g0x0,wax0,wax1,wax2,u5,m,d];linarith only[ζ,n,t,u1,u0,h.bi,h.cz,v4,uv,j,g0x0,wax0,wax1,wax2,u5,x,v5,d];obtain l|l:=h.byR74 21;obtain m|m:=step53 r 42;exact FQ.f7 Y28 0 o u7 u8 hg lm j u2 m;rcases h.vCases with x|⟨x,v1,v5,v6,y8,y9⟩;obtain d|d:=step53 p 158;exact FQ.f9 Y2a 1 y2 o u7 j g0x0 wax0 u2 u6 l d;obtain v2|v2:=step53 k 53;linarith only[ζ,n,t,h.bi,h.cz,ut,j,g0x0,wax0,wax1,wax2,s,v3,l,m,x,d,v2];linarith only[ζ,n,t,u0,u8,h.bi,h.cz,ut,g0x0,wax0,wax1,wax2,s,u6,l,m,x,v2];exact FQ.f7 Y28 1 y2 u7 hg j v0 l x v1;rcases h.vCases with m|⟨m,v8,y3,y4,y5,y1⟩;rcases h.ueM high with ⟨x,v1⟩|x|⟨x,v1,v5,v6⟩|⟨x,v1,v5,v6⟩;exact g0 Yy 0 s x;linarith only[ζ,n,t,u1,u0,h.bi,h.cz,ut,j,g0x0,wax0,wax1,wax2,s,u6,l,m,x];obtain d|d:=ubS (ubj a) (by decide) 0;linarith only[ay,v1,d];obtain v2|v2:=step53 p 189;linarith only[ζ,n,t,h.bi,h.cz,ut,ie,j,g0x0,wax0,wax1,wax2,s,u2,l,m,v6,v2];linarith only[ζ,n,t,u1,u0,h.bi,h.cz,ut,j,g0x0,wax0,wax1,wax2,s,u2,m,v1,v2];linarith only[ζ,n,t,u0,h.bi,h.cz,ut,j,g0x0,wax0,wax1,wax2,s,u2,l,m,v5,v6];linarith only[ζ,n,t,u0,h.bi,h.cz,u9,ie,j,g0x0,wax0,wax1,wax2,u6,l,m,v8,y1];rcases h.vCases with l|⟨l,u5,v7,v9,y0,w0⟩;obtain m|m:=step53 k 53;exact FQ.f8 Y29 3 y2 lm j g0x0 wax0 u2 l m;linarith only[ζ,n,t,u0,u8,h.bi,h.cz,ut,hg,j,wax0,wax1,wax2,s,v3,u6,l,m];linarith only[y2,u0,v0,v3,l,u5];linarith only[ζ,n,t,u1,o,h.bi,h.cz,ut,ie,lm,j,g0x0,wax0,wax1,wax2,s,u2,u6];linarith only[ζ,n,t,u1,o,h.bi,h.cz,ut,ie,lm,j,g0x0,wax0,wax1,wax2,s,u2,u6]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[ζ,n,u4,t,u1,o,h.bi,h.cz,u9,v4,av,ie,lm,j,v0,g0x0,wax0,y7]
    ·linarith only[ζ,n,u4,t,u1,o,h.bi,h.cz,u9,v4,av,ie,lm,j,v0,g0x0,wax1,ge8]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,u4,t,u1,u0,o,h.b0,h.so,h.cz,u3,ut,av,la,j,v0,g0x0,g0x1,y]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,u4,t,u1,u0,o,h.b0,h.so,h.cz,u3,ut,av,la,j,v0,g0x0,g0x1,y]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,u4,t,u1,u0,o,h.b0,h.so,h.cz,u3,ut,av,la,j,v0,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay72PriceProofF6463x81tr1




section ProofsLocalPay72PriceProofF6463x73tr10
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
theorem uCg3:Rules53 .f 64 ⟨38717187836,36038145641,-39999997000,8026177800,24730493703,-32756671103,-1650618020,0,8087457806,30995242319,732259644,3265364244,-18007603139,10,1132126749,0,449303211⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have s:=h.q.hL
  have t:=h.q.hi
  have x:=h.q.hr
  have d:=h.q.hv.1
  have u0:=h.limit
  have u2:=h.pay.pole.1
  have u5:=h.q.he.1
  have u6:=h.pay.pos
  have u7:=hz.hw
  have v0:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -64 ∨ 0≤4*(k-r+w):=by omega
  refine LB fun ζ=>?_
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[ζ,n,t,h.q.hs,h.bi,h.cz,u6,un,ut,ue,ezr,erz,t0,l0,y0]
  ·rcases h.noGPay with u1|⟨u1,v2⟩|u1
   ·linarith only[ζ,n,s,d,h.q.hv.2,h.bi,h.cz,u6,um,ut,ez,az,u7,t0,y0,u1]
   ·rcases h.cash67 with m|⟨m,y⟩;linarith only[u1,m];linarith only[ζ,n,s,u5,t,d,x,h.bi,h.cz,av,ur,erz,t0,y0,v2,y]
   ·rcases h.ucJ with ⟨m,y⟩|⟨m,y⟩|⟨m,y,u8,u3⟩|⟨m,y,u8,u3⟩|⟨m,y,u8,u3⟩|⟨m,y,u8,u3⟩|⟨m,y,u8,u3⟩
    ·rcases h.cash67 with l|⟨l,u9⟩;linarith only[m,l];linarith only[ζ,n,s,u5,t,d,x,h.bi,h.cz,av,ur,erz,t0,y0,y,u9]
    ·linarith only[ζ,n,s,v0,t,h.bi,h.cz,u0,u2,un,ez,ezr,t0,y0,u1,y]
    ·linarith only[ζ,n,s,t,d,h.bi,h.cz,u0,u2,ut,ezr,erz,u7,t0,y0,u3]
    ·rcases h.zero66 with l|l|l|l;linarith only[m,l];exact p0 Y4 0 y l;rcases h.zero67 with j|j|j|⟨j,u4⟩|j|j|j;linarith only[m,j];exact p0 Y4 0 y j;linarith only[ζ,n,s,u5,t,x,h.bi,h.cz,u0,ut,erz,u7,t0,y0,m,j];linarith only[ζ,n,s,t,x,h.bi,h.cz,u0,ut,ezr,erz,t0,y0,m,l,u4];linarith only[ζ,n,s,t,x,h.bi,h.cz,ut,av,erz,t0,y0,m,u3,l,j];linarith only[ζ,n,s,t,x,h.bi,h.cz,u0,ut,ezr,erz,t0,y0,m,l,j];linarith only[ζ,n,s,t,x,h.bi,h.cz,u0,ut,ezr,erz,t0,y0,m,l,j];rcases h.zero67 with j|j|j|⟨j,u4⟩|j|j|j;linarith only[m,j];exact p0 Y4 0 y j;linarith only[ζ,n,s,t,d,h.bi,h.cz,u2,un,ezr,erz,t0,y0,u3,l,j];linarith only[ζ,n,s,u5,t,d,h.bi,h.cz,u2,un,ezr,erz,t0,y0,l,u4];linarith only[ζ,n,s,t,d,h.bi,h.cz,u2,un,ezr,erz,u7,t0,y0,u3,j];linarith only[ζ,n,s,t,d,h.bi,h.cz,u2,un,ezr,erz,u7,t0,y0,l,j];linarith only[ζ,n,s,t,d,h.bi,h.cz,u2,un,ezr,erz,u7,t0,y0,l,j]
    ·linarith only[ζ,n,s,t,d,h.q.ha,h.bi,h.cz,re,ut,erz,t0,y0,m,u8,u3]
    ·rcases h.neg hz with l|⟨l,u9⟩
     ·rcases h.vCases with j|⟨j,u4,v8,v9,y1,v4⟩
      ·rcases h.zero67 with o|o|o|⟨o,v5⟩|o|o|o;linarith only[m,o];exact p0 Y4 0 y o;linarith only[ζ,n,s,u5,t,d,x,h.bi,h.cz,u0,ut,erz,t0,y0,m,o];linarith only[ζ,n,s,x,h.bi,h.cz,u0,re,ut,ue,erz,t0,y0,m,j,v5];linarith only[ζ,n,s,x,h.bi,h.cz,ut,ue,erz,u7,t0,y0,m,u3,j,o];linarith only[ζ,n,s,x,h.bi,h.cz,u0,re,ut,ue,erz,t0,y0,m,j,o];linarith only[ζ,n,s,x,h.bi,h.cz,u0,re,ut,ue,erz,t0,y0,m,j,o]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
       linarith only[ζ,n,s,t,h.bi,h.cz,u2,t0,y0,u3,l,j,u4,v4,ve,vr]
     ·rcases h.zero67 with j|j|j|⟨j,u4⟩|j|j|j;linarith only[m,j];exact p0 Y4 0 y j;linarith only[ζ,n,s,u5,t,x,h.bi,h.cz,u0,u2,un,ezr,t0,y0,l,j];linarith only[ζ,n,s,t,d,x,h.bi,h.cz,u0,u2,un,ezr,t0,y0,l,u4];linarith only[ζ,n,s,u5,t,x,h.bi,h.cz,u2,un,av,ezr,t0,y0,l,j];linarith only[ζ,n,s,t,x,h.bi,h.cz,u0,u2,un,ue,ezr,t0,y0,l,j];linarith only[ζ,n,s,t,x,h.bi,h.cz,u0,u2,un,ue,ezr,t0,y0,l,j]
    ·rcases h.zero67 with l|l|l|⟨l,u9⟩|l|l|l;linarith only[m,l];exact p0 Y4 0 y l;linarith only[ζ,n,s,u5,t,d,x,h.bi,h.cz,u0,ut,erz,t0,y0,m,l];linarith only[ζ,n,s,t,d,x,h.bi,h.cz,u0,ut,ezr,erz,t0,y0,m,u9];linarith only[ζ,n,s,u5,x,h.bi,h.cz,ut,ue,erz,u7,t0,y0,m,u3,l];linarith only[ζ,n,s,t,d,x,h.bi,h.cz,u0,ut,ezr,erz,t0,y0,m,l];linarith only[ζ,n,s,t,d,x,h.bi,h.cz,u0,ut,ezr,erz,t0,y0,m,l]
  ·have tf:4*(k-r+w)≤ -64:=by clear ζ;omega
   rcases h.vCases with u1|⟨u1,v2,y2,v6,y3,v3⟩
   ·rcases h.fix with m|⟨m,y,u8⟩;obtain l|l:=h.byR74 7;exact q1 Y10 0 d ez kwz tf l;obtain j|j:=ubV hb0 (by decide) (-2);linarith only[ζ,n,s,v0,t,h.q.hK,h.bi,h.cz,u6,ut,kwz,y0,u1,m,j];linarith only[ζ,n,s,v0,t,h.b0,h.so,h.cz,u6,ut,y0,u1,m,l,j];rcases h.uCases with l|⟨l,u9,v7,y4,y5⟩;obtain j|j:=h.byR74 7;exact q1 Y10 0 d ez kwz tf j;obtain o|o:=h.byT74 0;linarith only[m,l,o];obtain v1|v1:=ubV hb0 (by decide) (-2);linarith only[ζ,n,s,v0,t,h.q.hK,h.bi,h.cz,u6,kwz,y0,u1,l,o,v1];linarith only[ζ,n,s,v0,t,h.b0,h.so,h.cz,u6,y0,u1,l,j,o,v1];rcases h.cash67 with j|⟨j,u4⟩;linarith only[m,j];linarith only[ζ,n,s,v0,t,h.bi,h.cz,uk,kwz,tf,y0,u1,m,l,v7,u4]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv u1
    rcases h.neg hz with m|⟨m,y⟩;linarith only[ζ,n,s,t,h.bi,h.cz,u6,u2,tf,y0,u1,v6,v3,ve,m];linarith only[ζ,n,s,t,h.bi,h.cz,u6,u2,kz,tf,y0,u1,v3,ve,y]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hL
  have s:=h.q.hi
  have t:=h.pay.pos
  have o:=h.q.he.2
  have u1:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨m,j⟩|⟨m,j⟩;rcases h.fix with y|⟨y,u0,u2⟩;rcases hf with d|d;rcases more (by clear ζ;omega) with l|l;linarith only[ζ,n,o,s,h.q.ha,h.b0,h.so,h.cz,t,u1,un,av,cm,hg,j,d,l];linarith only[ζ,n,o,s,h.b0,h.so,h.cz,t,u1,un,uv,cm,hg,m,j,l];rcases more (by clear ζ;omega) with l|l;linarith only[ζ,n,o,s,h.q.ha,h.b0,h.so,h.cz,t,u1,ut,av,cm,hg,m,j,l];linarith only[ζ,n,o,s,h.b0,h.so,h.cz,t,u1,un,uv,cm,hg,m,j,l];rcases h.cash67 with d|⟨d,u3⟩;linarith only[y,d];rcases hf with l|l;rcases more (by clear ζ;omega) with x|x;linarith only[ζ,n,o,s,h.q.ha,h.b0,h.so,h.cz,t,av,cm,hg,j,y,u0,l,x];linarith only[ζ,n,o,s,h.b0,h.so,h.cz,t,um,cm,hg,m,j,y,u0,x];rcases more (by clear ζ;omega) with x|x;linarith only[ζ,n,o,s,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,t,av,cm,hg,m,j,y,x];linarith only[ζ,n,o,s,h.b0,h.so,h.cz,t,um,cm,hg,m,j,y,u0,x];linarith only[ζ,n,s,h.b0,h.so,h.cz,t,ut,uv,cm,hg,ie,gr,her,m,j]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.pay.pos
  have s:=h.q.hi
  have x:=h.q.hc
  have d:=h.q.he.2
  have u0:=h.pay.pole.1
  have u2:=h.q.hv.1
  have u5:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with j|j;linarith only[ζ,x,d,s,u2,h.q.ha,h.b0,h.so,h.cz,m,u0,av,hg,hk,hL,wax0,wax1,j];linarith only[ζ,x,d,s,h.b0,h.so,h.cz,m,u0,un,uv,hg,hk,hL,wax0,wax1,j]
   ·rcases nu with j|j;linarith only[ζ,x,d,s,u2,h.q.ha,h.b0,h.so,h.cz,m,u0,av,hg,hk,wax0,wax1,wax3,j];linarith only[ζ,x,d,s,h.b0,h.so,h.cz,m,u0,un,uv,hg,hk,wax0,wax1,wax3,j]
   ·rcases nu with j|j
    ·linarith only[ζ,x,d,s,u2,h.q.ha,h.b0,h.so,h.cz,m,u0,av,hg,hk,wax0,wax1,wax3,j]
    ·obtain n|n:=h.byR74 15
     ·obtain l|l:=step53 k 9;linarith only[u2,u5,h.b0,h.so,hg,hk,wax0,j,l];rcases h.cash67 with o|⟨o,u6⟩;linarith only[ζ,x,d,u5,h.bi,h.cz,m,ut,hg,hk,wax0,wax1,wax3,j,n,l,o];linarith only[ζ,x,d,u5,h.bi,h.cz,uv,av,hg,hk,wax0,wax1,wax3,j,n,l,o,u6]
     ·obtain l|l:=step53 k 10
      ·linarith only[ζ,x,u2,h.b0,h.so,h.cz,m,um,ut,ie,hk,g0x0,wax1,wax3,n,l]
      ·rcases h.vCases with o|⟨o,u6,v1,v2,v3,u8⟩
       ·rcases h.fix with u3|⟨u3,v4,u9⟩;linarith only[ζ,x,h.q.he.1,s,h.bi,h.cz,m,ut,hk,g0x0,wax1,wax3,n,l,o,u3];rcases h.cash67 with u7|⟨u7,v0⟩;linarith only[u3,u7];linarith only[ζ,x,h.q.he.1,s,h.bi,h.cz,um,av,hk,g0x0,wax1,wax3,n,l,o,u9,v0]
       ·have vr:=hv o
        linarith only[ζ,x,s,h.b0,h.so,h.cz,m,u0,ie,hk,g0x0,wax1,wax3,n,o,u8]
   ·linarith only[ζ,x,s,h.bi,h.so,h.cz,m,ut,uk,ur,ue,hk,rv,g0x0,wax0,wax2]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j;linarith only[ζ,s,h.q.ha,h.b0,h.so,h.cz,m,u0,av,ur,ue,cm,hs,rv,lmu,g0x0,y,j];rcases uca nuq with n|⟨n,u4⟩;linarith only[ζ,d,s,u5,h.b0,h.so,h.cz,m,ut,uv,cm,hk,lmu,g0x0,y,j,n];rcases h.bucket hg with l|⟨l,u1⟩|⟨l,u1⟩|⟨l,u1⟩;linarith only[g0x0,l];linarith only[ζ,s,h.bi,h.so,h.cz,m,ut,uk,ur,ue,hk,rv,g0x0,y,n,u4,u1];linarith only[ζ,s,h.bi,h.so,h.cz,m,ut,uk,ur,ue,hk,rv,y,n,u4,l,u1];linarith only[ζ,s,h.bi,h.so,h.cz,m,ut,uk,ur,ue,cm,hk,rv,y,n,u4,u1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have n:=h.q.hc
  have t:=h.q.hi
  have u1:=h.q.hv.1
  have u2:=h.q.he.2
  have u5:=h.pay.pos
  have u6:=h.q.hL
  have u7:=h.q.ha
  have u8:=h.q.he.1
  have v1:=h.pay.pole.1
  have v2:=high.w2
  have v3:=h.q.hv.2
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
   ·linarith only[u1,v3,u7,h.b0,h.so,hg,hw,j,wax0]
   ·linarith only[u1,v3,u7,h.b0,h.so,hg,hw,j,wax0]
   ·linarith only[ζ,n,u1,h.b0,h.so,h.cz,u5,ut,av,hg,ie,la,hw,j,wax0,wax1,wax2]
   ·obtain l|l:=step53 r 57;linarith only[ζ,n,u6,u1,h.b0,h.cz,u5,v1,un,av,hg,ie,la,j,wax0,wax1,l];rcases h.vCases with m|⟨m,v4,v6,v7,v8,v5⟩;rcases h.uCases with d|⟨d,v9,y0,y4,y5⟩;linarith only[ζ,n,u6,t,h.b0,h.so,h.cz,u5,v1,la,j,g0x0,wax0,wax1,l,m,d];linarith only[ζ,n,u6,u2,t,h.b0,h.so,h.cz,u5,um,hg,j,wax0,wax1,m,v9,y0];linarith only[ζ,n,u6,u2,t,h.b0,h.so,h.cz,u5,v1,hg,j,wax0,wax1,m,v4,v5]
   ·linarith only[ζ,n,u8,t,u1,h.b0,h.cz,u5,v1,ut,av,hg,la,j,wax0,wax1,wax3]
   ·obtain l|l:=h.byR74 22;obtain m|m:=step53 r 44;linarith only[u1,v3,u7,h.b0,h.so,hg,j,wax0,m];linarith only[ζ,n,u6,u1,u7,h.b0,h.cz,u5,ut,av,hg,la,j,wax0,wax2,l,m];linarith only[ζ,n,u6,u8,t,h.b0,h.so,h.cz,u5,ut,av,ie,j,g0x0,wax0,wax2,l]
   ·rcases h.ubv high with ⟨l,x⟩|⟨l,x,u9,u0⟩|⟨l,x,u9,u0⟩|⟨l,x,u9,u0,y1⟩|⟨l,x,u9,u0,y1⟩;rcases h.cash67 with m|⟨m,v4⟩;linarith only[l,m];linarith only[ζ,n,u8,t,h.bi,h.cz,av,ie,lm,j,v2,g0x0,wax0,wax1,wax2,x,v4];obtain m|m:=h.byR74 20;exact q1 Y10 1 u2 u1 v3 u7 hg lm m;obtain d|d:=step53 r 42;exact FQ.f5 Yz 0 u7 hg j x m d;rcases h.vCases with o|⟨o,y2,y6,y8,y9,y3⟩;obtain u4|u4:=step53 p 185;obtain s|s:=h.byR74 21;obtain u3|u3:=step53 k 53;obtain v0|v0:=step53 p 158;linarith only[u2,u1,v3,j,g0x0,wax0,x,u0,s,v0];linarith only[ζ,n,h.bi,h.cz,ut,j,g0x0,wax0,wax1,wax2,l,u9,d,o,s,u3,v0];linarith only[ζ,n,u2,u7,h.bi,h.cz,ut,g0x0,wax0,wax1,wax2,l,u0,o,u4,s,u3];linarith only[ζ,n,u8,t,h.bi,h.cz,ut,j,g0x0,wax0,wax1,wax2,l,x,u0,o,s];obtain s|s:=h.byR74 21;obtain u3|u3:=step53 p 194;obtain v0|v0:=step53 k 53;linarith only[ζ,n,h.bi,h.cz,ut,j,g0x0,wax0,wax1,wax2,l,u9,d,o,u4,s,v0];linarith only[ζ,n,u2,u7,h.bi,h.cz,ut,g0x0,wax0,wax1,wax2,l,u0,o,s,u3,v0];linarith only[ζ,n,t,u7,h.bi,h.cz,ut,g0x0,wax0,wax1,wax2,l,u9,d,o,s,u3];linarith only[ζ,n,u8,t,h.bi,h.cz,ut,j,g0x0,wax0,wax1,wax2,l,x,o,u4,s];linarith only[ζ,n,u2,t,h.bi,h.cz,v1,j,v2,g0x0,wax0,wax1,wax2,u0,o,y2,y3];rcases h.vCases with m|⟨m,v4,v6,v7,v8,v5⟩;obtain d|d:=step53 b 0;obtain o|o:=step53 i 0;obtain u4|u4:=step53 k 53;linarith only[lm,j,g0x0,wax0,x,m,o,u4];obtain s|s:=step53 p 194;obtain u3|u3:=step53 a 0;linarith only[u2,j,g0x0,wax0,u0,m,o,u4,s,u3];linarith only[ζ,n,u2,t,h.cz,ut,j,g0x0,wax0,wax1,wax2,l,u0,m,d,u4,u3];linarith only[ζ,n,u2,t,u7,h.cz,ut,hg,j,wax0,wax1,wax2,l,m,d,u4,s];exact p0 Y4 1 u2 x m o;exact FQ.f4 Y1i 0 u2 h.bi x m d;exact q1 Y10 2 u2 t v2 u9 m v4;linarith only[ζ,n,u8,u1,h.bi,h.cz,ut,ie,lm,j,g0x0,wax0,wax1,wax2,l,x,u0];linarith only[ζ,n,u8,u1,h.bi,h.cz,ut,ie,lm,j,g0x0,wax0,wax1,wax2,l,x,u0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[ζ,n,u6,u1,v3,h.bi,h.cz,h.pay.floor,ut,av,ie,lm,j,v2,g0x0,wax0,y7]
    ·linarith only[ζ,n,u6,u1,v3,h.bi,h.cz,h.pay.floor,ut,av,ie,lm,j,v2,g0x0,wax1,ge8]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,u6,u8,t,h.b0,h.so,h.cz,u5,v1,av,lm,la,j,v2,g0x0,g0x1,y]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,u6,u8,t,h.b0,h.so,h.cz,u5,v1,av,lm,la,j,v2,g0x0,g0x1,y]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,u6,u8,t,h.b0,h.so,h.cz,u5,v1,av,lm,la,j,v2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay72PriceProofF6463x73tr10
