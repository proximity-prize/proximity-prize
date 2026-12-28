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
open ProximityPrize.SubmissionBinaryLower.FQ renaming f14 → q0
private def qA4:Int:=13980826816
private def qB0:Int:=2207306919
private def qB1:Int:=7287424693
private def qB2:Int:=4747365606
private def qB9:Int:=55144036734
private def qD1:Int:=2019024548
private def qE4:Int:=14242096818
private def qE6:Int:=6057073644
private def qF4:Int:=35132163131
private def qF9:Int:=1009512274
private def qI0:Int:=27770407641
private def qI1:Int:=27062319708
private def qI2:Int:=84245152278
private def qI3:Int:=65061410482
private def qN0:Int:=6990413408
private def qN1:Int:=2373682803
private def qN7:Int:=115611037442
private def qN8:Int:=155748683402
open ProximityPrize.SubmissionBinaryLower.LPR

section ProofsLocalPay71PriceProofE6463x98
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
theorem uCgd:EvenRules53 1024 ⟨7114500519,5556563966,-5346388494,2499867070,1875515905,-3127882890,-2499249947,0,623132920,5000,0,6000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with j|j|j;linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ezr,erz,j];linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,erz,j];linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,kwz,j]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hc
  have s:=h.q.he.2
  have x:=h.q.hi
  have d:=h.q.hv.1
  have u1:=h.pay.pole.1
  have u3:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  refine LB fun ζ=>?_
  obtain o|o:=step53 k 2;rcases h.vCases with t|⟨t,u7,u2,u4,u8,u9⟩;obtain n|n:=step53 k 0;obtain l|l:=step53 i 0;obtain j|j:=ubV hb0 (by decide) (-1);linarith only[ζ,m,s,x,h.q.hK,h.bi,h.so,un,ut,hg,t,j];linarith only[ζ,m,d,h.b0,h.so,un,ut,ue,hg,n,l,j];obtain j|j:=ubV hb0 (by decide) 0;linarith only[ζ,m,s,d,h.b0,h.so,re,un,ut,hg,l,j];linarith only[d,u3,hw,n,j];obtain l|l:=h.byR74 0;obtain j|j:=ubV hb0 (by decide) 0;linarith only[ζ,m,s,x,h.bi,un,ut,hg,t,n,l,j];linarith only[d,u3,hw,o,j];obtain j|j:=step53 k 1;obtain y|y:=step53 w 3;obtain u0|u0:=step53 i 0;linarith only[ζ,m,s,d,h.b0,h.so,un,ut,hg,l,j,u0];linarith only[ζ,m,s,h.bi,un,ut,hg,t,n,l,y,u0];linarith only[ζ,m,s,d,h.b0,h.so,un,ut,hg,hw,j,y];obtain y|y:=h.byR74 1;linarith only[ζ,m,s,x,h.bi,un,ut,hg,hw,t,j,y];linarith only[ζ,m,s,d,h.b0,h.so,un,ut,hg,hw,o,y];obtain n|n:=ubV hb0 (by decide) 0;obtain l|l:=step53 w (-1);obtain j|j:=step53 k 1;linarith only[ζ,m,s,x,h.bi,u1,un,hg,t,u2,u4,j];linarith only[ζ,m,s,x,h.bi,u1,un,hg,t,u2,l,j];linarith only[ζ,m,s,x,h.b0,h.so,u1,un,hg,t,n,l];linarith only[u3,hw,o,t,n];obtain t|t:=h.byR74 0;obtain n|n:=ubV hb0 (by decide) 0;linarith only[ζ,m,s,x,h.bi,un,ut,uv,hg,o,t,n];linarith only[ζ,m,s,x,h.bi,un,ut,uv,hg,hw,t,n];obtain n|n:=step53 k 3;rcases h.vCases with l|⟨l,v0,v1,u5,v2,v3⟩;linarith only[ζ,m,s,x,h.bi,h.so,un,ut,hg,hw,o,l];obtain j|j:=ubV hb0 (by decide) 0;linarith only[ζ,m,s,x,h.bi,u1,un,hg,o,l,u5,j];linarith only[u3,hw,n,l,j];obtain l|l:=h.byR74 1;obtain j|j:=ubV hb0 (by decide) 0;linarith only[ζ,m,s,x,h.bi,un,ut,uv,hg,n,l,j];linarith only[ζ,m,s,x,h.bi,un,ut,uv,hg,hw,l,j];obtain j|j:=step53 k 4;rcases h.vCases with y|⟨y,v4,v5,u6,v6,v7⟩;linarith only[ζ,m,s,x,h.bi,h.so,un,ut,hg,hw,n,y];linarith only[ζ,m,s,x,h.bi,u1,un,hg,l,j,y,u6];linarith only[ζ,m,s,x,h.bi,h.so,un,ut,uv,hg,hw,j]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.he.2
  have y:=h.q.hc
  have o:=high.eq
  have u0:=high.w5
  have u3:=h.q.hi
  have u5:=h.pay.pole.1
  have u9:=h.q.hv.1
  have v2:=h.q.hp
  have v3:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  refine LB fun ζ=>?_
  rcases h.vCases with l|⟨l,v6,y3,y4,y5,y6⟩
  ·obtain n|n:=ubV hb0 (by decide) 2
   ·obtain j|j:=ubS v2 (by decide) 409;obtain u8|u8:=step53 i 0;linarith only[m,u9,h.q.ha,h.b0,hg,la,o,n,j,u8];obtain s|s:=step53 w 1229;linarith only[ζ,m,h.q.ha,h.b0,un,ut,cm,hg,la,o,l,u8,s];linarith only[m,u9,v3,h.b0,h.so,n,j,s];linarith only[ζ,m,u3,u9,h.b0,h.so,un,ut,cm,hg,n,j]
   ·rcases h.bucket hg with j|⟨j,v0⟩|⟨j,v0⟩|⟨j,v0⟩
    ·rcases h.ubv high.toHigh53 with ⟨u8,u7⟩|⟨u8,u7,v4,v7⟩|⟨u8,u7,v4,v7⟩|⟨u8,u7,v4,v7,y2⟩|⟨u8,u7,v4,v7,y2⟩
     ·obtain s|s:=h.byT74 0;obtain x|x:=ubS v2 (by decide) 341;linarith only[m,u9,v3,av,hg,lm,u8,s,x];obtain d|d:=ubS (ubj a) (by decide) 1;linarith only[ζ,y,u3,h.bi,ay,lm,o,l,n,j,u8,s,x,d];obtain u4|u4:=step53 k 853;linarith only[ζ,y,m,h.bi,u0,l,n,j,u8,s,x,u4];linarith only[ζ,y,m,u3,h.bi,u0,l,n,j,u8,s,u4];rcases h.cash67 with x|⟨x,y0⟩;exact FQ.f1 Y8 0 u8 x;obtain d|d:=ubS v2 (by decide) 341;obtain u4|u4:=step53 p 6802;obtain u2|u2:=step53 k 853;obtain u1|u1:=step53 b 0;linarith only[ζ,y,m,un,lm,o,l,n,j,s,d,u2,u1];linarith only[ζ,y,m,h.bi,un,lm,o,l,n,j,s,d,u1];linarith only[ζ,y,m,u3,h.bi,un,lm,o,l,j,y0,d,u4,u2];obtain u2|u2:=step53 k 853;obtain u1|u1:=step53 b 0;linarith only[ζ,y,m,un,lm,o,l,n,j,s,d,u2,u1];linarith only[ζ,y,m,h.bi,un,lm,o,l,n,j,s,d,u1];linarith only[ζ,y,m,u3,h.bi,un,lm,o,l,j,s,d,u2];obtain u4|u4:=ubS (ubj a) (by decide) 1;linarith only[ζ,y,u3,h.bi,un,ay,lm,o,l,n,j,s,d,u4];obtain u2|u2:=step53 k 853;obtain u1|u1:=step53 p 6784;obtain t|t:=step53 b 0;linarith only[ζ,y,un,ya,o,u0,l,n,j,s,d,u4,u2,t];obtain u6|u6:=step53 k 852;linarith only[u9,v3,ie,u0,n,j,d,u6];obtain v1|v1:=ubS v2 (by decide) 342;linarith only[ζ,y,m,h.bi,un,o,u0,l,j,y0,u1,t,u6,v1];linarith only[u9,v3,ie,u0,n,j,u2,v1];obtain t|t:=step53 b 0;linarith only[ζ,y,un,ya,o,u0,l,n,j,s,d,u4,u2,t];obtain u6|u6:=step53 k 852;linarith only[u9,v3,ie,u0,n,j,d,u6];obtain v1|v1:=ubS v2 (by decide) 342;linarith only[ζ,y,m,h.bi,un,u0,l,j,s,t,u6,v1];linarith only[u9,v3,ie,u0,n,j,u2,v1];obtain u1|u1:=ubS v2 (by decide) 342;obtain t|t:=step53 w 1367;linarith only[ζ,y,m,u3,h.bi,un,ya,hg,o,l,s,u4,u2,t];linarith only[ζ,y,m,h.bi,un,u0,l,j,s,u2,u1,t];obtain t|t:=ubS (ubj a) (by decide) 3;linarith only[ζ,y,u3,h.bi,un,ay,o,u0,l,j,s,u2,u1,t];obtain u6|u6:=step53 k 854;obtain v1|v1:=step53 p 6790;obtain v5|v5:=step53 b 0;linarith only[ζ,y,m,un,ya,o,u0,l,n,j,y0,t,u6,v1,v5];linarith only[ζ,y,m,h.bi,un,u0,l,n,j,s,u2,v5];obtain v5|v5:=step53 b 0;linarith only[ζ,y,m,un,ya,o,u0,l,n,j,s,t,u6,v5];linarith only[ζ,y,m,h.bi,un,u0,l,n,j,s,u2,v5];linarith only[ζ,y,m,u3,h.bi,un,u0,l,n,j,s,u6]
     ·linarith only[ζ,y,u3,h.q.ha,h.bi,u5,un,lm,o,l,n,j,v4]
     ·rcases h.ueM high.toHigh53 with ⟨s,v8⟩|s|⟨s,v8,y1,v9⟩|⟨s,v8,y1,v9⟩;exact FQ.f1 Y8 1 u8 s;obtain x|x:=step53 k 853;linarith only[m,lm,o,l,n,j,u7,x];linarith only[ζ,y,m,u3,h.bi,u5,un,lm,o,l,j,s,x];linarith only[ζ,y,u3,h.bi,u5,un,o,l,n,j,u7,v8,y1];obtain x|x:=ubS v2 (by decide) 341;linarith only[m,hg,lm,l,u7,v8,x];obtain d|d:=step53 p 3352;obtain u4|u4:=ubS (ubj a) (by decide) 1;linarith only[ay,o,u0,l,n,j,u7,v9,x,d,u4];obtain u2|u2:=step53 a 4;linarith only[o,u0,l,n,j,u7,v9,x,d,u2];obtain u1|u1:=step53 r 685;linarith only[m,hg,o,u0,l,u7,u2,u1];obtain t|t:=ubS v2 (by decide) 342;linarith only[m,u1,t];obtain u6|u6:=ubS (ubj a) (by decide) 3;linarith only[ζ,y,u3,h.bi,u5,un,ay,o,l,n,j,u7,t,u6];obtain v1|v1:=step53 k 854;obtain v5|v5:=step53 b 0;linarith only[ζ,y,u5,un,ya,o,u0,l,n,j,t,u6,v1,v5];exact FQ.f4 Yc 0 m h.bi l u7 v5;linarith only[ζ,y,m,u3,h.bi,u5,un,u0,l,n,j,v1];obtain u4|u4:=ubS (ubj a) (by decide) 1;linarith only[ζ,y,u3,h.bi,u5,un,ay,o,l,n,j,u7,x,u4];obtain u2|u2:=step53 k 853;linarith only[m,u0,l,n,j,u7,x,u2];obtain u1|u1:=ubS v2 (by decide) 342;obtain t|t:=step53 p 3356;obtain u6|u6:=step53 a 4;linarith only[m,o,l,j,u7,v9,x,u2,t,u6];linarith only[m,hg,o,u0,l,u7,u1,u6];obtain u6|u6:=step53 w 1367;linarith only[ζ,y,m,u3,h.bi,u5,un,hg,l,x,u2,u6];linarith only[m,u0,l,j,u7,u1,u6];obtain t|t:=ubS (ubj a) (by decide) 3;linarith only[ζ,y,u3,h.bi,u5,un,ay,o,l,n,j,u7,u1,t];obtain u6|u6:=step53 k 854;obtain v1|v1:=step53 b 0;linarith only[ζ,y,m,u5,un,ya,o,u0,l,n,j,t,u6,v1];exact FQ.f4 Yc 0 m h.bi l u7 v1;linarith only[ζ,y,m,u3,h.bi,u5,un,u0,l,n,j,u6]
     ·obtain s|s:=ubS (ubj a) (by decide) 1;obtain x|x:=ubS v2 (by decide) 341;linarith only[u9,v3,hg,ie,lm,o,u7,x];linarith only[ζ,y,u3,h.bi,u5,un,ay,lm,o,l,n,j,s,x];obtain x|x:=ubS v2 (by decide) 341;linarith only[m,u9,v3,ya,hg,lm,s,x];obtain d|d:=step53 r 684;linarith only[u9,ya,hg,ie,lm,s,x,d];obtain u4|u4:=step53 k 852;linarith only[u9,v3,ie,u0,n,j,x,u4];obtain u2|u2:=step53 p 6777;obtain u1|u1:=step53 b 0;linarith only[ζ,y,u5,un,ie,o,u0,l,n,j,v7,d,u2,u1];obtain t|t:=ubS v2 (by decide) 342;linarith only[ζ,y,h.bi,u5,un,u0,l,j,v4,d,u4,t];linarith only[ζ,y,m,h.bi,u5,un,u0,l,n,j,u1,t];obtain u1|u1:=step53 b 0;obtain t|t:=step53 k 853;linarith only[ζ,y,u5,un,u0,l,n,j,v4,d,u1,t];linarith only[ζ,y,u3,u5,un,u0,l,n,j,v4,u1,t];obtain t|t:=ubS v2 (by decide) 342;linarith only[ζ,y,h.bi,u5,un,u0,l,j,v4,d,u4,t];linarith only[ζ,y,m,h.bi,u5,un,u0,l,n,j,u1,t]
     ·obtain s|s:=ubS (ubj a) (by decide) 1;obtain x|x:=ubS v2 (by decide) 341;linarith only[u9,v3,hg,ie,lm,o,u7,x];linarith only[ζ,y,u3,h.bi,u5,un,ay,lm,o,l,n,j,s,x];obtain x|x:=ubS v2 (by decide) 341;linarith only[m,u9,v3,ya,hg,lm,s,x];obtain d|d:=step53 r 684;linarith only[u9,ya,hg,ie,lm,s,x,d];obtain u4|u4:=step53 k 852;linarith only[u9,v3,ie,u0,n,j,x,u4];obtain u2|u2:=step53 p 6777;obtain u1|u1:=step53 b 0;linarith only[ζ,y,u5,un,ie,o,u0,l,n,j,v7,d,u2,u1];obtain t|t:=ubS v2 (by decide) 342;linarith only[ζ,y,h.bi,u5,un,u0,l,j,v4,d,u4,t];linarith only[ζ,y,m,h.bi,u5,un,u0,l,n,j,u1,t];obtain u1|u1:=step53 b 0;obtain t|t:=step53 k 853;linarith only[ζ,y,u5,un,u0,l,n,j,v4,d,u1,t];linarith only[ζ,y,u3,u5,un,u0,l,n,j,v4,u1,t];obtain t|t:=ubS v2 (by decide) 342;linarith only[ζ,y,h.bi,u5,un,u0,l,j,v4,d,u4,t];linarith only[ζ,y,m,h.bi,u5,un,u0,l,n,j,u1,t]
    ·linarith only[ζ,m,u3,h.b0,h.so,un,ut,lm,la,o,l,j,v0]
    ·obtain u8|u8:=step53 w 4096;obtain s|s:=ubS v2 (by decide) 1023;linarith only[m,u9,v3,h.q.ha,lm,j,s];obtain x|x:=ubV hb0 (by decide) 7;linarith only[ζ,m,u3,u9,h.b0,h.so,un,ut,la,o,j,v0,x];linarith only[ζ,u3,h.bi,h.so,un,ut,l,j,v0,u8,s,x];obtain s|s:=step53 k 2048;obtain x|x:=ubS (ubj a) (by decide) 0;linarith only[u9,v3,ay,ie,lm,o,j,u8,x];obtain d|d:=step53 i 0;linarith only[u9,h.b0,h.so,u8,s,d];obtain u4|u4:=step53 w 4097;linarith only[ζ,m,h.bi,h.so,un,ut,ya,o,l,j,v0,x,d,u4];obtain u2|u2:=step53 r 2049;linarith only[u9,v3,ie,lm,o,j,u4,u2];linarith only[ζ,m,u9,h.so,un,ut,u0,j,v0,s,d,u2];obtain x|x:=step53 r 2050;obtain d|d:=ubS v2 (by decide) 1024;linarith only[ζ,m,h.bi,un,ut,lm,o,l,j,v0,u8,s,d];linarith only[ζ,u3,h.bi,un,ut,u0,l,j,v0,s,x,d];obtain d|d:=step53 w 4098;linarith only[ζ,m,u3,h.bi,un,ut,l,j,v0,s,x,d];linarith only[ζ,m,u3,h.bi,h.so,un,ut,u0,l,j,v0,d]
    ·linarith only[ζ,m,u3,h.b0,h.so,un,ut,cm,lm,la,o,l,v0]
  ·obtain n|n:=ubV hb0 (by decide) 2;linarith only[ζ,m,u3,h.b0,h.so,u5,un,cm,hg,o,l,v6,n];rcases h.bucket hg with j|⟨j,v0⟩|⟨j,v0⟩|⟨j,v0⟩;linarith only[ζ,y,m,u3,h.bi,u5,un,o,high.w2,l,v6,n,j];linarith only[ζ,m,u3,h.bi,h.so,u5,un,o,high.w2,l,v6,j,v0];linarith only[ζ,m,u3,h.bi,h.so,u5,un,o,high.w2,l,v6,j,v0];linarith only[ζ,m,u3,h.bi,h.so,u5,un,cm,o,high.w2,l,v6,v0]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay71PriceProofE6463x98

section ProofsLocalPay72PriceProofE6463x494tr1
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def Cu:List FQ.C:=[⟨[Xk2,X3,X5,X6,Xe,X4,X8,X1e,X2,X1w,X1z,Xe2,Xh,X1mi],[2,qA4,20576137976,40000003120,15144033614,qD1,7063275065,20224151788,2431456547,9711936292,qB2,400,39999997520,10979228524]⟩,⟨[Xk2,X3,X5,Xd,X6,X4,X8,X8j,X2,X6z,X1z,Xe2,Xh,X16,X2i9],[8,55923307264,124101348192,354837704916,220576146936,2995980018,16449404937,5080118174,21529521511,5080118174,18989462424,1600,84183501102,281537566624,56403565640]⟩,⟨[Xk2,X5,Xd,X6,Xe,X4,Xk,X1z,Xuj,Xe2,Xh,X9a,X1p,X52,Xt5],[5,146104577326,30736367284,44983799786,22491900393,5047561370,11036534595,11868414015,34952067040,105336459696,84631810158,35192195828,-35192195828,23736829030,qF4]⟩,⟨[Xk2,X3,X9,X1,X6,Xk,X20,Xh,X64,X1p,X6f,X52,Xem,Xg4,X80],[1,qN0,2778556863,7735078318,27572018367,4226331467,qN1,39999997000,22227673533,74104264772,2807698047,709316710,24700632098,70528627400,qF9]⟩,⟨[Xk2,X5,Xd,X6,X4,Xk,X1z,X20,Xh,X64,X9a,X1p,X52,X1f1,Xke],[6,qI0,37999090774,111307470786,qE6,13243841514,8331114225,5910982593,121522020035,qF4,qI1,qI2,28484194836,-13980829616,-41942480448]⟩,⟨[Xk2,X5,Xd,X6,X4,Xk,X1z,X20,Xh,X64,X9a,X1p,X52,Xoz,Xfk],[6,qI0,37999090774,111307470786,qE6,13243841514,8331114225,5910982593,121522020035,qF4,qI1,qI2,28484194836,-2800,qA4]⟩,⟨[Xk2,X5,Xd,X6,Xe,X4,Xk,X1z,Xuj,Xh,X64,X9a,X1p,X52,Xfm],[6,qI0,43910073367,117218453379,5910982593,qE6,13243841514,qE4,27961650832,qN7,qF4,21151337115,qI2,28484194836,13980829616]⟩,⟨[Xk2,X3,X5,Xd,Xe,X4,X20,Xe2,Xh,X1p,X2d,X41,Xli,X80,Xt5],[50,349520670400,4347381615364,138141659629,1378600918350,10387615893,118684140150,703843926560,694836132335,-351921958280,77016299072,36508743420,671046087465,40087997807,351321631310]⟩,⟨[Xk2,X3,X9,X6,Xr,X20,Xh,X64,X1p,X6f,X2d,X41,X80,Xg4,Xem],[1,qN0,10513635181,27572018367,7735078318,qN1,32264918682,22227673533,74104264772,2807698047,709316710,10542776365,qF9,70528627400,24700632098]⟩,⟨[Xk2,X5,X6,Xe,X4,X20,Xh,X64,X1p,X2d,X41,Xli,X80,X1f1,Xke],[78,5045436854037,497579066782,1653038365844,13680546890,185147258634,1553283156661,456718120703,1095186979614,110048890940,82194978766,785421693539,qI3,-181750785008,-545252245824]⟩,⟨[Xk2,X5,X6,Xe,X4,X20,Xh,X64,X1p,X2d,X41,Xli,X80,Xoz,Xfk],[78,5045436854037,497579066782,1653038365844,13680546890,185147258634,1553283156661,456718120703,1095186979614,110048890940,82194978766,785421693539,qI3,-36400,181750748608]⟩,⟨[Xk2,X5,X6,Xe,X4,X20,Xuj,Xh,X64,X1p,X2d,X41,Xli,X80,Xfm],[78,5045436854037,497579066782,1653038365844,13680546890,185147258634,363501460816,1553283156661,456718120703,1095186979614,110048890940,82194978766,785421693539,qI3,181750785008]⟩,⟨[Xk2,X3,X5,Xd,X6,Xe,X4,X8,X2,X1z,Xe2,Xh,X9a,X1p,Xt5],[10,69904134080,292209154652,61472734568,89967599572,44983800786,10095122740,11036534595,36437123465,23736828030,140768785312,169263620316,70384391656,-70384391656,70264326262]⟩,⟨[Xk2,X3,Xc,X6,X8,X2,X1z,X1p,Xkc,Xll,Xg4,Xi,X6q,Xem,X4b0],[2,qA4,7796163835,qB9,qB0,qB1,qB2,27572018567,27572015567,3000,qB9,79999991000,32652136741,9020773236,qD1]⟩,⟨[Xk2,X3,Xd,X0,X6,X8,X8j,X2,X1z,Xh,X1p,Xg4,Xi,X26y,Xt5],[4,27961653632,81589769416,1042069078,110288073468,4414613838,4038049096,14574849386,9494731212,43589740560,2995980018,5991959236,34820478024,qN8,43680598845]⟩,⟨[Xk2,X3,X1,X5,X6,X8,X2,X20,Xh,X1p,Xp8,Xg4,X9k,X1en,Xem],[2,qA4,133125019626,95524535134,qB9,qB0,qB1,85429405354,175524529134,95524528094,qF9,191049055788,qN8,80682039748,29211018716]⟩]
private theorem Kc:FQ.allOk 14 Cu=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCgx:EvenRules53 256 ⟨27572021367,3000,-39999997000,9020773236,21091304418,-30112077254,-18551245331,2373682803,6990413408,40000000120,1009512274,200,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have s:=h.pay.pos
  have x:=h.pay.pole.1
  have y:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  refine LB fun ζ=>?_
  rcases cost with l|l|l;rcases h.ucJ with ⟨o,m⟩|⟨o,m⟩|⟨o,m,t,u0⟩|⟨o,m,t,u0⟩|⟨o,m,t,u0⟩|⟨o,m,t,u0⟩|⟨o,m,t,u0⟩;obtain j|j:=h.byT74 0;linarith only[ζ,n,y,h.bi,h.so,s,av,ay,ez,ezr,az,l,o,j];linarith only[ζ,n,y,h.bi,h.so,s,un,yn,ez,ezr,erz,l,j];obtain j|j:=step53 r 0;obtain d|d:=step53 k (-1);linarith only[ζ,n,h.q.he.1,y,h.q.hr,h.so,s,x,ut,ay,ez,l,m,d];linarith only[ζ,n,h.q.hi,h.bi,s,x,re,un,yn,ezr,l,j,d];obtain d|d:=ubS (ubj a) (by decide) 0;linarith only[ζ,n,y,h.bi,s,x,ut,ay,ez,erz,l,m,j,d];obtain u1|u1:=step53 e 0;obtain u2|u2:=h.byR74 0;linarith only[j,u1,u2];linarith only[ζ,n,y,h.q.hv.2,h.bi,h.so,s,x,ut,ay,l,m,u1,u2];linarith only[ζ,n,y,h.bi,s,x,ut,ez,erz,l,j,d,u1];obtain j|j:=step53 k 0;linarith only[ζ,n,y,h.bi,h.so,s,x,ut,ay,ez,l,m,t,j];linarith only[ζ,n,h.q.he.2,h.bi,s,x,ut,ay,ez,erz,l,m,t,j];obtain j|j:=step53 k 0;linarith only[ζ,n,y,h.bi,h.so,s,x,ut,ay,ez,l,m,t,j];linarith only[ζ,n,y,h.bi,s,x,ut,ay,ez,erz,l,m,t,j];obtain j|j:=step53 k 0;linarith only[ζ,n,y,h.bi,h.so,s,x,ut,ay,ez,l,m,t,j];linarith only[ζ,n,h.q.he.2,h.bi,s,x,ut,ay,ez,erz,l,m,t,j];obtain j|j:=step53 k 0;linarith only[ζ,n,y,h.bi,h.so,s,x,ut,ay,ez,l,m,t,j];linarith only[ζ,n,h.bi,h.so,x,ut,ay,ez,erz,l,m,t,u0,j];linarith only[ζ,n,y,h.bi,h.so,s,x,ut,ay,ez,l,m,t,u0];linarith only[ζ,n,y,h.q.hv.2,h.bi,h.pay.floor,um,ut,ay,rb,ez,az,hz.hw,l];linarith only[ζ,n,h.q.he.2,y,h.bi,h.so,s,x,ut,yn,ez,kwz,l]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain j|j:=ubV hb0 (by decide) 0;exact LB fun ζ=>q0 Kc 0 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 re ut uk yn hg ie j;exact LB fun ζ=>q0 Kc 1 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.pay.pos h.pay.pole.1 h.pay.floor ut av yn hg ie hw j
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have x:=h.pay.pole.1
  have y:=h.q.hv.1
  have o:=h.q.hv.2
  have d:=h.q.hc
  have u0:=h.q.he.2
  have u1:=h.pay.pos
  have v5:=h.q.hi
  have v6:=high.w5
  have y3:=h.q.ha
  have y4:=h.q.hp
  have y6:=h.pay.floor
  have y7:=high.w2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  refine LB fun ζ=>?_
  rcases h.ubv high.toHigh53 with ⟨u7,t⟩|⟨u7,t,v1,u9⟩|⟨u7,t,v1,u9⟩|⟨u7,t,v1,u9,w6⟩|⟨u7,t,v1,u9,w6⟩
  ·rcases h.uCases with m|⟨m,w1,y2,w7,w8⟩;obtain l|l:=h.byT74 0;linarith only[u7,m,l];obtain s|s:=ubV hb0 (by decide) 2;linarith only[ζ,y,o,h.bi,h.so,u1,un,yn,cm,hg,ie,la,j,l,s];rcases h.bucket hg with n|⟨n,u3⟩|⟨n,u3⟩|⟨n,u3⟩;rcases h.cash67 with u2|⟨u2,v8⟩;exact FQ.f1 Y8 0 u7 u2;linarith only[ζ,d,h.q.he.1,v5,h.bi,un,ay,ie,lm,j,v6,l,s,n,v8];linarith only[ζ,y,o,h.bi,u1,un,yn,ay,ie,lm,la,j,l,n,u3];linarith only[ζ,y,o,h.bi,u1,un,yn,ay,ie,lm,la,j,l,n,u3];linarith only[ζ,y,o,h.bi,h.so,u1,un,yn,cm,ie,lm,la,j,l,u3];rcases h.cash67 with l|⟨l,v2⟩;exact FQ.f1 Y8 0 u7 l;obtain s|s:=ubS y4 (by decide) 85;linarith only[u0,y,o,hg,lm,y2,s];rcases h.bucket hg with n|⟨n,u3⟩|⟨n,u3⟩|⟨n,u3⟩;obtain u2|u2:=ubV hb0 (by decide) 2;linarith only[ζ,d,y,o,h.so,u1,ay,hg,ie,j,u7,m,y2,v2,u2];linarith only[ζ,d,h.q.he.1,h.bi,uv,ay,ie,lm,j,v6,u7,m,v2,n,u2];linarith only[ζ,y,h.bi,h.so,u1,ay,ie,lm,j,u7,m,y2,v2,n,u3];linarith only[ζ,y,h.bi,h.so,u1,ay,ie,lm,j,u7,m,y2,v2,n,u3];linarith only[ζ,y,h.bi,h.so,u1,ay,cm,ie,lm,j,u7,m,y2,v2,u3]
  ·obtain m|m:=ubS y4 (by decide) 84;linarith only[u0,y,o,y3,hg,lm,m];rcases h.bucket hg with l|⟨l,v2⟩|⟨l,v2⟩|⟨l,v2⟩;rcases h.vCases with s|⟨s,u5,w9,k0,k1,w3⟩;obtain n|n:=step53 k 170;obtain u2|u2:=ubV hb0 (by decide) 2;linarith only[ζ,d,y,o,h.bi,h.so,u1,x,ut,yn,hg,ie,la,j,u2];linarith only[j,t,m,l,n,u2];obtain u2|u2:=step53 r 170;linarith only[y3,hg,j,t,m,u2];obtain v0|v0:=ubS y4 (by decide) 85;obtain u8|u8:=ubV hb0 (by decide) 2;linarith only[u0,y3,hg,j,n,v0,u8];obtain u4|u4:=step53 p 798;linarith only[u0,y,o,j,t,u9,l,v0,u8,u4];linarith only[ζ,d,u0,h.bi,x,ut,yn,j,t,v1,l,s,u2,u8,u4];obtain u8|u8:=ubS (ubj a) (by decide) 0;obtain u4|u4:=ubV hb0 (by decide) 2;linarith only[ζ,d,o,y3,h.bi,x,y6,ut,yn,ie,j,l,s,n,u4];linarith only[ζ,d,v5,y,h.bi,x,ut,ay,ie,j,u9,l,v0,u8,u4];obtain u4|u4:=ubV hb0 (by decide) 2;linarith only[ζ,d,o,h.bi,x,y6,ut,ya,ie,j,l,s,n,u8,u4];linarith only[ζ,d,o,h.bi,x,ut,ay,ie,j,t,u9,l,s,v0,u4];obtain n|n:=ubV hb0 (by decide) 2;linarith only[ζ,d,o,h.bi,h.so,u1,x,yn,hg,ie,j,s,u5,w3,n];linarith only[ζ,d,o,h.bi,x,yn,ie,j,y7,u9,l,s,u5,w3,n];linarith only[ζ,o,y3,h.bi,u1,x,ut,yn,ie,la,j,y7,t,l,v2];obtain s|s:=ubS y4 (by decide) 255;linarith only[u0,y,o,y3,lm,l,s];linarith only[ζ,y3,h.bi,h.so,u1,x,ut,yn,ie,j,y7,t,l,v2,s];linarith only[ζ,y,h.bi,u1,x,ut,yn,cm,ie,la,j,y7,t,v1,v2]
  ·rcases h.vCases with m|⟨m,w1,y2,w7,w8,k2⟩;obtain l|l:=step53 b 0;obtain s|s:=step53 w 341;obtain n|n:=ubV hb0 (by decide) 2;linarith only[u0,v5,y,h.b0,h.so,hg,j,v1,s,n];linarith only[ζ,u0,v5,y3,x,ut,yn,cm,hg,j,u9,m,l,s,n];rcases h.bucket hg with n|⟨n,u3⟩|⟨n,u3⟩|⟨n,u3⟩;rcases h.ueM high.toHigh53 with ⟨u2,v8⟩|u2|⟨u2,v8,w4,v7⟩|⟨u2,v8,w4,v7⟩;exact FQ.f1 Y8 1 u7 u2;linarith only[u0,lm,j,t,m,s,n,u2];obtain v0|v0:=ubV hb0 (by decide) 2;linarith only[ζ,d,u0,y,h.b0,h.so,x,y6,ut,ay,hg,j,t,v1,v0];linarith only[ζ,d,u0,x,ut,ay,j,t,m,l,n,v8,w4,v7,v0];obtain v0|v0:=ubS (ubj a) (by decide) 0;linarith only[ay,v8,v0];obtain u8|u8:=ubS y4 (by decide) 85;linarith only[u0,hg,lm,t,m,v8,u8];obtain u4|u4:=step53 k 171;obtain v9|v9:=ubV hb0 (by decide) 2;linarith only[u0,y,o,h.b0,h.so,hg,j,v1,u4,v9];linarith only[y,o,v6,t,n,u8,u4,v9];obtain v9|v9:=ubS (ubj a) (by decide) 1;obtain u6|u6:=ubV hb0 (by decide) 2;linarith only[u0,v5,h.b0,h.so,ay,v1,s,u4,v9,u6];linarith only[ζ,d,v5,x,ut,ay,j,t,m,l,n,v7,u8,v9,u6];obtain u6|u6:=ubV hb0 (by decide) 2;linarith only[ζ,d,u0,y,h.b0,h.so,x,y6,ut,ay,hg,j,t,v1,u6];obtain y5|y5:=ubS y4 (by decide) 104;obtain v3|v3:=step53 k 220;obtain v4|v4:=step53 i 0;obtain y0|y0:=step53 a 61;obtain y1|y1:=step53 r 204;obtain y8|y8:=ubS (ubj a) (by decide) 29;obtain y9|y9:=ubS y4 (by decide) 101;obtain w0|w0:=ubS (ubj a) (by decide) 28;linarith only[ζ,d,x,ut,ay,j,v6,t,m,l,n,v7,u6,v4,w0];linarith only[ζ,d,x,ut,ya,j,v6,m,l,n,v7,u6,v4,y9,w0];linarith only[v5,ay,j,t,m,n,u6,v3,y8,y9];linarith only[ζ,d,x,ut,j,v6,t,m,l,n,v7,u6,v4,y1,y8];linarith only[j,n,u6,v3,y0,y1];linarith only[j,v6,t,m,n,u6,v3,v4,y0];exact FQ.f3 Yt 0 u0 t m v4;obtain v4|v4:=step53 w 372;obtain y0|y0:=step53 p 324;linarith only[ζ,d,u0,x,ut,ay,hg,j,m,l,v7,u6,v3,v4,y0];obtain y1|y1:=step53 a 68;linarith only[ζ,d,u0,x,ut,ay,j,v6,t,m,l,n,v7,v3,y1];linarith only[ζ,d,v5,x,ut,ay,hg,j,m,l,y5,v3,v4,y0,y1];linarith only[u0,v6,t,m,n,y5,v4];obtain v3|v3:=step53 i 0;linarith only[ζ,d,x,y6,ut,ay,j,v6,t,m,l,n,u6,y5,v3];exact FQ.f3 Yt 0 u0 t m v3;linarith only[ζ,v5,h.so,u1,x,ut,yn,lm,la,j,t,m,l,n,u3];linarith only[ζ,v5,h.so,u1,x,ut,yn,lm,la,j,t,m,l,n,u3];linarith only[ζ,v5,h.so,u1,x,ut,yn,cm,lm,la,j,t,m,l,u3];exact FQ.f4 Y1i 0 u0 h.bi t m l;linarith only[u0,v5,y7,v1,m,w1]
  ·obtain m|m:=ubS (ubj a) (by decide) 0;linarith only[y,ay,ie,lm,j,t,m];obtain l|l:=ubV hb0 (by decide) 2;linarith only[ζ,y,o,h.b0,h.so,x,ut,ay,cm,hg,ie,j,t,u9,l];rcases h.bucket hg with s|⟨s,u5⟩|⟨s,u5⟩|⟨s,u5⟩;linarith only[ζ,d,y,o,h.bi,x,ut,ay,ie,lm,j,v6,u9,l,s];linarith only[ζ,y,o,h.bi,h.so,u1,x,ut,ya,ie,lm,j,m,s,u5];linarith only[ζ,y,o,h.bi,h.so,u1,x,ut,ya,ie,lm,j,m,s,u5];linarith only[ζ,y,o,h.bi,h.so,u1,x,ut,ya,cm,ie,lm,j,m,u5]
  ·obtain m|m:=ubS (ubj a) (by decide) 0;linarith only[y,ay,ie,lm,j,t,m];obtain l|l:=ubV hb0 (by decide) 2;linarith only[ζ,u0,y,h.b0,h.so,x,ut,ay,cm,hg,ie,j,t,u9,l];rcases h.bucket hg with s|⟨s,u5⟩|⟨s,u5⟩|⟨s,u5⟩;linarith only[ζ,d,y,o,h.bi,x,ut,ay,ie,lm,j,v6,u9,l,s];linarith only[ζ,y,o,h.bi,h.so,u1,x,ut,ya,ie,lm,j,m,s,u5];linarith only[ζ,y,o,h.bi,h.so,u1,x,ut,ya,ie,lm,j,m,s,u5];linarith only[ζ,y,o,h.bi,h.so,u1,x,ut,ya,cm,ie,lm,j,m,u5]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay72PriceProofE6463x494tr1
