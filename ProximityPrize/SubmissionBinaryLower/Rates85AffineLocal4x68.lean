import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85Ledger65_s4_joint_01
import ProximityPrize.SubmissionBinaryLower.Rates85LongDueShort70
import ProximityPrize.SubmissionBinaryLower.Rates85MoreEdge72row1_72315
import ProximityPrize.SubmissionBinaryLower.Rates85MoreEdge72row2_72046
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
import ProximityPrize.SubmissionBinaryLower.Rates85TZThree66
set_option Elab.async false
set_option linter.all false
noncomputable section
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower
open AP73
@[reducible] private noncomputable def c9:List FQ.C:=[pc73 [xtE,Gj,CQ,AH,A7,A4,AJ,Gk,G5] [-1,1,2,43,2,51,1,1,4],pc73 [Gj,CQ,AH,A7,A4,AJ,xyt,Gk,G5] [1,2,43,2,51,1,1,1,4],pc73 [xtG,xtH] [1,1],pc73 [xyv,xyw] [1,1],pc73 [jx1,xtI] [1,1],pc73 [jk7,Ie,xyx] [4,1,1],pc73 [jk7,Ie,xyy] [4,1,1],pc73 [jk7,Ie,xz0] [4,1,1],pc73 [xtK,D1,Cd,AH,Fj,A7,A4,AX,jLK] [1,-1,2,6,5,2,14,1,2],pc73 [xtL,D1,Cd,AH,Fj,A7,A4,AX,jLK] [1,-1,2,6,5,2,14,1,2],pc73 [xz1,D1,Cd,AH,A7,A4,AX,jLK,xz2] [1,-6,2,6,2,14,6,12,10],pc73 [wG1,GJ,CQ,Kb,A7,A4,wG2,ZO,wG3,wG4] [1,-6,2,6,2,14,12,6,6,16],pc73 [KI,CE,MV,A7,AJ,jcb,xM2] [1,2,1,3,3,4,6],pc73 [KI,CE,A7,jcb,WC,jjz,Ci] [1,3,3,4,3,6,5],pc73 [A2,wG7,wG8] [2,1,1],pc73 [jx9,Ke,jLM,Rf,CE,Jc,A7,xz9] [-3,12,8,4,8,4,12,12],pc73 [xzA,jEu,xtN,jjj,QH,A7,AF,jL9,jQb,xM3,wGB,wGC] [-139,316,584,92,292,292,80,80,8,236,8,32],pc73 [jx9,Ke,jLM,Rf,Jc,A7,wGH,jwU,xM3,jwV] [-1,4,4,1,3,3,2,1,4,1],pc73 [KI,MV,A7,jcb,jwW,wGI,jcL,wGJ] [1,3,3,4,3,2,3,8],pc73 [wGK,Up,wGL,xM4,jD6,wGM] [1,-4,4,8,4,8],pc73 [QI,jwX,CE,jcM,A7,AA,xM5,xM2] [-1,1,3,1,3,5,6,9],pc73 [H8,QI,jWD,CE,xM5,jjz,Ci,Lu] [-5,-1,-1,1,2,3,3,1],pc73 [jx9,Ke,jLM,Rf,SW,C2,xM3,JL] [-3,12,8,4,6,6,12,14],pc73 [xxy,CE,MV,A7,AA,jQd,wGP,wGQ] [1,38,1,39,1,8,4,1],pc73 [wGR,CE,A7,xtS,jQd,xtT,JL] [4,4,4,1,4,4,4],pc73 [xsa,CE,A7,jQd,xzF,xsb,AY,wGS,wGT,jjn] [1,195,195,28,40,12,40,20,3,24],pc73 [xsa,CE,A7,jQd,xzF,xsb,AY,wGU,wGV,jjn] [1,195,195,28,40,12,40,20,3,24],pc73 [wGY,CE,A7,xtS,jQd,xtT,JL] [4,4,4,1,4,4,4],pc73 [wGa,CE,A7,xtS,jQd,xtT,JL] [4,4,4,1,4,4,4],pc73 [xMC,CE,A7,AA,xMD,WG,xL5,jk9,JL] [2,16,16,6,2,5,10,10,4],pc73 [jIE,jLQ,xzO,jWG,QH,A7,AF,jLR,jFD,xzP,xzQ,xzR] [140,180,55,19,21,21,30,60,3,49,12,3],pc73 [jkD,jkE,xta,CE,Jc,A7,jWI,WG,xzw,xzx] [12,24,1,10,21,31,20,4,11,1]]
private theorem k9:FQ.allOk 11 c9=true:=by decide +kernel
@[reducible] private noncomputable def c10:List FQ.C:=[pc73 [jIE,jLQ,jkG,QH,A7,AF,xzy,jWK,jLR,jFD,xzz,xMJ] [1566,145,15,812,812,260,29,319,580,26,104,41],pc73 [jIE,jLQ,jkG,jkH,wA0,QH,A7,jWK,jLR,jFD,xMK,xMJ] [19488,1624,177,203,330,9947,9947,4060,7308,330,1650,507],pc73 [SY,CE,Jc,A7,jWI,jkI,WG,jkB] [8,4,6,10,2,2,5,10],pc73 [jIE,jLQ,jkH,QH,A7,AF,jWK,jLR,jFD,xML,wA6,xMM] [174,-15,35,63,63,8,51,80,4,59,16,4],pc73 [wAA,xtb,wAB,wAC,wAD,ZL,wAE,wAF,wAG,wAH,wAI] [1015,4466,165,812,8120,340,609,170,2233,680,335],pc73 [GK,jkH,jxE,wAK,AF,jFD,xML,xMK,A1,xtc,xMM] [48,5,5,40,2,1,5,4,48,20,1],pc73 [SY,jxE,CE,Jc,A7,jkI,WG,jkB] [8,2,6,4,10,2,5,10],pc73 [jIE,jLQ,jkG,wAR,QH,A7,AF,jWK,jLR,jFD,wAS,wAT] [19488,1624,177,203,9947,9947,3300,4060,7308,330,1320,507],pc73 [SY,CE,Jc,A7,wAU,jkI,WG,jVy] [8,4,6,10,2,2,5,10],pc73 [jxG,XZ,jkC,wAd,jxH,jcL,C2,wAe,Ci] [-10,5,12,10,2,10,5,18,11],pc73 [jkA,jIA,wAi,SW,xMD,WG,C2,wAj,JL] [-2,12,2,10,4,9,10,18,22],pc73 [jIF,SY,wAp,XZ,jcF,C2,Ci,wAq] [8,24,18,5,2,5,11,8],pc73 [jxG,jIA,xtf,U2,xMO,jxH,xMP,Cc,wAr] [8,96,9,49,1,20,36,379,9]]
private theorem k10:FQ.allOk 11 c10=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
end
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
open FQ
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBXv:EvenRules53 64 ⟨852798490,20939660,-907043819,192647041,260892369,-437385501,-273752075,2399376,93980740,923095711,10209092,10122906,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have C:=h.q.hc
  have J:=h.q.hv.1
  have L:=h.bi
  have P:=h.so
  have Q:=h.q.hv.2
  have S:=h.q.he.2
  have d:=h.q.he.1
  have n:=h.q.hi
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with F|F|F
  ·rcases h.ucJ with ⟨V,M⟩|⟨V,M⟩|⟨V,M,R,U⟩|⟨V,M,R,U⟩|⟨V,M,R,U⟩|⟨V,M,R,U⟩|⟨V,M,R,U⟩
   ·obtain E|E:=h.byT74 0;linarith only[F,ezr,ez,P,av,C,B,J,V,az,E,L,ay,ζ];obtain D|D:=step53 r 0;obtain G|G:=step53 k (-1);linarith only[F,ez,P,yn,C,B,J,h.q.hr,un,d,E,G,ζ];linarith only[F,ezr,G,yn,n,C,B,un,d,E,L,D,ζ];obtain G|G:=step53 e 0;obtain W|W:=h.byR74 0;linarith only[D,W,G];linarith only[F,P,Q,C,B,J,un,W,E,az,L,G,ay,ζ];linarith only[F,ez,G,P,erz,C,B,J,un,E,az,L,ay,ζ]
   ·obtain E|E:=step53 r 0
    ·obtain D|D:=step53 k (-1);linarith only[F,ez,P,A,C,B,J,h.q.hr,un,d,D,M,ay,ζ];linarith only[F,ezr,D,yn,n,A,C,B,un,d,L,E,ζ]
    ·rcases ubS (show (a-a%2)%2=0 by clear * - a;omega) (by decide) (0) with D|D
     ·linarith only[F,ezr,E,P,erz,A,C,B,un,D,L,M,ay,ζ]
     ·obtain G|G:=step53 e 0;obtain W|W:=h.byR74 0;linarith only[E,W,G];linarith only[F,P,Q,A,C,B,J,un,W,L,M,G,ay,ζ];linarith only[F,ez,G,P,erz,A,C,B,J,un,L,M,ay,ζ]
   ·obtain E|E:=step53 k 0
    ·linarith only[F,ez,P,M,R,A,C,B,J,un,L,E,ay,ζ]
    ·rcases h.vCases with D|⟨D,f,g,j,l,m⟩
     ·rcases ubS (show (a-a%2)%2=0 by clear * - a;omega) (by decide) (1) with G|G
      ·linarith only[F,E,n,A,C,B,un,az,G,L,D,S,ay,ζ]
      ·linarith only[F,ez,E,P,A,C,B,un,G,L,D,S,ζ]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv D
      linarith only[D,ve,Q,yn,A,C,B,un,vr,kz,L,vw,ζ]
   ·obtain E|E:=step53 k 0
    ·linarith only[F,ez,P,M,R,A,C,B,J,un,L,E,ay,ζ]
    ·rcases h.vCases with D|⟨D,f,g,j,l,m⟩
     ·rcases ubS (show (a-a%2)%2=0 by clear * - a;omega) (by decide) (1) with G|G
      ·linarith only[F,ez,E,erz,A,C,B,un,az,G,L,D,ay,ζ]
      ·linarith only[F,ez,E,P,erz,A,C,B,un,G,L,D,ζ]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv D
      linarith only[D,ve,Q,yn,A,C,B,un,vr,kz,L,vw,ζ]
   ·obtain E|E:=step53 k 0
    ·linarith only[F,ez,P,M,R,A,C,B,J,un,L,E,ay,ζ]
    ·rcases h.vCases with D|⟨D,f,g,j,l,m⟩
     ·rcases ubS (show (a-a%2)%2=0 by clear * - a;omega) (by decide) (1) with G|G
      ·linarith only[F,E,n,A,C,B,un,az,G,L,D,S,ay,ζ]
      ·linarith only[F,ez,E,P,A,C,B,un,G,L,D,S,ζ]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv D
      linarith only[D,ve,Q,yn,A,C,B,un,vr,kz,L,vw,ζ]
   ·obtain E|E:=step53 k 0
    ·linarith only[F,ez,P,M,R,A,C,B,J,un,L,E,ay,ζ]
    ·rcases h.vCases with D|⟨D,f,g,j,l,m⟩
     ·rcases ubS (show (a-a%2)%2=0 by clear * - a;omega) (by decide) (1) with G|G
      ·linarith only[F,ez,E,M,A,C,un,U,G,L,D,S,ay,ζ]
      ·linarith only[F,ez,E,P,A,C,B,un,G,L,D,S,ζ]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv D
      linarith only[D,ve,f,M,Q,yn,A,C,un,vr,kz,U,L,ζ]
   ·obtain E|E:=step53 a 2;linarith only[F,ez,P,M,Q,R,A,C,un,U,L,ay,E,ζ];obtain D|D:=step53 k 0;linarith only[F,ez,E,P,M,A,C,B,J,un,L,D,ay,ζ];linarith only[F,ez,D,E,P,M,A,C,B,un,U,L,ay,ζ]
  ·linarith only[h.pay.floor,P,Q,erz,A,C,J,un,d,F,az,L,ay,ζ]
  ·linarith only[ez,P,kwz,yn,A,C,B,J,un,F,L,S,ζ]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  linarith only[h.so,ie,ue,yn,h.q.hi,h.pay.pole.1,h.q.hc,h.pay.pos,h.q.hr,un,hg,h.bi,hw,ζ]
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=high.eq
  have B:=h.q.hv.1
  have C:=h.pay.pole.1
  have E:=h.q.hc
  have F:=high.w5
  have J:=h.pay.floor
  have L:=h.q.hv.2
  have Q:=h.q.he.2
  have m:=h.bi
  have s:=h.q.he.1
  have t:=h.q.hi
  have x:=h.pay.pos
  have A1:=h.q.ha
  have A8:=h.so
  have C1:=high.w2
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  obtain f|f:=h.byR74 21
  ·obtain M|M:=step53 k 42;obtain P|P:=ubV hb0 (by decide) 2;linarith only[A,A8,L,h.b0,B,A1,hg,P,f,Q];exact f11 (x8:=0) (x9:=0) (x10:=0) k9 29 lm L B A1 F P f M Q;obtain P|P:=step53 r 42;linarith only[lm,L,ie,B,A1,hg,P];rcases h.vCases with R|⟨R,B4,B6,B7,B8,B9⟩;rcases h.bucket hg with g|⟨g,n⟩|⟨g,n⟩|⟨g,n⟩;rcases h.ueM high.toHigh53 with ⟨l,y⟩|l|⟨l,y,A9,A4⟩|⟨l,y,A9,A4⟩;rcases h.cash67 with W|⟨W,A3⟩;linarith only[l,W];obtain S|S:=h.byT74 1;obtain j|j:=ubV hb0 (by decide) 2;linarith only[A,M,A1,hg,j,f,Q];linarith only[g,A,lm,P,L,E,un,j,A3,S,f,m,R,ay,ζ];obtain j|j:=ubV hb0 (by decide) 2;linarith only[A,M,A1,hg,j,f,Q];obtain U|U:=step53 T 99;obtain D|D:=step53 p 15;linarith only[g,A,lm,P,ie,B,un,j,A3,f,U,D];obtain d|d:=step53 k 52;linarith only[A,g,lm,L,ie,B,j,d];linarith only[g,A,lm,J,P,d,E,un,A3,f,m,U,R,ay,ζ];obtain D|D:=step53 k 52;linarith only[A,g,lm,L,ie,B,j,D];obtain d|d:=h.byT74 25;linarith only[g,A,lm,J,P,D,E,un,A3,d,f,m,R,ay,ζ];linarith only[g,A,lm,J,P,D,L,E,un,d,f,m,R,ay,ζ];rcases h.ubv high.toHigh53 with ⟨W,A3⟩|⟨W,A3,B3,B0⟩|⟨W,A3,B3,B0⟩|⟨W,A3,B3,B0,C0⟩|⟨W,A3,B3,B0,C0⟩;rcases h.cash67 with S|⟨S,B5⟩;linarith only[W,S];obtain j|j:=step53 T 3;obtain U|U:=step53 b 0;obtain D|D:=h.byT74 0;linarith only[av,B,W,D,l];linarith only[un,D,j];obtain D|D:=ubV hb0 (by decide) 2;linarith only[A,M,A1,hg,D,f,Q];linarith only[g,A,U,P,yn,E,un,D,B5,f,m,j,R,l,ζ];obtain U|U:=ubV hb0 (by decide) 2;linarith only[A,M,A1,hg,U,f,Q];linarith only[g,A,J,P,L,yn,E,un,U,B5,f,m,R,l,ζ];obtain S|S:=ubV hb0 (by decide) 2;linarith only[A,M,A1,hg,S,f,Q];linarith only[g,A,P,L,yn,C,E,un,S,B0,f,m,R,l,ζ];obtain S|S:=step53 b 0;obtain j|j:=ubV hb0 (by decide) 2;linarith only[A,M,t,hg,j,B3,R,Q,l];linarith only[g,A,lm,P,yn,t,C,E,un,j,B0,f,S,R,ζ];linarith only[S,A3,m,R,Q];linarith only[A,g,P,A3,f,l];linarith only[A,g,P,A3,f,l];linarith only[A,L,B,y,hg,A9,f,Q];linarith only[lm,L,B,y,hg,f,Q];linarith only[g,lm,L,B,A1,f,Q];linarith only[g,lm,L,B,A1,f,Q];linarith only[lm,L,B,A1,g,f,Q];linarith only[R,A,B4,L,hg,f,Q,C1]
  ·rcases h.bucket hg with M|⟨M,B1⟩|⟨M,B1⟩|⟨M,B1⟩
   ·obtain P|P:=ubV hb0 (by decide) 2
    ·obtain R|R:=h.byR74 25
     ·linarith only[A,ie,la,yn,C,E,x,B,un,A1,hg,P,R,m,ζ]
     ·rcases h.ueM high.toHigh53 with ⟨g,n⟩|g|⟨g,n,A7,A6⟩|⟨g,n,A7,A6⟩
      ·obtain l|l:=h.byT74 0;linarith only[A,A8,ie,av,E,x,B,s,g,hg,P,l,m,ay,ζ];obtain W|W:=step53 k 38;linarith only[A8,ie,yn,E,x,B,un,s,hg,R,l,m,W,ζ];rcases h.vCases with S|⟨S,B5,C4,C5,C2,C6⟩;linarith only[M,A,W,A8,t,E,x,un,s,P,l,m,S,ay,ζ];linarith only[g,C2]
      ·obtain l|l:=step53 k 38;linarith only[A8,ie,yn,E,x,B,un,s,hg,R,ut,m,l,ζ];linarith only[M,A,l,ie,yn,t,C,E,x,un,R,P,m,g,ζ]
      ·rcases ubS (show (a-a%2)%2=0 by clear * - a;omega) (by decide) (0) with l|l
       ·linarith only[n,l,ay]
       ·obtain W|W:=step53 r 52;linarith only[A,A8,ie,h.b0,B,n,hg,R,P,W];obtain S|S:=h.byR74 26;linarith only[M,A,W,A8,L,C,E,x,B,un,P,S,m,ay,ζ];linarith only[M,A,A8,ie,C,E,x,B,un,s,S,P,m,ay,ζ]
      ·linarith only[A,J,A8,L,C,E,B,un,hg,P,A7,m,Q,ay,ζ]
    ·rcases h.vCases with R|⟨R,B4,B6,B7,B8,B9⟩
     ·rcases h.ubv high.toHigh53 with ⟨g,n⟩|⟨g,n,A7,A6⟩|⟨g,n,A7,A6⟩|⟨g,n,A7,A6,C3⟩|⟨g,n,A7,A6,C3⟩
      ·rcases h.cash67 with l|⟨l,y⟩
       ·linarith only[g,l]
       ·rcases ubS (show (a-a%2)%2=0 by clear * - a;omega) (by decide) (1) with W|W
        ·obtain S|S:=step53 k 53;linarith only[A,M,lm,ie,B,f,P,W,S,ay];linarith only[M,A,lm,J,S,ie,E,un,s,y,W,m,R,ay,ζ]
        ·obtain S|S:=h.byR74 22;obtain j|j:=h.byT74 22;obtain U|U:=step53 r 44;linarith only[lm,ie,B,hg,W,f,ya,U];linarith only[M,A,U,ie,E,un,F,P,y,j,S,m,R,ay,ζ];obtain U|U:=step53 p 23;obtain D|D:=step53 a 4;exact f11 (x9:=0) (x10:=0) k9 31 A M J L ie B f P D U;obtain d|d:=step53 p 13;obtain V|V:=step53 T 96;linarith only[M,A,J,ie,B,un,f,F,P,y,V,d];obtain o|o:=h.byT74 24;linarith only[M,A,J,D,V,ie,B,F,P,y,o,d];obtain A2|A2:=step53 k 52;exact f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) k10 2 M L ie B f F P A2;obtain z|z:=step53 w 88;linarith only[A,J,D,A2,ie,E,un,hg,W,o,m,d,R,z,ζ];linarith only[M,z,L,B,F,S,Q];obtain V|V:=step53 T 95;obtain o|o:=h.byT74 23;linarith only[M,A,D,ie,B,un,F,P,y,S,o,U];linarith only[un,o,V];obtain o|o:=step53 k 52;exact f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) k10 2 M L ie B f F P o;obtain A2|A2:=h.byT74 24;obtain z|z:=step53 r 44;linarith only[lm,D,ie,B,hg,f,z];obtain A0|A0:=step53 p 17;exact f11 (x10:=0) k10 4 A M J z o un F y S A2 A0;obtain A5|A5:=step53 b 0;linarith only[A,J,D,z,o,V,E,un,hg,W,F,S,A5,R,ζ];obtain B2|B2:=step53 w 88;exact f11 (x10:=0) k10 5 A5 D z o un y S A2 m B2 U;linarith only[M,B2,L,B,F,S,Q];obtain z|z:=step53 p 15;obtain A0|A0:=step53 w 88;linarith only[A,J,d,D,o,E,un,hg,W,A2,S,m,R,A0,ζ];linarith only[M,A0,L,B,F,S,Q];obtain A0|A0:=step53 r 44;linarith only[lm,D,ie,B,hg,f,A0];obtain A5|A5:=step53 w 88;linarith only[J,z,D,A0,o,E,un,hg,W,A2,S,m,R,A5,ζ];linarith only[M,A5,L,B,F,S,Q];obtain D|D:=step53 r 44;linarith only[lm,ie,B,hg,W,f,ya,D];obtain d|d:=h.byT74 23;obtain V|V:=step53 k 52;exact f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) k10 6 M D L ie B F P V;linarith only[M,A,D,V,E,un,W,F,P,y,d,S,m,R,ζ];obtain V|V:=step53 k 52;exact f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) k10 6 M D L ie B F P V;linarith only[M,A,U,D,V,L,E,un,d,F,S,m,R,ay,ζ];obtain j|j:=step53 p 47;obtain U|U:=step53 a 6;linarith only[M,A,J,ie,E,B,un,S,P,y,m,j,ay,U,ζ];obtain D|D:=step53 T 83;linarith only[M,A,J,U,ie,B,un,F,P,y,D,j];obtain d|d:=step53 p 45;obtain V|V:=step53 k 53;exact f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) k10 8 M L ie B S F P V;linarith only[M,A,J,V,ie,E,un,F,P,y,m,d,R,ay,ζ];obtain V|V:=step53 k 53;exact f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) k10 8 M L ie B S F P V;linarith only[M,A,J,V,D,ie,E,un,F,y,m,j,R,ay,ζ];obtain U|U:=step53 k 53;exact f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) k10 8 M L ie B S F P U;linarith only[M,A,J,U,ie,E,un,s,S,F,y,m,R,ay,ζ]
      ·linarith only[M,A,ie,n,C,E,un,s,f,P,A6,m,R,ay,ζ]
      ·rcases h.ueM high.toHigh53 with ⟨l,y⟩|l|⟨l,y,A9,A4⟩|⟨l,y,A9,A4⟩
       ·linarith only[l,g]
       ·linarith only[A,M,t,n,f,A7,R,l]
       ·linarith only[M,A,t,C,E,un,n,f,P,A9,A4,m,R,ay,ζ]
       ·obtain W|W:=step53 b 0
        ·obtain S|S:=step53 a 18
         ·rcases ubS (show (a-a%2)%2=0 by clear * - a;omega) (by decide) (8) with j|j
          ·obtain U|U:=h.byR74 25
           ·obtain D|D:=step53 a 14
            ·rcases ubS (show (a-a%2)%2=0 by clear * - a;omega) (by decide) (6) with d|d
             ·obtain V|V:=h.byR74 24;obtain o|o:=step53 k 54;linarith only[M,A,t,C,E,un,n,F,P,A4,W,R,o,ay,ζ];linarith only[M,A,o,t,C,E,un,n,F,A4,V,W,R,ay,ζ];linarith only[M,A,t,C,E,un,n,V,P,A4,d,W,R,ay,ζ]
             ·obtain V|V:=step53 r 50;exact f11 (x8:=0) (x9:=0) (x10:=0) k10 9 A n hg d F ya R V Q;linarith only[M,A,V,t,C,E,un,d,P,A4,U,W,R,D,ζ]
            ·obtain d|d:=step53 k 54;exact f11 (x8:=0) (x9:=0) (x10:=0) k10 10 A M D n F P R d Q;obtain V|V:=step53 p 74;linarith only[M,A,d,C,E,un,F,A4,U,W,V,R,Q,ay,ζ];linarith only[A,D,d,V,t,C,E,un,hg,F,U,W,R,ay,ζ]
           ·linarith only[M,A,t,C,E,un,n,U,P,A4,j,W,R,ay,ζ]
          ·obtain U|U:=step53 w 93;linarith only[A,t,C,E,un,n,hg,j,P,A4,ya,W,R,U,ζ];exact f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) k10 11 A M U n F R Q S
         ·obtain j|j:=step53 p 52;obtain U|U:=step53 e 0;linarith only[t,n,R,U];obtain D|D:=step53 i 0;exact f11 (x8:=0) (x9:=0) (x10:=0) k10 12 A M J U S F P D j;linarith only[D,n,R,Q];obtain U|U:=step53 e 0;linarith only[t,n,R,U];obtain D|D:=step53 k 55;linarith only[M,A,U,S,j,C,E,un,F,P,W,R,D,ay,ζ];linarith only[M,A,J,U,S,D,t,C,E,un,F,W,R,ay,ζ]
        ·linarith only[W,n,m,R,Q]
      ·linarith only[M,A,lm,ie,C,E,B,un,s,F,P,A6,m,ay,ζ]
      ·linarith only[M,A,lm,ie,C,E,B,un,s,F,P,A6,m,ay,ζ]
     ·linarith only[M,R,A,B4,J,ie,yn,t,C,E,un,f,P,m,ζ]
   ·linarith only[B1,M,A,lm,A8,ie,yn,C,x,B,un,s,m,C1,ζ]
   ·linarith only[M,A,lm,A8,ie,yn,C,x,B,un,s,B1,m,C1,ζ]
   ·linarith only[A,lm,A8,ie,yn,C,x,B,un,s,B1,cm,m,C1,ζ]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
