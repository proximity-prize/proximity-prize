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
@[reducible] private noncomputable def c9:List FQ.C:=[pc73 [A2,wJo,wJp] [2,1,1],pc73 [xtG,xtH] [1,1],pc73 [xtK,D1,Cd,AH,Fj,A7,A4,AX,jLK] [1,-1,2,6,5,2,14,1,2],pc73 [xtL,D1,Cd,AH,Fj,A7,A4,AX,jLK] [1,-1,2,6,5,2,14,1,2],pc73 [xMC,CE,A7,AA,xMD,WG,xL5,jk9,JL] [2,16,16,6,2,5,10,10,4],pc73 [jIE,jLQ,xzO,jWG,QH,A7,AF,jLR,jFD,xzP,xzQ,xzR] [140,180,55,19,21,21,30,60,3,49,12,3],pc73 [jkD,jkE,xta,CE,Jc,A7,jWI,WG,xzw,xzx] [12,24,1,10,21,31,20,4,11,1],pc73 [jIE,jLQ,jkG,QH,A7,AF,xzy,jWK,jLR,jFD,xzz,xMJ] [1566,145,15,812,812,260,29,319,580,26,104,41],pc73 [jIE,jLQ,jkG,jkH,wA0,QH,A7,jWK,jLR,jFD,xMK,xMJ] [19488,1624,177,203,330,9947,9947,4060,7308,330,1650,507],pc73 [jkD,jkE,xta,CE,Jc,A7,jWI,wCY,WG,wKe] [5,54,5,182,28,210,1,11,20,5],pc73 [SY,CE,Jc,A7,jWI,jkI,WG,jkB] [8,4,6,10,2,2,5,10],pc73 [jIE,jLQ,jkH,QH,A7,AF,jWK,jLR,jFD,xML,wA6,xMM] [174,-15,35,63,63,8,51,80,4,59,16,4],pc73 [wAA,xtb,wAB,wAC,wAD,ZL,wAE,wAF,wAG,wAH,wAI] [1015,4466,165,812,8120,340,609,170,2233,680,335],pc73 [GK,jkH,jxE,wAK,AF,jFD,xML,xMK,A1,xtc,xMM] [48,5,5,40,2,1,5,4,48,20,1],pc73 [SY,jxE,CE,Jc,A7,jkI,WG,jkB] [8,2,6,4,10,2,5,10],pc73 [jIE,jLQ,jkG,wAR,QH,A7,AF,jWK,jLR,jFD,wAS,wAT] [19488,1624,177,203,9947,9947,3300,4060,7308,330,1320,507],pc73 [SY,CE,Jc,A7,wAU,jkI,WG,jVy] [8,4,6,10,2,2,5,10],pc73 [jxG,XZ,jkC,wAd,jxH,jcL,C2,wAe,Ci] [-10,5,12,10,2,10,5,18,11],pc73 [jkA,jIA,wAi,SW,xMD,WG,C2,wAj,JL] [-2,12,2,10,4,9,10,18,22],pc73 [jkD,jkE,wKi,wCY,wKj,wKk,Cc,C2,JL,wKl] [-10,4,40,6,1,34,32,20,62,2],pc73 [jIF,SY,wAp,XZ,jcF,C2,Ci,wAq] [8,24,18,5,2,5,11,8],pc73 [jxG,jIA,xtf,U2,xMO,jxH,xMP,Cc,wAr] [8,96,9,49,1,20,36,379,9],pc73 [jxG,jIA,xtf,U2,xMO,jxH,xMP,Cc,wKm] [8,96,9,49,1,20,36,379,9],pc73 [jIF,SY,U2,xMO,jcF,xMP,Cc,wKn] [-2,12,8,2,4,9,20,18],pc73 [jD5,xt4,CE,jjh,A7,wL7,jVx,wL8,JL,wL9] [25,50,42,15,42,10,1,5,20,2]]
private theorem k9:FQ.allOk 11 c9=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
end
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
open FQ
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBXw:Rules53 .f 1024 ⟨1507417512,1251296145,-1715467362,342288099,1065687217,-718932668,-45326947,0,338442508,300850424,28534339,42612462,-795262416,4394152,57799392,0,18802362⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=h.q.he.1
  have B:=h.q.hc
  have C:=h.q.hL
  have D:=h.q.hr
  have F:=h.q.hv.2
  have M:=h.limit
  have P:=h.cz
  have Q:=h.bi
  have S:=h.pay.pole.1
  have V:=h.q.hv.1
  have d:=h.q.hi
  have l:=hz.hw
  have t:=h.pay.floor
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change udL _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -1024 ∨ 0≤4*(k-r+w):=by clear A B C D F M P Q S V d l t ζ;omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[ezr,erz,ue,d,S,P,l0,y0,un,B,h.pay.pos,kz,ur,Q,ζ]
  ·rcases h.noGPay with s|⟨s,A1⟩|s
   ·linarith only[s,h.so,F,h.b0,V,A,t0,az,l]
   ·rcases h.cash67 with J|⟨J,W⟩;linarith only[s,J];obtain R|R:=h.byT74 514;obtain G|G:=step53 w 0;obtain E|E:=step53 T 2049;obtain n|n:=h.byT74 512;linarith only[ezr,C,d,P,h.q.ha,D,un,A,B,t0,y0,W,n,Q,G,ζ];exact f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) k9 0 un n E;obtain n|n:=h.byT74 512;linarith only[ezr,E,av,C,d,P,V,A,B,t0,y0,W,n,Q,G,ζ];linarith only[t,ezr,C,d,P,h.q.ha,D,un,A,B,y0,n,W,Q,G,ζ];rcases h.uCases with E|⟨E,g,A2,A3,A4⟩;linarith only[ezr,G,erz,C,P,A,B,t0,y0,W,az,R,Q,E,l,ζ];linarith only[t,ezr,F,C,P,V,A,B,E,t0,y0,W,az,Q,l,ζ];linarith only[t,ezr,F,erz,C,P,D,A,B,y0,R,W,az,Q,l,ζ]
   ·rcases h.ucJ with ⟨J,W⟩|⟨J,W⟩|⟨J,W,o,U⟩|⟨J,W,o,U⟩|⟨J,W,o,U⟩|⟨J,W,o,U⟩|⟨J,W,o,U⟩
    ·rcases h.cash67 with R|⟨R,f⟩;linarith only[J,R];linarith only[ezr,F,av,erz,C,P,D,A,B,t0,y0,f,s,Q,l,ζ]
    ·linarith only[ezr,ez,C,S,P,D,un,A,B,t0,y0,s,Q,M,W,ζ]
    ·rcases h.ucM with R|R|R|R|⟨R,f⟩|R|R|R;linarith only[R,J];linarith only[W,R];linarith only[ezr,o,erz,C,S,P,un,A,B,t0,y0,U,Q,R,l,ζ];linarith only[F,erz,C,R,P,V,D,A,B,t0,y0,ut,Q,J,M,ζ];linarith only[ezr,erz,C,f,R,S,P,D,un,A,B,t0,y0,Q,M,ζ];linarith only[F,o,erz,C,R,P,V,D,A,B,t0,y0,ut,Q,J,ζ];linarith only[ezr,F,erz,C,R,P,D,A,B,t0,y0,ut,Q,J,M,ζ];linarith only[ezr,F,erz,C,R,P,D,A,B,t0,y0,ut,Q,J,M,ζ]
    ·rcases h.zero67 with R|R|R|⟨R,f⟩|R|R|R;linarith only[R,J];linarith only[W,R];rcases h.ucM with G|G|G|G|⟨G,j⟩|G|G|G;linarith only[G,J];linarith only[W,G];linarith only[erz,C,R,P,V,D,A,B,t0,y0,ut,U,Q,J,G,ζ];linarith only[F,erz,C,G,P,V,D,A,B,t0,y0,ut,Q,J,M,ζ];linarith only[ezr,erz,C,j,G,S,P,D,un,A,B,t0,y0,Q,M,ζ];linarith only[ezr,ez,C,G,S,P,D,un,A,B,t0,y0,U,Q,l,ζ];linarith only[ezr,F,erz,C,G,P,D,A,B,t0,y0,ut,Q,J,M,ζ];linarith only[ezr,F,erz,C,G,P,D,A,B,t0,y0,ut,Q,J,M,ζ];rcases h.ucM with G|G|G|G|⟨G,j⟩|G|G|G;linarith only[G,J];linarith only[W,G];linarith only[ezr,erz,C,f,P,D,A,B,t0,y0,ut,U,Q,J,G,ζ];linarith only[F,erz,C,G,P,V,D,A,B,t0,y0,ut,Q,J,M,ζ];linarith only[ezr,ez,erz,C,j,P,D,A,B,t0,y0,ut,Q,J,M,ζ];linarith only[ezr,ez,erz,C,G,P,D,A,B,t0,y0,ut,U,Q,J,ζ];linarith only[ezr,ez,erz,C,G,P,D,A,B,t0,y0,ut,Q,J,M,ζ];linarith only[ezr,ez,erz,C,G,P,D,A,B,t0,y0,ut,Q,J,M,ζ];linarith only[ezr,ez,erz,C,R,P,D,A,B,t0,y0,ut,U,Q,J,ζ];rcases h.ucM with G|G|G|G|⟨G,j⟩|G|G|G;linarith only[G,J];linarith only[W,G];linarith only[ezr,erz,C,R,P,D,A,B,t0,y0,ut,U,Q,J,G,ζ];linarith only[F,erz,C,G,P,V,D,A,B,t0,y0,ut,Q,J,M,ζ];linarith only[ezr,ez,erz,C,j,P,D,A,B,t0,y0,ut,Q,J,M,ζ];linarith only[ezr,ez,erz,C,G,P,D,A,B,t0,y0,ut,U,Q,J,ζ];linarith only[ezr,ez,erz,C,G,P,D,A,B,t0,y0,ut,Q,J,M,ζ];linarith only[ezr,ez,erz,C,G,P,D,A,B,t0,y0,ut,Q,J,M,ζ];rcases h.ucM with G|G|G|G|⟨G,j⟩|G|G|G;linarith only[G,J];linarith only[W,G];linarith only[ezr,erz,C,R,P,D,A,B,t0,y0,ut,U,Q,J,G,ζ];linarith only[F,erz,C,G,P,D,A,B,t0,y0,ut,Q,J,M,l,ζ];linarith only[ezr,ez,erz,C,j,P,D,A,B,t0,y0,ut,Q,J,M,ζ];linarith only[ezr,F,erz,C,G,P,D,A,B,t0,y0,ut,U,Q,J,ζ];linarith only[ezr,ez,erz,C,G,P,D,A,B,t0,y0,ut,Q,J,M,ζ];linarith only[ezr,ez,erz,C,G,P,D,A,B,t0,y0,ut,Q,J,M,ζ]
    ·linarith only[F,o,erz,C,P,V,D,A,B,t0,y0,ut,U,Q,J,ζ]
    ·rcases h.vCases with R|⟨R,f,x,y,A0,m⟩
     ·rcases h.zero67 with G|G|G|⟨G,j⟩|G|G|G;linarith only[G,J];linarith only[W,G];rcases h.ucM with E|E|E|E|⟨E,g⟩|E|E|E;linarith only[E,J];linarith only[W,E];linarith only[erz,C,G,P,V,D,A,B,t0,y0,ut,U,Q,J,E,ζ];linarith only[F,erz,C,E,P,V,D,A,B,t0,y0,ut,Q,J,M,ζ];linarith only[C,g,E,P,D,B,t0,y0,ut,Q,J,M,R,re,l,ζ];linarith only[F,erz,C,E,P,D,A,B,t0,y0,ut,U,Q,J,R,ζ];linarith only[F,C,E,P,D,B,t0,y0,ut,Q,J,M,R,re,l,ζ];linarith only[F,erz,C,E,P,D,A,B,t0,y0,ut,Q,J,M,R,ζ];rcases h.ucM with E|E|E|E|⟨E,g⟩|E|E|E;linarith only[E,J];linarith only[W,E];linarith only[erz,C,j,P,D,A,B,t0,y0,ut,U,Q,J,E,R,ζ];linarith only[F,C,E,P,D,B,t0,y0,ut,Q,J,M,R,re,l,ζ];linarith only[F,erz,C,g,P,D,A,B,t0,y0,ut,Q,J,M,R,ζ];linarith only[F,erz,C,E,P,D,A,B,t0,y0,ut,U,Q,J,R,ζ];linarith only[F,erz,C,E,P,D,A,B,t0,y0,ut,Q,J,M,R,ζ];linarith only[F,erz,C,E,P,D,A,B,t0,y0,ut,Q,J,M,R,ζ];linarith only[F,erz,C,G,P,D,A,B,t0,y0,ut,U,Q,J,R,ζ];rcases h.ucM with E|E|E|E|⟨E,g⟩|E|E|E;linarith only[E,J];linarith only[W,E];linarith only[erz,C,G,P,D,A,B,t0,y0,ut,U,Q,J,E,R,ζ];linarith only[F,C,E,P,D,B,t0,y0,ut,Q,J,M,R,re,l,ζ];linarith only[F,erz,C,g,P,D,A,B,t0,y0,ut,Q,J,M,R,ζ];linarith only[F,erz,C,E,P,D,A,B,t0,y0,ut,U,Q,J,R,ζ];linarith only[F,erz,C,E,P,D,A,B,t0,y0,ut,Q,J,M,R,ζ];linarith only[F,erz,C,E,P,D,A,B,t0,y0,ut,Q,J,M,R,ζ];rcases h.ucM with E|E|E|E|⟨E,g⟩|E|E|E;linarith only[E,J];linarith only[W,E];linarith only[erz,C,G,P,D,A,B,t0,y0,ut,U,Q,J,E,R,ζ];linarith only[F,erz,C,E,P,V,D,A,B,t0,y0,ut,Q,J,M,ζ];linarith only[F,erz,C,g,P,D,A,B,t0,y0,ut,Q,J,M,R,ζ];linarith only[F,erz,C,E,P,D,A,B,t0,y0,ut,U,Q,J,R,ζ];linarith only[F,erz,C,E,P,D,A,B,t0,y0,ut,Q,J,M,R,ζ];linarith only[F,erz,C,E,P,D,A,B,t0,y0,ut,Q,J,M,R,ζ]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv R
      rcases h.zero67 with G|G|G|⟨G,j⟩|G|G|G;linarith only[G,J];linarith only[W,G];linarith only[f,R,ve,C,G,d,S,P,B,t0,vr,y0,U,Q,m,ζ];linarith only[f,R,ve,C,j,d,S,P,B,t0,vr,y0,U,Q,m,ζ];linarith only[f,R,ve,C,G,d,S,P,B,t0,vr,y0,U,Q,m,ζ];linarith only[f,R,ve,C,G,d,S,P,B,t0,vr,y0,U,Q,m,ζ];linarith only[f,R,ve,C,G,d,S,P,B,t0,vr,y0,U,Q,m,ζ]
    ·rcases h.vCases with R|⟨R,f,x,y,A0,m⟩
     ·rcases h.zero67 with G|G|G|⟨G,j⟩|G|G|G;linarith only[G,J];linarith only[W,G];rcases h.ucM with E|E|E|E|⟨E,g⟩|E|E|E;linarith only[E,J];linarith only[W,E];linarith only[erz,C,G,P,V,D,A,B,t0,y0,ut,U,Q,J,E,ζ];linarith only[F,erz,C,E,P,V,D,A,B,t0,y0,ut,Q,J,M,ζ];linarith only[erz,C,g,E,P,D,A,B,t0,y0,ut,Q,J,M,R,ζ];linarith only[F,C,E,P,D,B,t0,y0,ut,U,Q,J,R,re,l,ζ];linarith only[F,C,E,P,D,B,t0,y0,ut,Q,J,M,R,re,l,ζ];linarith only[F,erz,C,E,P,D,A,B,t0,y0,ut,Q,J,M,R,ζ];rcases h.ucM with E|E|E|E|⟨E,g⟩|E|E|E;linarith only[E,J];linarith only[W,E];linarith only[erz,C,j,P,D,A,B,t0,y0,ut,U,Q,J,E,R,ζ];linarith only[F,erz,C,E,P,V,D,A,B,t0,y0,ut,Q,J,M,ζ];linarith only[F,erz,C,g,P,D,A,B,t0,y0,ut,Q,J,M,R,ζ];linarith only[F,erz,C,E,P,V,D,A,B,t0,y0,ut,U,Q,J,ζ];linarith only[F,erz,C,E,P,D,A,B,t0,y0,ut,Q,J,M,R,ζ];linarith only[F,erz,C,E,P,D,A,B,t0,y0,ut,Q,J,M,R,ζ];linarith only[F,erz,C,G,P,V,D,A,B,t0,y0,ut,U,Q,J,ζ];rcases h.ucM with E|E|E|E|⟨E,g⟩|E|E|E;linarith only[E,J];linarith only[W,E];linarith only[erz,C,G,P,D,A,B,t0,y0,ut,U,Q,J,E,R,ζ];linarith only[F,C,E,P,D,B,t0,y0,ut,Q,J,M,R,re,l,ζ];linarith only[F,erz,C,g,P,D,A,B,t0,y0,ut,Q,J,M,R,ζ];linarith only[F,erz,C,E,P,V,D,A,B,t0,y0,ut,U,Q,J,ζ];linarith only[F,erz,C,E,P,D,A,B,t0,y0,ut,Q,J,M,R,ζ];linarith only[F,erz,C,E,P,D,A,B,t0,y0,ut,Q,J,M,R,ζ];rcases h.ucM with E|E|E|E|⟨E,g⟩|E|E|E;linarith only[E,J];linarith only[W,E];linarith only[erz,C,G,P,D,A,B,t0,y0,ut,U,Q,J,E,R,ζ];linarith only[F,erz,C,E,P,V,D,A,B,t0,y0,ut,Q,J,M,ζ];linarith only[F,erz,C,g,P,D,A,B,t0,y0,ut,Q,J,M,R,ζ];linarith only[F,erz,C,E,P,V,D,A,B,t0,y0,ut,U,Q,J,ζ];linarith only[F,erz,C,E,P,D,A,B,t0,y0,ut,Q,J,M,R,ζ];linarith only[F,erz,C,E,P,D,A,B,t0,y0,ut,Q,J,M,R,ζ]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv R
      rcases h.zero67 with G|G|G|⟨G,j⟩|G|G|G;linarith only[G,J];linarith only[W,G];linarith only[f,R,ve,C,G,d,S,P,B,t0,vr,y0,U,Q,m,ζ];linarith only[f,R,ve,C,j,d,S,P,B,t0,vr,y0,U,Q,m,ζ];linarith only[f,R,ve,C,G,d,S,P,B,t0,vr,y0,U,Q,m,ζ];linarith only[f,R,ve,C,G,d,S,P,B,t0,vr,y0,U,Q,m,ζ];linarith only[f,R,ve,C,G,d,S,P,B,t0,vr,y0,U,Q,m,ζ]
  ·have tf:4*(k-r+w)≤ -1024:=by clear A B C D F M P Q S V d l t ζ;omega
   linarith only[ez,uv,C,kwz,d,P,B,h.pay.pos,y0,kz,ut,tf,Q,uk,ζ]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=h.pay.pos
  have B:=h.q.he.2
  have E:=h.q.hL
  have R:=h.so
  have S:=h.cz
  have U:=h.pay.pole.1
  have W:=h.q.hi
  have f:=h.q.ha
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨F,C⟩|⟨F,C⟩
  ·rcases h.fix with J|⟨J,Q,d⟩
   ·rcases hf with P|P
    ·rcases more (by clear A B E R S U W f ζ;omega) with D|D
     ·linarith only[R,D,av,E,W,h.b0,U,S,f,un,A,hg,C,P,cm,B,ζ]
     ·linarith only[R,ie,uv,E,U,S,un,A,hg,F,D,C,cm,h.bi,B,ζ]
    ·rcases more (by clear A B E R S U W f ζ;omega) with D|D
     ·linarith only[R,D,av,E,W,h.b0,S,f,A,hg,ut,F,C,cm,J,B,ζ]
     ·linarith only[R,ie,uv,E,U,S,un,A,hg,F,D,C,cm,h.bi,B,ζ]
   ·rcases h.cash67 with P|⟨P,V⟩
    ·linarith only[J,P]
    ·rcases hf with D|D
     ·rcases more (by clear A B E R S U W f ζ;omega) with M|M
      ·linarith only[R,M,av,E,W,h.b0,S,f,A,hg,J,C,D,cm,Q,B,ζ]
      ·linarith only[R,h.q.hv.2,av,E,S,A,hg,J,F,V,M,C,cm,Q,um,B,ζ]
     ·rcases more (by clear A B E R S U W f ζ;omega) with M|M
      ·linarith only[R,M,av,E,W,h.b0,S,f,h.q.hv.1,A,hg,J,F,C,cm,B,ζ]
      ·linarith only[R,h.q.hv.2,av,E,S,A,hg,J,F,V,M,C,cm,Q,um,B,ζ]
  ·linarith only[her,R,ie,uv,E,F,W,S,A,hg,C,ut,cm,h.bi,gr,ζ]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.hi
  have E:=h.q.he.2
  have Q:=h.cz
  have R:=h.q.hc
  have S:=h.so
  have g:=h.bi
  have m:=h.q.hv.2
  have s:=h.q.ha
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain P|P:=h.step hg
  ·specialize eqn P
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨F,J⟩|⟨F,J,f,d⟩|⟨F,J,f,d⟩|⟨F,J,f⟩
   ·rcases nu with C|C;linarith only[hk,S,av,D,A,Q,hL,s,h.q.hv.1,R,B,hg,J,hs,C,F,E,ζ];linarith only[hk,S,m,uv,D,A,Q,hL,R,B,hg,J,C,g,F,E,ζ]
   ·rcases nu with C|C;linarith only[hk,S,av,D,A,Q,s,h.q.hv.1,R,B,hg,d,J,hs,C,F,E,ζ];linarith only[hk,S,m,uv,D,A,Q,R,B,hg,d,J,C,g,F,E,ζ]
   ·rcases nu with C|C;linarith only[hk,S,av,D,A,Q,s,h.q.hv.1,R,B,hg,J,hs,C,d,F,E,ζ];linarith only[hk,S,m,uv,D,A,Q,R,B,hg,J,d,C,g,F,E,ζ]
   ·rcases h.vCases with C|⟨C,x,A0,A1,A2,n⟩
    ·linarith only[P,ue,D,A,Q,h.q.hr,R,B,ur,f,F,h.q.hs,g,C,uk,ζ]
    ·have vr:=hv C
     linarith only[P,C,hk,S,D,A,Q,R,B,vr,f,F,g,n,E,ζ]
  ·have y:=rest (by clear * - P;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with C|C
   ·linarith only[hk,y,S,av,ue,D,A,Q,s,un,B,P,hs,C,cm,lmu,E,ζ]
   ·rcases uca nuq with U|⟨U,j⟩
    ·linarith only[hk,y,S,m,uv,D,A,Q,B,P,C,cm,lmu,g,U,E,ζ]
    ·rcases h.bucket hg with V|⟨V,W⟩|⟨V,W⟩|⟨V,W⟩
     ·exact f11 (x1:=0) (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) k9 1 V P
     ·linarith only[hk,W,y,S,uv,ue,D,Q,B,P,rv,ur,ut,U,j,g,ζ]
     ·rcases h.vCases with l|⟨l,A3,A4,A5,A6,o⟩
      ·linarith only[V,y,ue,D,A,Q,h.q.hr,B,W,ur,U,j,h.q.hs,g,l,uk,ζ]
      ·have vr:=hv l
       linarith only[V,l,hk,y,S,D,A,Q,B,vr,W,U,j,g,o,E,ζ]
     ·linarith only[hk,y,S,uv,ue,D,Q,B,rv,ur,ut,W,U,j,cm,g,ζ]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=h.pay.pole.1
  have B:=high.eq
  have D:=h.q.he.2
  have E:=h.q.hv.1
  have M:=h.pay.pos
  have P:=h.q.hc
  have S:=h.q.hv.2
  have U:=h.cz
  have V:=high.w2
  have d:=h.q.hL
  have j:=h.b0
  have m:=h.q.hi
  have s:=h.pay.floor
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with J|⟨J,g⟩|⟨J,g⟩|⟨J,g⟩
  ·specialize one J
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨C,F,R,n⟩|⟨C,F,R⟩|⟨C,F,R⟩|⟨C,F⟩|⟨C,F,R,n⟩|⟨C,F,R⟩|⟨C,F,R,_⟩|⟨C,F⟩
   ·exact f11 (x8:=0) (x9:=0) (x10:=0) k9 2 C B h.so S hw j E h.q.ha hg
   ·exact f11 (x8:=0) (x9:=0) (x10:=0) k9 3 C B h.so S hw j E h.q.ha hg
   ·linarith only[C,B,av,hw,la,j,A,U,F,E,P,M,hg,R,ut,D,ζ]
   ·obtain Q|Q:=h.byR74 460;linarith only[C,B,av,la,d,j,A,U,h.q.ha,E,P,M,hg,F,Q,D,ζ];linarith only[C,B,h.so,av,d,m,j,A,U,un,P,M,hg,F,Q,D,ζ]
   ·linarith only[C,B,av,la,m,j,A,U,F,E,P,M,hg,n,ut,D,ζ]
   ·linarith only[C,B,av,la,d,m,j,A,U,E,P,M,hg,R,ut,D,ζ]
   ·rcases h.ubv high with ⟨Q,f⟩|⟨Q,f,l,W⟩|⟨Q,f,l,W⟩|⟨Q,f,l,W,t⟩|⟨Q,f,l,W,t⟩;rcases h.cash67 with o|⟨o,x⟩;linarith only[Q,o];linarith only[C,J,B,lm,s,S,ie,av,uv,U,F,P,R,x,h.bi,V,ζ];linarith only[C,J,B,S,U,F,E,P,R,ut,l,W,h.bi,Q,D,V,ζ];linarith only[C,J,B,lm,ie,U,F,P,R,ut,high.w5,W,h.bi,Q,D,V,ζ];linarith only[C,J,B,lm,S,ie,U,F,E,P,R,ut,f,W,h.bi,Q,ζ];linarith only[C,J,B,lm,S,ie,U,F,E,P,R,ut,f,W,h.bi,Q,ζ]
   ·rcases se J C with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[J,B,lm,s,S,av,d,A,U,E,P,y7,C,h.bi,D,V,ζ]
    ·linarith only[J,B,lm,s,S,av,d,A,U,E,P,F,ge8,h.bi,D,V,ζ]
  ·have y:=rest (by clear * - J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[J,B,g,lm,av,la,d,m,j,A,U,M,y,ut,D,V,ζ]
  ·have y:=rest (by clear * - J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[J,B,lm,av,la,d,m,j,A,U,M,y,g,ut,D,V,ζ]
  ·have y:=rest (by clear * - J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[B,lm,av,la,d,m,j,A,U,M,y,ut,J,g,D,V,ζ]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
