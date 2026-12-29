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
@[reducible] private noncomputable def c9:List FQ.C:=[pc73 [jL3,GJ,CQ,AH,A7,A4,A0,jL4,xKm,AY] [1,-6,2,6,2,14,6,12,10,10],pc73 [jL3,GJ,CQ,Kb,A7,A4,A0,jL4,xKn,xKo] [1,-6,2,6,2,14,6,12,6,16],pc73 [xKp,jCv,Jb,SV,jCw,xKq,N3] [1,-6,-6,12,2,10,10],pc73 [jVt,D1,Cd,A7,A4,AX,WB,Cc,xKr] [1,-6,2,2,8,6,12,6,10],pc73 [jVt,D1,Cd,AH,A7,A4,AX,WB,xxJ] [1,-6,2,6,2,14,6,12,10],pc73 [jVt,xxM,Cd,AH,A7,A4,xKr] [1,6,2,6,2,14,4],pc73 [xxN,Up,jQT,jcE,jQU,xrx] [1,-6,-6,12,2,10],pc73 [KI,CE,A7,AJ,SV,jwK,Ci] [1,3,3,3,4,6,5],pc73 [xKt,jD0,xxP,xKu,ZL,jcF,wGm,Cc,wBB] [6,32,1,3,16,6,6,126,3],pc73 [Ke,jD0,Rf,CE,Jc,A7,xMV,wGp] [12,8,4,8,4,12,3,12],pc73 [KI,CE,A7,SV,WC,jQV,Ci] [1,3,3,4,3,6,5],pc73 [Ke,jD0,Rf,SW,xMV,Cc,C2,xtm] [36,24,12,4,9,28,4,36],pc73 [wBE,KI,CE,A7,AJ,wGz,Ci] [-4,1,3,3,3,6,5],pc73 [wH1,GJ,wH2,wH3,CQ,A7,A4,xtq,wBG,jFE] [1,13,26,19,2,2,5,3,9,13],pc73 [wH4,D1,wH5,Cd,A7,A4,jxD,Cc,xto] [-1,-4,-8,8,8,32,4,24,20],pc73 [wBE,KI,CE,A7,WC,wBH,Ci] [-4,1,3,3,3,6,5],pc73 [H8,QI,wH6,jWD,CE,wBH,Ci,Lu] [-5,-1,-2,-1,1,3,3,1],pc73 [KI,CE,MV,A7,AJ,SV,jQa] [1,2,1,3,3,4,6],pc73 [xu9,xuA,wBU,xuB,CE,Jc,A7,xxR] [-3,8,12,4,8,4,12,12],pc73 [wHU,wHV,wHW,wHX,QH,A7,AF,wHY,wHZ,jI8,wHa,wHb] [-139,316,584,92,292,292,80,80,8,236,8,32],pc73 [wHk,xuA,wHl,xuB,Jc,A7,xL9,xtY,jI8,xtZ] [-1,4,4,1,3,3,2,1,4,1],pc73 [KI,MV,A7,SV,jwW,xsQ,jcL,xsR] [1,3,3,4,3,2,3,8],pc73 [wHm,wHn,xsS,wHo,jD6,xLA] [1,-4,4,8,4,8],pc73 [wHp,KI,CE,wHq,A7,AJ,SV,jQa] [-1,1,3,1,3,5,6,9],pc73 [xu9,jD0,wHr,CE,wHs,A7,wHt,wHu,JL,wBB] [-10,50,25,42,15,42,1,5,20,2],pc73 [xu9,xuA,wBU,xuB,SW,C2,jI8,JL] [-3,8,12,4,6,6,12,14],pc73 [jEu,xtb,jjj,QH,A7,AF,jL9,wIN,jQb,xMd,wIO,wIP] [316,584,92,292,292,80,80,139,8,236,8,32],pc73 [Ke,SY,Rf,Jc,A7,xMe,xMd,jFA] [12,8,4,12,12,3,12,8],pc73 [Ke,SY,Rf,CE,Jc,A7,xMe,wIY] [12,8,4,8,4,12,3,12],pc73 [Ke,SY,Rf,SW,xMe,Cc,C2,xMd] [36,24,12,4,9,28,4,36]]
private theorem k9:FQ.allOk 11 c9=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
end
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
open FQ
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uBX2:MixRules62 .skip 32 ⟨1731521856,1176525461,-1704341222,360745012,989038132,1349767145,-368606339,0,141251002,5000,27476527,40484075,-467620194,100,38357282,0,34910785⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=h.q.he.1
  have B:=h.q.hv.2
  have C:=h.q.hv.1
  have E:=h.q.hc
  have F:=h.q.hL
  have G:=h.q.hr
  have M:=h.limit
  have R:=h.cz
  have S:=h.bi
  have j:=h.pay.pole.1
  have s:=h.pay.pos
  have A1:=h.pay.floor
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨P,Q,A4,A2⟩|⟨P,Q⟩|⟨P,Q⟩|⟨P,Q⟩|⟨P,Q⟩
  ·linarith only[ezr,erz,kwz,h.q.hi,j,R,Q,A2,G,A,E,s,S,uk,ζ]
  ·rcases h.noGPay with f|⟨f,A0⟩|f
   ·rcases h.ucJ with ⟨J,W⟩|⟨J,W⟩|⟨J,W,m,V⟩|⟨J,W,m,V⟩|⟨J,W,m,V⟩|⟨J,W,m,V⟩|⟨J,W,m,V⟩
    ·rcases h.cash67 with U|⟨U,l⟩;linarith only[J,U];linarith only[P,f,ezr,erz,F,R,h.q.ha,C,G,A,E,s,Q,l,S,ζ]
    ·linarith only[P,f,h.so,B,F,R,C,A,E,s,Q,ut,J,M,W,ζ]
    ·rcases h.ucM with U|U|U|U|⟨U,l⟩|U|U|U;linarith only[U,J];linarith only[W,U];linarith only[P,m,erz,F,R,C,G,A,E,Q,ut,V,S,J,U,ζ];linarith only[P,B,erz,F,U,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,l,U,R,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,m,erz,F,U,R,C,G,A,E,Q,ut,S,J,ζ];linarith only[P,B,erz,F,U,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,U,R,C,G,A,E,Q,ut,S,J,M,ζ]
    ·rcases h.ucM with U|U|U|U|⟨U,l⟩|U|U|U;linarith only[U,J];linarith only[W,U];linarith only[P,f,ezr,erz,F,j,R,G,un,A,E,Q,V,S,U,ζ];linarith only[P,B,erz,F,U,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,l,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,U,R,C,G,A,E,Q,ut,V,S,J,ζ];linarith only[P,B,erz,F,U,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,U,R,C,G,A,E,Q,ut,S,J,M,ζ]
    ·linarith only[P,B,m,erz,F,R,C,G,A,E,Q,ut,V,S,J,ζ]
    ·rcases h.vCases with U|⟨U,l,o,n,y,t⟩
     ·rcases h.zero67 with d|d|d|⟨d,x⟩|d|d|d;linarith only[d,J];linarith only[W,d];rcases h.ucM with D|D|D|D|⟨D,g⟩|D|D|D;linarith only[D,J];linarith only[W,D];linarith only[P,f,erz,F,R,G,A,E,Q,ut,V,S,J,D,U,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,D,R,G,A,E,Q,ut,S,J,M,U,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,V,S,J,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ];rcases h.ucM with D|D|D|D|⟨D,g⟩|D|D|D;linarith only[D,J];linarith only[W,D];linarith only[P,f,erz,F,R,G,A,E,Q,ut,V,S,J,D,U,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,D,R,G,A,E,Q,ut,S,J,M,U,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,V,S,J,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,d,R,C,G,A,E,Q,ut,V,S,J,ζ];rcases h.ucM with D|D|D|D|⟨D,g⟩|D|D|D;linarith only[D,J];linarith only[W,D];linarith only[P,f,erz,F,R,G,A,E,Q,ut,V,S,J,D,U,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,g,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,V,S,J,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ];rcases h.ucM with D|D|D|D|⟨D,g⟩|D|D|D;linarith only[D,J];linarith only[W,D];linarith only[P,f,erz,F,R,G,A,E,Q,ut,V,S,J,D,U,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,g,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,V,S,J,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv U
      linarith only[P,U,f,B,m,A,vr,vw]
    ·rcases h.vCases with U|⟨U,l,o,n,y,t⟩
     ·rcases h.zero67 with d|d|d|⟨d,x⟩|d|d|d;linarith only[d,J];linarith only[W,d];rcases h.ucM with D|D|D|D|⟨D,g⟩|D|D|D;linarith only[D,J];linarith only[W,D];linarith only[P,f,erz,F,R,G,A,E,Q,ut,V,S,J,D,U,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,D,R,G,A,E,Q,ut,S,J,M,U,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,V,S,J,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ];rcases h.ucM with D|D|D|D|⟨D,g⟩|D|D|D;linarith only[D,J];linarith only[W,D];linarith only[P,f,erz,F,R,G,A,E,Q,ut,V,S,J,D,U,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,g,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,V,S,J,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,d,R,C,G,A,E,Q,ut,V,S,J,ζ];rcases h.ucM with D|D|D|D|⟨D,g⟩|D|D|D;linarith only[D,J];linarith only[W,D];linarith only[P,f,erz,F,R,G,A,E,Q,ut,V,S,J,D,U,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,g,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,V,S,J,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ];rcases h.ucM with D|D|D|D|⟨D,g⟩|D|D|D;linarith only[D,J];linarith only[W,D];linarith only[P,f,erz,F,R,G,A,E,Q,ut,V,S,J,D,U,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,g,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,V,S,J,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv U
      linarith only[P,U,f,B,m,A,vr,vw]
   ·rcases h.cash67 with J|⟨J,W⟩;linarith only[f,J];linarith only[P,A1,ezr,av,erz,F,R,C,G,A,E,s,Q,W,S,ζ]
   ·rcases h.ucJ with ⟨J,W⟩|⟨J,W⟩|⟨J,W,m,V⟩|⟨J,W,m,V⟩|⟨J,W,m,V⟩|⟨J,W,m,V⟩|⟨J,W,m,V⟩
    ·rcases h.cash67 with U|⟨U,l⟩;linarith only[J,U];linarith only[P,ezr,B,av,erz,F,R,C,G,A,E,Q,l,f,S,ζ]
    ·linarith only[P,ezr,B,uv,F,j,R,un,A,E,Q,f,S,M,W,ζ]
    ·rcases h.ucM with U|U|U|U|⟨U,l⟩|U|U|U;linarith only[U,J];linarith only[W,U];linarith only[P,m,erz,F,R,C,G,A,E,Q,ut,V,S,J,U,ζ];linarith only[P,B,erz,F,U,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,ezr,B,erz,F,U,R,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,m,erz,F,U,R,C,G,A,E,Q,ut,S,J,ζ];linarith only[P,B,erz,F,U,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,U,R,C,G,A,E,Q,ut,S,J,M,ζ]
    ·rcases h.ucM with U|U|U|U|⟨U,l⟩|U|U|U;linarith only[U,J];linarith only[W,U];linarith only[P,ezr,erz,F,h.q.hi,j,R,G,un,A,E,Q,V,S,U,ζ];linarith only[P,B,erz,F,U,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,l,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,U,R,C,G,A,E,Q,ut,V,S,J,ζ];linarith only[P,B,erz,F,U,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,U,R,C,G,A,E,Q,ut,S,J,M,ζ]
    ·linarith only[P,B,m,erz,F,R,C,G,A,E,Q,ut,V,S,J,ζ]
    ·rcases h.vCases with U|⟨U,l,o,n,y,t⟩
     ·rcases h.zero67 with d|d|d|⟨d,x⟩|d|d|d;linarith only[d,J];linarith only[W,d];rcases h.ucM with D|D|D|D|⟨D,g⟩|D|D|D;linarith only[D,J];linarith only[W,D];linarith only[P,erz,F,d,R,C,G,A,E,Q,ut,V,S,J,D,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,D,R,G,A,E,Q,ut,S,J,M,U,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,V,S,J,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ];rcases h.ucM with D|D|D|D|⟨D,g⟩|D|D|D;linarith only[D,J];linarith only[W,D];linarith only[P,erz,F,x,d,R,G,A,E,Q,ut,S,J,D,U,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,D,R,G,A,E,Q,ut,S,J,M,U,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,V,S,J,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,d,R,C,G,A,E,Q,ut,V,S,J,ζ];rcases h.ucM with D|D|D|D|⟨D,g⟩|D|D|D;linarith only[D,J];linarith only[W,D];linarith only[P,erz,F,d,R,G,A,E,Q,ut,V,S,J,D,U,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,g,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,V,S,J,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ];rcases h.ucM with D|D|D|D|⟨D,g⟩|D|D|D;linarith only[D,J];linarith only[W,D];linarith only[P,erz,F,d,R,G,A,E,Q,ut,V,S,J,D,U,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,g,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,V,S,J,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv U
      linarith only[P,l,U,F,h.q.hi,j,R,A,E,vr,Q,f,V,S,t,ζ]
    ·rcases h.vCases with U|⟨U,l,o,n,y,t⟩
     ·rcases h.zero67 with d|d|d|⟨d,x⟩|d|d|d;linarith only[d,J];linarith only[W,d];rcases h.ucM with D|D|D|D|⟨D,g⟩|D|D|D;linarith only[D,J];linarith only[W,D];linarith only[P,erz,F,d,R,G,A,E,Q,ut,V,S,J,D,U,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,D,R,G,A,E,Q,ut,S,J,M,U,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,V,S,J,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ];rcases h.ucM with D|D|D|D|⟨D,g⟩|D|D|D;linarith only[D,J];linarith only[W,D];linarith only[P,erz,F,x,R,G,A,E,Q,ut,V,S,J,D,U,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,g,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,V,S,J,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,d,R,C,G,A,E,Q,ut,V,S,J,ζ];rcases h.ucM with D|D|D|D|⟨D,g⟩|D|D|D;linarith only[D,J];linarith only[W,D];linarith only[P,erz,F,d,R,G,A,E,Q,ut,V,S,J,D,U,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,g,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,V,S,J,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ];rcases h.ucM with D|D|D|D|⟨D,g⟩|D|D|D;linarith only[D,J];linarith only[W,D];linarith only[P,erz,F,d,R,G,A,E,Q,ut,V,S,J,D,U,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,g,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,V,S,J,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ];linarith only[P,B,erz,F,D,R,C,G,A,E,Q,ut,S,J,M,ζ]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv U
      linarith only[P,l,U,F,h.q.hi,j,R,A,E,vr,Q,V,S,t,vw,ζ]
  ·rcases h.fix with f|⟨f,A0,A3⟩;rcases h.noGPay with J|⟨J,W⟩|J;linarith only[P,J,B,erz,F,R,C,A,E,s,Q,ut,az,S,f,ζ];linarith only[J,f];rcases h.ucJ with ⟨U,l⟩|⟨U,l⟩|⟨U,l,o,n⟩|⟨U,l,o,n⟩|⟨U,l,o,n⟩|⟨U,l,o,n⟩|⟨U,l,o,n⟩;linarith only[U,f];linarith only[P,ezr,B,uv,F,j,R,un,A,E,Q,J,S,M,l,ζ];linarith only[P,B,erz,F,R,C,G,A,E,Q,ut,n,S,f,M,ζ];linarith only[P,ezr,B,erz,F,R,G,A,E,Q,ut,n,S,f,M,ζ];linarith only[P,B,o,erz,F,R,C,G,A,E,Q,ut,n,S,f,ζ];linarith only[P,ezr,B,erz,F,j,R,un,A,E,Q,J,n,S,M,ζ];linarith only[P,ezr,B,uv,erz,F,j,R,un,A,E,Q,n,S,M,ζ];rcases h.cash67 with J|⟨J,W⟩;linarith only[f,J];linarith only[P,A1,ezr,B,erz,F,R,h.q.ha,C,G,A,E,Q,W,S,ζ]
  ·rcases h.fix with f|⟨f,A0,A3⟩;rcases h.noGPay with J|⟨J,W⟩|J;linarith only[J,h.so,B,h.b0,C,A,P,az,hz.hw];linarith only[J,f];linarith only[B,erz,F,R,h.q.ha,C,G,A,E,Q,ut,P,J,S,f,ζ];rcases h.cash67 with J|⟨J,W⟩;linarith only[f,J];linarith only[A1,ezr,B,erz,F,R,h.q.ha,C,G,A,E,Q,P,W,S,ζ]
  ·linarith only[B,uv,F,kwz,R,A,E,s,kz,ut,Q,P,S,uk,ζ]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have D:=h.pay.pos
  have E:=h.q.hL
  have F:=h.q.hi
  have J:=h.pay.floor
  have M:=h.q.he.1
  have Q:=h.cz
  have S:=h.bi
  have V:=h.pay.pole.1
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨A,B⟩|⟨A,B⟩|⟨A,B,P⟩|⟨A,B,P⟩|⟨A,B⟩;rcases hf with C|C;linarith only[J,B,ie,av,E,F,V,Q,D,hg,h.q.hK,C,cm,S,uk,h.q.he.2,ζ];linarith only[B,C,h.so,av,E,F,V,Q,h.q.ha,h.q.hv.1,M,D,hg,A,cm,S,ζ];rcases h.far1 hg more A with C|C;rcases hf with R|R;linarith only[A,h.so,ie,E,F,Q,M,D,hg,B,ut,R,cm,S,um,ζ];obtain U|U:=h.byR74 17;linarith only[A,R,h.so,ie,av,E,h.b0,V,Q,h.q.ha,h.q.hv.1,D,hg,B,cm,U,ζ];linarith only[A,R,h.so,ie,av,E,F,Q,M,D,hg,B,U,ut,cm,S,ζ];linarith only[A,h.so,ie,E,F,Q,M,D,B,C,ut,cm,S,gr,um,ζ];rcases id hp with C|⟨C,W⟩|C;linarith only[A,C];linarith only[ie,F,Q,W,M,D,hg,A,ut,P,cm,S,gr,um,ef,ζ];linarith only[J,her,ie,av,uv,E,F,Q,ut,C,P,cm,S,gr,um,hw,ζ];linarith only[J,ie,av,uv,E,F,Q,hg,P,ut,A,cm,S,gr,um,hw,ζ];linarith only[J,her,ie,av,uv,E,h.b0,Q,B,ut,A,cm,S,gr,um,hw,ζ]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=h.pay.pos
  have C:=h.q.he.1
  have D:=h.pay.pole.1
  have J:=h.q.hi
  have R:=h.q.hc
  have U:=h.so
  have V:=h.cz
  have W:=h.bi
  have d:=h.q.hv.1
  have f:=h.q.ha
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain P|P:=h.step hg
  ·specialize eqn P
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨E,F⟩|⟨E,F,S,Q⟩|⟨E,F,S,Q⟩|⟨E,F,S⟩;rcases nu with B|B;linarith only[U,av,J,D,V,hL,f,d,C,R,A,hg,F,hs,B,W,E,ζ];linarith only[U,ie,J,V,hL,C,R,A,hg,F,ut,hs,B,W,E,um,ζ];rcases nu with B|B;linarith only[U,av,J,D,V,f,d,C,R,A,hg,F,Q,hs,B,W,E,ζ];linarith only[U,ie,J,V,C,R,A,hg,F,Q,ut,hs,B,W,E,um,ζ];rcases nu with B|B;linarith only[U,av,J,D,V,f,d,C,R,A,hg,F,hs,B,Q,W,E,ζ];linarith only[U,ie,J,V,C,R,A,hg,F,ut,hs,Q,B,W,E,um,ζ];linarith only[P,U,ie,J,D,V,un,C,R,A,ur,hs,E,S,W,ζ]
  ·have y:=rest (by clear * - P;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with B|B;linarith only[y,U,av,J,D,V,hL,f,d,C,A,P,hs,B,cm,lmu,W,ζ];linarith only[y,U,ie,J,D,V,un,C,A,P,ur,hs,B,cm,lmu,W,ζ]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=high.eq
  have B:=h.q.hL
  have C:=h.q.hc
  have E:=h.q.hv.1
  have F:=h.q.he.1
  have J:=h.pay.pole.1
  have Q:=h.pay.pos
  have S:=h.cz
  have W:=h.q.hi
  have d:=h.bi
  have m:=h.pay.floor
  have n:=h.so
  have s:=high.w2
  have A1:=h.b0
  have A4:=h.q.ha
  have B1:=h.q.hv.2
  have B7:=high.w5
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with P|⟨P,A2⟩|⟨P,A2⟩|⟨P,A2⟩
  ·have extra:=mainY P
   simp only[Main,ubq,skipSpec] at extra
   specialize one P
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨D,g,t,A7⟩|⟨D,g,t⟩|⟨D,g,t⟩|⟨D,g⟩|⟨D,g,t,A7⟩|⟨D,g,t⟩|⟨D,g,t,_⟩|⟨D,g⟩
   ·linarith only[D,A,n,B1,hw,A1,E,A4,hg]
   ·linarith only[D,A,n,B1,hw,A1,E,A4,hg]
   ·linarith only[D,A,n,ie,av,hw,la,A1,J,S,g,E,C,Q,hg,t,ζ]
   ·obtain M|M:=h.byR74 14;obtain R|R:=step53 r 28;linarith only[D,A,n,B1,A1,E,A4,hg,R];linarith only[D,A,R,n,av,la,B,A1,S,E,C,Q,hg,g,ut,M,ζ];rcases h.uCases with R|⟨R,j,A5,B2,B3⟩;linarith only[D,P,n,ie,B,W,J,S,F,C,Q,g,M,d,R,ζ];obtain U|U:=step53 r 30;linarith only[D,A,n,ie,A1,E,A5,hg,M,U];linarith only[D,P,U,n,uv,B,W,S,F,C,Q,R,j,g,d,ζ]
   ·obtain M|M:=step53 r 25;linarith only[D,A,n,ie,av,A1,J,S,g,E,un,C,Q,hg,A7,M,ζ];linarith only[D,P,A,M,n,ie,av,W,S,g,F,C,Q,A7,ut,d,ζ]
   ·obtain M|M:=step53 r 22;obtain R|R:=h.byR74 10;linarith only[D,A,n,B1,A1,E,A4,hg,R,h.q.he.2];linarith only[D,A,n,ie,A1,E,A4,hg,R,M];rcases h.uCases with R|⟨R,j,A5,B2,B3⟩;obtain U|U:=h.byR74 11;rcases h.vCases with V|⟨V,A6,A8,B4,B5,C0⟩;linarith only[D,A,M,la,B,W,A1,J,S,C,Q,hg,t,U,V,R,ζ];linarith only[D,A,A6,hg,B4,U,h.q.he.2];obtain V|V:=step53 w 42;linarith only[D,P,ie,B,W,J,S,F,C,Q,t,U,d,R,V,ζ];obtain o|o:=step53 k 21;linarith only[D,P,n,ie,B,A1,J,S,E,C,Q,t,U,o,R,ζ];linarith only[D,P,o,V,n,ie,B,W,J,S,C,Q,t,d,R,ζ];obtain U|U:=step53 k 21;obtain V|V:=step53 e 0;linarith only[D,A,n,ie,A1,E,A5,hg,U,V];linarith only[D,A,V,n,B,A1,S,E,C,Q,j,A5,hg,t,U,um,ζ];rcases h.fix with V|⟨V,A6,A8⟩;linarith only[j,V];rcases h.cash67 with o|⟨o,B6⟩;linarith only[j,o];obtain x|x:=step53 r 24;linarith only[D,A,U,A5,hg,x];linarith only[D,P,A,U,x,B,W,S,F,C,Q,t,B6,d,A6,um,ζ]
   ·clear * - D extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se P D with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨M,f⟩|⟨M,f,A0,l⟩|⟨M,f,A0,l⟩|⟨M,f,A0,l,A9⟩|⟨M,f,A0,l,A9⟩;rcases h.cash67 with R|⟨R,j⟩;linarith only[M,R];obtain U|U:=h.byR74 10;linarith only[P,A,lm,m,ie,av,B,S,A4,C,y7,D,j,U,d,s,ζ];rcases h.uCases with V|⟨V,A6,A8,B4,B5⟩;obtain o|o:=h.byT74 26;obtain x|x:=step53 k 34;linarith only[P,A,ie,B,S,E,C,y7,U,B7,D,j,o,d,x,V,ζ];linarith only[eq7,P,A,x,ie,B,W,S,F,C,y7,U,j,o,d,V,ζ];obtain x|x:=step53 k 34;linarith only[P,A,m,ie,B,S,E,C,y7,U,B7,D,j,d,x,V,ζ];obtain B0|B0:=step53 T 110;obtain A3|A3:=h.byT74 27;linarith only[eq7,P,A,x,ie,B,W,S,F,C,y7,U,j,A3,d,V,ζ];linarith only[un,A3,B0];obtain A3|A3:=h.byT74 27;linarith only[B0,A3,V];linarith only[eq7,P,A,m,x,ie,B,W,S,F,C,y7,U,A3,d,V,ζ];obtain o|o:=h.byR74 11;linarith only[P,A,lm,m,ie,uv,B,S,C,V,A8,y7,D,j,o,d,ζ];linarith only[P,A,m,ie,uv,B,S,F,C,V,y7,o,B7,D,j,d,ζ];obtain R|R:=h.byR74 10;linarith only[P,A,ie,B,S,A4,E,C,y7,ut,D,l,R,d,M,s,ζ];rcases h.vCases with U|⟨U,B8,C1,C2,C3,B9⟩;obtain V|V:=step53 p 239;linarith only[P,A,ie,B,f,S,C,y7,R,ut,D,l,d,M,U,V,ζ];linarith only[P,A,V,B,f,W,S,F,C,y7,R,ut,D,d,M,U,ζ];linarith only[P,B8,U,A,ie,B,W,J,S,C,y7,R,D,l,d,B9,ζ];rcases h.vCases with R|⟨R,j,A5,B2,B3,C4⟩;linarith only[P,A,lm,B,W,S,A4,C,f,y7,ut,D,l,d,M,R,ζ];linarith only[R,j,W,A0,h.q.he.2,s];linarith only[P,A,lm,ie,B,S,E,F,C,y7,ut,D,f,l,d,M,ζ];linarith only[P,A,lm,ie,B,S,E,F,C,y7,ut,D,f,l,d,M,ζ]
    ·rcases h.ubv high with ⟨M,f⟩|⟨M,f,A0,l⟩|⟨M,f,A0,l⟩|⟨M,f,A0,l,A9⟩|⟨M,f,A0,l,A9⟩;rcases h.cash67 with R|⟨R,j⟩;linarith only[M,R];linarith only[P,A,lm,m,ie,av,B,W,S,F,C,g,ge8,j,d,s,ζ];linarith only[P,A,ie,B,f,S,E,F,C,g,ut,ge8,l,d,M,s,ζ];linarith only[P,lm,ie,B,W,S,C,f,g,ut,B7,ge8,l,d,M,s,ζ];linarith only[P,A,lm,ie,B,S,E,F,C,g,ut,ge8,f,l,d,M,ζ];linarith only[P,A,lm,ie,B,S,E,F,C,g,ut,ge8,f,l,d,M,ζ]
  ·have y:=rest (by clear * - P;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[P,A,A2,lm,n,av,la,B,W,J,S,F,Q,y,d,s,ζ]
  ·have y:=rest (by clear * - P;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 P with M|⟨M,f,A0⟩|M;linarith only[P,A,n,av,la,B,W,A1,J,S,E,F,Q,y,A2,M,ζ];linarith only[P,A,lm,n,av,la,W,J,S,f,F,Q,y,A2,d,s,ζ];linarith only[P,A,lm,m,ie,av,B,J,S,un,F,y,M,A2,d,s,ζ]
  ·have y:=rest (by clear * - P;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[A,lm,n,av,la,B,W,J,S,F,Q,y,A2,cm,d,s,ζ]
theorem uBX1:MixRules62 .skip 256 ⟨1726137347,1178321251,-1706040105,308905305,1042275835,-1351165141,-411672558,0,124931685,5000,27501945,40816631,-392002642,100,894040,52558944,25639517⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=h.q.hv.1
  have B:=h.q.hc
  have C:=h.q.hL
  have D:=h.q.hX
  have E:=h.q.hr
  have F:=h.q.he.1
  have M:=h.q.hv.2
  have Q:=h.limit
  have S:=h.cz
  have U:=h.bi
  have d:=h.pay.pole.1
  have g:=hz.hw
  have x:=h.pay.floor
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨J,P,y,A0⟩|⟨J,P⟩|⟨J,P⟩|⟨J,P⟩|⟨J,P⟩
  ·linarith only[J,ezr,erz,ue,kwz,d,S,P,y,A0,A,un,B,h.pay.pos,U,ζ]
  ·rcases h.noGPay with l|⟨l,t⟩|l
   ·linarith only[J,l,h.so,M,h.b0,A,F,az,g]
   ·rcases h.cash67 with G|⟨G,j⟩;linarith only[l,G];linarith only[J,x,ezr,M,av,erz,C,S,A,E,F,B,D,P,j,U,ζ]
   ·rcases h.ucJ with ⟨G,j⟩|⟨G,j⟩|⟨G,j,o,f⟩|⟨G,j,o,f⟩|⟨G,j,o,f⟩|⟨G,j,o,f⟩|⟨G,j,o,f⟩
    ·rcases h.cash67 with V|⟨V,n⟩;linarith only[G,V];linarith only[J,ezr,ez,av,erz,C,S,A,E,F,B,D,P,n,l,U,ζ]
    ·linarith only[J,ezr,ez,uv,C,h.q.hi,d,S,un,B,D,P,l,U,Q,j,ζ]
    ·rcases h.ucM with V|V|V|V|⟨V,n⟩|V|V|V;linarith only[V,G];linarith only[j,V];linarith only[J,ez,o,erz,C,S,A,E,B,D,P,ut,f,U,G,V,ζ];linarith only[J,ez,erz,C,V,S,A,E,F,B,D,P,ut,U,G,Q,ζ];linarith only[J,M,erz,C,n,S,A,E,F,B,D,P,ut,U,G,Q,ζ];linarith only[J,M,o,erz,C,V,S,A,E,F,B,D,P,ut,U,G,ζ];linarith only[J,M,erz,C,V,S,A,E,F,B,D,P,ut,U,G,Q,ζ];linarith only[J,M,erz,C,V,S,A,E,F,B,D,P,ut,U,G,Q,ζ]
    ·rcases h.ucM with V|V|V|V|⟨V,n⟩|V|V|V;linarith only[V,G];linarith only[j,V];linarith only[J,ezr,C,h.q.hi,d,S,A,E,un,B,D,P,f,U,V,g,ζ];linarith only[J,ez,erz,C,V,S,A,E,F,B,D,P,ut,U,G,Q,ζ];linarith only[J,ezr,M,erz,C,V,d,S,A,un,F,B,D,P,U,Q,ζ];linarith only[J,ezr,M,erz,C,V,d,S,A,un,F,B,D,P,f,U,ζ];linarith only[J,ezr,M,erz,C,V,d,S,A,un,F,B,D,P,U,Q,ζ];linarith only[J,M,erz,C,V,S,A,E,F,B,D,P,ut,U,G,Q,ζ]
    ·linarith only[J,ez,M,o,erz,C,S,A,E,B,D,P,ut,f,U,G,ζ]
    ·rcases h.vCases with V|⟨V,n,A2,A3,A4,A1⟩
     ·rcases h.zero67 with R|R|R|⟨R,m⟩|R|R|R;linarith only[R,G];linarith only[j,R];rcases h.ucM with W|W|W|W|⟨W,s⟩|W|W|W;linarith only[W,G];linarith only[j,W];linarith only[J,erz,C,R,S,A,E,F,B,D,P,ut,f,U,G,W,ζ];linarith only[J,M,erz,C,W,S,A,E,F,B,D,P,ut,U,G,Q,ζ];linarith only[J,M,erz,C,W,S,E,B,D,P,ut,U,G,Q,V,re,ζ];linarith only[J,M,erz,C,W,S,A,E,F,B,D,P,ut,f,U,G,ζ];linarith only[J,M,erz,C,W,S,A,E,F,B,D,P,ut,U,G,Q,ζ];linarith only[J,M,erz,C,W,S,A,E,F,B,D,P,ut,U,G,Q,ζ];rcases h.ucM with W|W|W|W|⟨W,s⟩|W|W|W;linarith only[W,G];linarith only[j,W];linarith only[J,erz,C,m,R,S,E,B,D,P,ut,U,G,W,V,re,ζ];linarith only[J,M,erz,C,W,S,A,E,F,B,D,P,ut,U,G,Q,ζ];linarith only[J,ez,erz,C,s,W,S,E,B,D,P,ut,U,G,Q,V,ζ];linarith only[J,ez,erz,C,W,S,E,B,D,P,ut,f,U,G,V,g,ζ];linarith only[J,ez,erz,C,W,S,A,E,F,B,D,P,ut,U,G,Q,ζ];linarith only[J,ez,erz,C,W,S,A,E,F,B,D,P,ut,U,G,Q,ζ];linarith only[J,ez,erz,C,R,S,E,B,D,P,ut,f,U,G,V,g,ζ];rcases h.ucM with W|W|W|W|⟨W,s⟩|W|W|W;linarith only[W,G];linarith only[j,W];linarith only[J,erz,C,R,S,E,B,D,P,ut,f,U,G,W,V,re,ζ];linarith only[J,M,erz,C,W,S,A,E,F,B,D,P,ut,U,G,Q,ζ];linarith only[J,ez,erz,C,s,W,S,E,B,D,P,ut,U,G,Q,V,ζ];linarith only[J,ez,erz,C,W,S,E,B,D,P,ut,f,U,G,V,g,ζ];linarith only[J,ez,erz,C,W,S,E,B,D,P,ut,U,G,Q,V,g,ζ];linarith only[J,ez,erz,C,W,S,E,B,D,P,ut,U,G,Q,V,g,ζ];rcases h.ucM with W|W|W|W|⟨W,s⟩|W|W|W;linarith only[W,G];linarith only[j,W];linarith only[J,erz,C,R,S,E,B,D,P,ut,f,U,G,W,V,re,ζ];linarith only[J,M,erz,C,W,S,A,E,F,B,D,P,ut,U,G,Q,ζ];linarith only[J,ez,erz,C,s,W,S,E,B,D,P,ut,U,G,Q,V,ζ];linarith only[J,M,erz,C,W,S,A,E,F,B,D,P,ut,f,U,G,ζ];linarith only[J,ez,erz,C,W,S,E,B,D,P,ut,U,G,Q,V,g,ζ];linarith only[J,ez,erz,C,W,S,E,B,D,P,ut,U,G,Q,V,g,ζ]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv V
      linarith only[J,n,V,ve,C,h.q.hi,d,S,B,vr,D,P,l,f,U,A1,ζ]
    ·rcases h.zero67 with V|V|V|⟨V,n⟩|V|V|V;linarith only[V,G];linarith only[j,V];rcases h.ucM with R|R|R|R|⟨R,m⟩|R|R|R;linarith only[R,G];linarith only[j,R];linarith only[J,ezr,erz,C,V,S,E,B,D,P,ut,f,U,G,R,re,ζ];linarith only[J,M,erz,C,R,S,A,E,F,B,D,P,ut,U,G,Q,ζ];linarith only[J,ez,erz,C,m,S,A,E,F,B,D,P,ut,U,G,Q,ζ];linarith only[J,ez,erz,C,R,S,A,E,F,B,D,P,ut,f,U,G,ζ];linarith only[J,ez,erz,C,R,S,A,E,F,B,D,P,ut,U,G,Q,ζ];linarith only[J,ez,erz,C,R,S,A,E,F,B,D,P,ut,U,G,Q,ζ];rcases h.ucM with R|R|R|R|⟨R,m⟩|R|R|R;linarith only[R,G];linarith only[j,R];linarith only[J,ezr,erz,C,n,S,E,B,D,P,ut,f,U,G,R,re,ζ];linarith only[J,ez,erz,C,R,S,A,E,F,B,D,P,ut,U,G,Q,ζ];linarith only[J,M,erz,C,m,S,A,E,B,D,P,ut,U,G,Q,g,ζ];linarith only[J,M,erz,C,R,S,A,E,B,D,P,ut,f,U,G,g,ζ];linarith only[J,M,erz,C,R,S,A,E,B,D,P,ut,U,G,Q,g,ζ];linarith only[J,M,erz,C,R,S,A,E,B,D,P,ut,U,G,Q,g,ζ];linarith only[J,M,erz,C,V,S,A,E,B,D,P,ut,f,U,G,g,ζ];rcases h.ucM with R|R|R|R|⟨R,m⟩|R|R|R;linarith only[R,G];linarith only[j,R];linarith only[J,ezr,erz,C,V,d,S,E,B,D,P,ut,f,U,R,re,ζ];linarith only[J,ez,erz,C,R,S,A,E,F,B,D,P,ut,U,G,Q,ζ];linarith only[J,M,erz,C,m,S,A,E,B,D,P,ut,U,G,Q,g,ζ];linarith only[J,M,erz,C,R,S,A,E,B,D,P,ut,f,U,G,g,ζ];linarith only[J,M,erz,C,R,S,A,E,B,D,P,ut,U,G,Q,g,ζ];linarith only[J,M,erz,C,R,S,A,E,B,D,P,ut,U,G,Q,g,ζ];rcases h.ucM with R|R|R|R|⟨R,m⟩|R|R|R;linarith only[R,G];linarith only[j,R];linarith only[J,ezr,erz,C,V,S,E,B,D,P,ut,f,U,G,R,re,ζ];linarith only[J,ez,erz,C,R,S,A,E,F,B,D,P,ut,U,G,Q,ζ];linarith only[J,M,erz,C,m,S,A,E,B,D,P,ut,U,G,Q,g,ζ];linarith only[J,M,erz,C,R,S,A,E,F,B,D,P,ut,f,U,G,ζ];linarith only[J,M,erz,C,R,S,A,E,B,D,P,ut,U,G,Q,g,ζ];linarith only[J,M,erz,C,R,S,A,E,B,D,P,ut,U,G,Q,g,ζ]
  ·rcases h.noGPay with l|⟨l,t⟩|l;linarith only[J,l,h.so,M,h.b0,A,F,az,g];rcases h.cash67 with G|⟨G,j⟩;linarith only[l,G];linarith only[J,x,ezr,M,av,erz,C,S,A,E,F,B,D,P,j,U,ζ];linarith only[J,ezr,ez,av,erz,C,d,S,A,F,B,D,P,ut,l,U,ζ]
  ·rcases h.noGPay with l|⟨l,t⟩|l;linarith only[l,h.so,M,h.b0,A,F,J,az,g];linarith only[x,ezr,ez,t,erz,C,S,A,E,F,B,P,D,J,az,U,ζ];linarith only[ezr,ez,av,erz,C,d,S,A,F,B,P,D,ut,J,l,U,ζ]
  ·linarith only[ez,uv,C,kwz,h.q.hi,S,B,h.pay.pos,D,kz,ut,P,J,U,uk,ζ]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=h.pay.pole.1
  have D:=h.q.he.2
  have E:=h.q.hv.2
  have F:=h.q.hL
  have J:=h.q.hi
  have M:=h.q.hX
  have R:=h.pay.pos
  have S:=h.cz
  have U:=h.bi
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨B,C⟩|⟨B,C⟩|⟨B,C,P⟩|⟨B,C,P⟩|⟨B,C⟩;rcases hf with Q|Q;linarith only[C,h.so,E,uv,F,J,A,S,R,hg,M,Q,cm,U,uk,D,ζ];linarith only[C,Q,h.so,av,F,J,A,S,h.q.ha,h.q.hv.1,R,hg,M,B,cm,U,D,ζ];linarith only[B,her,h.so,E,uv,F,J,A,S,R,C,M,cm,U,gr,D,ζ];linarith only[her,h.so,E,uv,F,J,A,S,R,M,B,P,cm,U,gr,D,ζ];linarith only[h.pay.floor,her,E,av,uv,F,J,A,S,M,P,B,cm,U,gr,D,hw,ζ];linarith only[h.pay.floor,her,E,av,uv,F,J,A,S,C,M,B,cm,U,gr,D,hw,ζ]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=h.pay.pos
  have C:=h.q.he.2
  have D:=h.pay.pole.1
  have J:=h.q.hc
  have S:=h.cz
  have U:=h.bi
  have d:=h.so
  have f:=h.q.hi
  have g:=h.q.hv.1
  have x:=h.q.ha
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain Q|Q:=h.step hg
  ·specialize eqn Q
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨E,F⟩|⟨E,F,P,W⟩|⟨E,F,P,W⟩|⟨E,F,P⟩
   ·rcases nu with B|B;linarith only[d,av,hX,f,D,S,hL,x,g,J,A,hg,F,hs,B,U,E,C,ζ];linarith only[hk,d,ie,uv,hX,S,hL,J,A,hg,F,ut,hs,B,U,E,C,ζ]
   ·rcases nu with B|B;linarith only[d,av,f,D,S,P,x,g,J,A,hg,F,W,hs,B,U,E,C,ζ];linarith only[hk,d,ie,uv,S,P,J,A,hg,F,W,ut,hs,B,U,E,C,ζ]
   ·rcases nu with B|B;linarith only[d,av,f,D,S,x,g,J,A,hg,P,F,hs,B,W,U,E,C,ζ];linarith only[hk,d,ie,uv,S,J,A,hg,P,F,ut,hs,W,B,U,E,C,ζ]
   ·rcases h.vCases with B|⟨B,A0,A1,A2,A3,m⟩
    ·obtain R|R:=step53 w 0;linarith only[Q,hk,ue,D,S,un,J,A,F,E,P,U,B,uk,re,R,ζ];rcases h.uCases with j|⟨j,n,o,A4,A5⟩;obtain V|V:=step53 i 0;obtain l|l:=step53 k 0;linarith only[R,d,h.b0,g,V,l];linarith only[Q,hk,l,R,f,D,S,J,A,F,E,P,U,B,j,C,ζ];linarith only[Q,hk,V,d,D,S,J,A,F,E,P,U,B,j,C,re,ζ];rcases h.cash67 with V|⟨V,s⟩;linarith only[n,V];linarith only[Q,hk,h.q.hv.2,ue,S,J,A,j,o,F,E,P,s,U,B,uk,C,ζ]
    ·have vr:=hv B
     obtain R|R:=h.byR74 0;linarith only[vr,R,C];linarith only[Q,B,d,f,D,S,J,A,R,F,hs,E,P,U,m,C,ζ]
  ·have y:=rest (by clear * - Q;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with B|B;linarith only[hk,y,d,av,ue,f,D,S,x,g,A,Q,B,cm,lmu,xmu,U,C,ζ];linarith only[hk,y,d,uv,ue,f,S,A,Q,rv,ut,B,cm,lmu,xmu,U,C,ζ]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=high.eq
  have B:=h.q.he.2
  have C:=h.q.hv.1
  have E:=h.pay.pos
  have M:=h.q.hL
  have P:=h.pay.pole.1
  have Q:=h.q.hc
  have R:=h.cz
  have S:=h.q.hX
  have U:=h.q.hv.2
  have d:=h.q.hi
  have j:=h.bi
  have n:=h.pay.floor
  have A4:=h.so
  have A7:=high.w2
  have A8:=h.q.ha
  have B1:=h.b0
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with D|⟨D,A0⟩|⟨D,A0⟩|⟨D,A0⟩
  ·have extra:=mainY D
   simp only[Main,ubq,skipSpec] at extra
   specialize one D
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨W,t,A9,C2⟩|⟨W,t,A9⟩|⟨W,t,A9⟩|⟨W,t⟩|⟨W,t,A9,C2⟩|⟨W,t,A9⟩|⟨W,t,A9,_⟩|⟨W,t⟩
   ·linarith only[W,A,A4,U,hw,B1,C,A8,hg]
   ·linarith only[W,A,A4,U,hw,B1,C,A8,hg]
   ·linarith only[W,A,A4,av,hw,la,B1,R,t,C,Q,E,hg,S,A9,ut,B,ζ]
   ·rcases h.uCases with F|⟨F,f,o,A2,B4⟩;obtain g|g:=step53 r 230;obtain J|J:=h.byR74 114;exact f11 (x9:=0) (x10:=0) k9 0 W A A4 U B1 C A8 hg J B;exact f11 (x9:=0) (x10:=0) k9 1 W A A4 ie B1 C A8 hg J g;rcases h.vCases with J|⟨J,B0,B6,B5,B7,B9⟩;linarith only[W,A,g,A4,la,M,d,P,R,Q,E,hg,S,t,J,F,B,ζ];obtain V|V:=h.byR74 115;exact f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) k9 2 W A B0 hg B5 V B;linarith only[W,D,B0,J,A,n,ie,M,d,P,R,Q,S,t,V,j,F,ζ];linarith only[W,A,A4,uv,M,d,R,Q,E,f,hg,o,S,t,j,um,B,ζ]
   ·rcases h.uCases with F|⟨F,f,o,A2,B4⟩;linarith only[W,A,av,la,A9,d,B1,P,R,t,A8,Q,E,hg,C2,F,B,ζ];linarith only[W,A,A4,uv,A9,d,R,t,Q,E,f,hg,o,C2,j,um,B,ζ]
   ·rcases h.uCases with F|⟨F,f,o,A2,B4⟩;obtain g|g:=step53 r 179;obtain J|J:=step53 i 0;exact f11 (x8:=0) (x9:=0) (x10:=0) k9 3 W A A4 B1 C A8 hg J g;obtain V|V:=step53 r 178;exact f11 (x8:=0) (x9:=0) (x10:=0) k9 4 W A A4 U B1 C A8 hg V;obtain m|m:=step53 w 333;linarith only[W,D,J,V,U,M,P,R,t,Q,E,A9,j,F,B,m,ζ];exact f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) k9 5 W m A4 U B1 C g;rcases h.vCases with J|⟨J,B0,B6,B5,B7,B9⟩;rcases h.ueM high with ⟨V,C3⟩|V|⟨V,C3,C6,C9⟩|⟨V,C3,C6,C9⟩;linarith only[W,D,g,A4,M,d,R,t,Q,E,V,A9,j,J,F,B,ζ];linarith only[W,D,A,g,M,d,P,R,t,Q,E,A9,j,V,J,F,B,ζ];linarith only[W,A,A4,M,d,P,R,t,Q,E,C3,hg,A9,j,J,F,B,ζ];linarith only[W,A,n,A4,U,M,B1,P,R,t,C,Q,hg,A9,C6,F,B,ζ];obtain V|V:=step53 r 180;exact f11 (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) k9 6 W A B0 hg B5 V;linarith only[W,D,B0,J,A,V,M,d,P,R,t,Q,E,A9,j,F,B,ζ];linarith only[W,A,A4,uv,M,d,R,t,Q,E,f,hg,o,A9,j,um,B,ζ]
   ·clear * - W extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se D W with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨F,f⟩|⟨F,f,o,A2⟩|⟨F,f,o,A2⟩|⟨F,f,o,A2,B4⟩|⟨F,f,o,A2,B4⟩
     ·rcases h.cash67 with g|⟨g,A5⟩
      ·linarith only[F,g]
      ·rcases h.vCases with J|⟨J,B0,B6,B5,B7,B9⟩
       ·obtain V|V:=h.byR74 84
        ·exact f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) k9 7 lm U C A8 hg V B
        ·rcases h.uCases with m|⟨m,B2,C0,C7,D4⟩
         ·obtain x|x:=step53 T 867
          ·obtain l|l:=h.byT74 216
           ·obtain s|s:=step53 p 798
            ·obtain A3|A3:=step53 b 0
             ·obtain A6|A6:=step53 i 0;exact f11 (x8:=0) (x9:=0) (x10:=0) k9 8 A D lm n h.q.he.1 high.w5 W A6 s;linarith only[D,A,lm,A6,M,R,Q,S,y7,V,W,A5,l,A3,J,m,B,ζ]
             ·obtain A6|A6:=step53 p 795
              ·obtain A1|A1:=step53 a 1
               ·linarith only[D,A,A3,ie,C,un,V,W,A5,l,j,A1,A6]
               ·rcases ubS (show (a-a%2)%2=0 by clear * - a;omega) (by decide) (0) with C4|C4
                ·linarith only[A1,C4,ay]
                ·obtain B8|B8:=step53 k 276;exact f11 (x8:=0) (x9:=0) (x10:=0) k9 9 A D lm U ie C W B8;linarith only[eq7,D,A,A3,B8,M,R,Q,S,y7,A5,l,j,J,m,B,A6,ζ]
              ·obtain A1|A1:=step53 k 276;exact f11 (x8:=0) (x9:=0) (x10:=0) k9 9 A D lm U ie C W A1;linarith only[eq7,D,A,A3,A1,M,R,Q,S,y7,A5,l,j,J,m,B,s,ζ]
            ·obtain A3|A3:=step53 b 0;obtain A6|A6:=h.byT74 214;linarith only[D,A,lm,M,d,R,Q,S,y7,V,W,A5,A6,A3,J,m,B,ζ];obtain A1|A1:=step53 k 277;linarith only[D,A,lm,s,M,R,Q,S,y7,V,W,A5,A3,J,A1,m,B,ζ];linarith only[eq7,D,A,n,A1,M,d,R,A8,Q,S,y7,A5,A3,J,m,B,ζ];obtain A6|A6:=step53 k 276;exact f11 (x8:=0) (x9:=0) (x10:=0) k9 9 A D lm U ie C W A6;linarith only[eq7,D,A,A3,A6,M,R,Q,S,y7,V,A5,l,j,J,m,B,ζ]
           ·linarith only[un,l,x]
          ·obtain l|l:=step53 k 276;exact f11 (x8:=0) (x9:=0) (x10:=0) k9 9 A D lm U ie C W l;obtain s|s:=step53 p 795;obtain A3|A3:=step53 b 0;linarith only[eq7,D,A,n,l,x,M,R,Q,S,y7,V,A3,J,m,B,s,ζ];obtain A6|A6:=step53 T 871;obtain A1|A1:=h.byT74 217;linarith only[eq7,D,A,A3,l,M,R,Q,S,y7,A5,A1,j,J,m,B,s,ζ];linarith only[un,A1,A6];linarith only[eq7,D,A,n,A3,l,A6,M,R,Q,S,y7,V,j,J,m,B,ζ];obtain A3|A3:=step53 b 0;linarith only[D,A,lm,n,s,x,M,R,Q,S,y7,V,W,A3,J,m,B,ζ];linarith only[eq7,D,A,A3,l,s,M,R,Q,S,y7,V,A5,j,J,m,B,ζ]
         ·obtain x|x:=h.byR74 85;exact f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) k9 10 lm U C hg C0 x B;linarith only[D,A,n,U,ie,M,R,Q,S,y7,x,high.w5,W,A5,j,J,um,ζ]
       ·linarith only[F,B7]
     ·obtain g|g:=h.byR74 84;exact f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) k9 7 lm U C A8 hg g B;rcases h.vCases with J|⟨J,B0,B6,B5,B7,B9⟩;obtain V|V:=step53 p 2078;linarith only[D,A,U,M,f,R,C,Q,S,y7,ut,W,A2,j,F,B,V,ζ];obtain m|m:=step53 a 0;linarith only[D,A,lm,ie,M,R,Q,S,y7,g,ut,W,A2,j,F,m,J,ζ];linarith only[D,A,m,V,M,f,R,Q,S,y7,ut,W,o,j,F,J,B,ζ];linarith only[D,B0,J,A,U,M,P,R,Q,S,y7,W,A2,j,B9,B,A7,ζ]
     ·rcases h.vCases with g|⟨g,A5,D0,D1,D2,C8⟩;obtain J|J:=step53 b 0;obtain V|V:=step53 i 0;obtain m|m:=step53 k 277;exact f11 (x8:=0) (x9:=0) (x10:=0) k9 11 A D lm f W V g m;linarith only[eq7,D,A,m,M,d,R,A8,Q,S,y7,ut,A2,J,F,g,B,ζ];linarith only[V,f,g,B];linarith only[J,f,j,g,B];linarith only[g,A5,d,o,B,A7]
     ·linarith only[D,A,lm,ie,M,R,C,Q,S,y7,ut,W,f,A2,j,F,B,ζ]
     ·linarith only[D,A,lm,ie,M,R,C,Q,S,y7,ut,W,f,A2,j,F,B,ζ]
    ·rcases h.ubv high with ⟨F,f⟩|⟨F,f,o,A2⟩|⟨F,f,o,A2⟩|⟨F,f,o,A2,B4⟩|⟨F,f,o,A2,B4⟩;rcases h.cash67 with g|⟨g,A5⟩;linarith only[F,g];linarith only[D,A,lm,n,U,av,uv,M,R,Q,t,S,ge8,A5,j,B,A7,ζ];linarith only[D,A,U,M,R,C,Q,t,S,ut,ge8,o,A2,j,F,B,A7,ζ];linarith only[D,A,U,uv,M,R,Q,t,S,ut,high.w5,ge8,A2,j,F,B,A7,ζ];linarith only[D,A,lm,ie,M,R,C,Q,t,S,ut,ge8,f,A2,j,F,B,ζ];linarith only[D,A,lm,U,ie,M,R,C,Q,t,S,ut,ge8,f,A2,j,F,ζ]
  ·have y:=rest (by clear * - D;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 D with F|⟨F,f⟩|F;linarith only[D,A,A0,A4,av,la,M,d,B1,R,C,E,S,y,ut,F,B,ζ];linarith only[F,D,A,A0,A4,av,la,d,B1,R,f,C,E,S,y,ut,B,ζ];linarith only[D,A,A0,lm,n,ie,av,M,P,R,A8,S,y,F,j,B,A7,ζ]
  ·have y:=rest (by clear * - D;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 D with F|⟨F,f,o⟩|F
   ·linarith only[D,A,A4,av,la,M,d,B1,R,C,E,S,y,A0,ut,F,B,ζ]
   ·rcases h.vCases with g|⟨g,A5,D0,D1,D2,C8⟩
    ·rcases h.uCases with J|⟨J,B0,B6,B5,B7⟩
     ·obtain V|V:=h.byR74 255
      ·exact f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) k9 12 D lm U C A8 V B
      ·rcases h.ueM high with ⟨m,B2⟩|m|⟨m,B2,C0,C7⟩|⟨m,B2,C0,C7⟩
       ·obtain x|x:=h.byT74 0
        ·linarith only[m,x,J]
        ·rcases ubS (show (a-a%2)%2=0 by clear * - a;omega) (by decide) (0) with l|l
         ·obtain s|s:=step53 r 512;linarith only[F,D,o,d,R,f,C,E,y,V,A0,x,j,s,J,A7,ζ];linarith only[F,D,A,s,o,d,R,f,E,y,A0,x,l,j,ay,g,J,B,ζ]
         ·obtain s|s:=step53 k 512;linarith only[F,D,A,lm,A4,o,R,f,C,E,y,l,A0,x,ya,s,J,B,ζ];linarith only[F,D,A,s,o,d,R,f,E,y,l,A0,x,ya,j,g,J,B,ζ]
       ·rcases h.ubv high with ⟨x,B3⟩|⟨x,B3,C1,C5⟩|⟨x,B3,C1,C5⟩|⟨x,B3,C1,C5,D3⟩|⟨x,B3,C1,C5,D3⟩;obtain l|l:=h.byT74 0;linarith only[x,l,J];obtain s|s:=step53 r 512;linarith only[F,D,o,d,R,f,C,E,y,V,A0,l,j,s,J,A7,ζ];linarith only[F,D,A,s,o,d,R,f,E,y,A0,l,j,m,g,J,B,ζ];obtain l|l:=step53 r 512;linarith only[F,D,o,d,P,R,f,C,E,y,V,A0,j,l,J,A7,ζ];linarith only[F,D,A,l,o,d,P,R,f,E,y,A0,j,m,g,J,B,ζ];obtain l|l:=step53 w 1024;linarith only[F,D,A,o,d,P,R,f,E,y,V,A0,C1,j,g,J,l,ζ];exact f11 (x9:=0) (x10:=0) k9 13 F A D l A4 B1 C B3 V m;linarith only[A,lm,ie,C,B3,m];linarith only[A,lm,ie,C,B3,m]
       ·linarith only[F,D,A,U,ie,o,P,R,f,E,B2,y,A0,C0,j,g,J,ζ]
       ·rcases ubS (show (a-a%2)%2=0 by clear * - a;omega) (by decide) (0) with x|x
        ·linarith only[B2,x,ay]
        ·obtain l|l:=step53 k 512;obtain s|s:=step53 i 0;exact f11 (x8:=0) (x9:=0) (x10:=0) k9 14 F A D A4 B1 C B2 s l;linarith only[F,D,s,A4,o,P,R,f,E,y,V,A0,j,g,J,B,ζ];linarith only[F,D,A,l,o,d,P,R,f,E,B2,y,A0,j,g,J,B,ζ]
     ·obtain V|V:=h.byR74 256;exact f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) k9 15 D lm U C B6 V B;linarith only[F,D,A4,o,d,R,f,E,B0,y,V,A0,j,g,um,B,ζ]
    ·obtain J|J:=h.byR74 256;exact f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) k9 16 g A D A5 U J B A7;linarith only[F,D,A5,g,A,n,ie,o,d,P,R,f,y,J,A0,j,C8,ζ]
   ·linarith only[D,A,lm,n,ie,av,M,P,R,A8,S,y,F,A0,j,B,A7,ζ]
  ·have y:=rest (by clear * - D;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[A,lm,A4,av,la,M,d,R,E,S,y,ut,A0,cm,j,B,A7,ζ]
theorem uBXt:Rules53 .a 256 ⟨1571799652,1229824034,-1695153956,485738397,905521193,-1391243589,0,0,419989068,2427798556,28230416,42026393,-831276806,209424966,52461058,32625470,34904144⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=h.q.hc
  have B:=h.q.hL
  have D:=h.q.hv.1
  have E:=h.q.hX
  have F:=h.q.hr
  have G:=h.q.hv.2
  have Q:=h.limit
  have R:=h.bi
  have S:=h.cz
  have V:=h.q.he.1
  have d:=h.pay.pole.1
  have l:=hz.hw
  have m:=h.pay.pos
  have s:=h.q.hi
  have A0:=h.q.he.2
  have A4:=h.pay.floor
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨M,P,n,A2⟩|⟨M,P,n,A2,A5⟩|⟨M,P⟩|⟨M,P,n⟩|⟨M,P⟩|⟨M,P,n⟩|⟨M,P,n⟩|⟨M,P⟩
  ·linarith only[M,ezr,h.so,erz,ue,s,S,P,n,A2,un,A,m,d,R,ζ]
  ·linarith only[M,ezr,h.so,erz,ue,s,P,n,un,A,m,d,A2,A5,R,ζ]
  ·rcases h.noGPay with o|⟨o,A1⟩|o
   ·linarith only[M,o,h.so,G,h.b0,D,V,az,l]
   ·rcases h.cash67 with J|⟨J,g⟩;linarith only[o,J];linarith only[M,A4,ezr,ez,erz,B,S,D,F,A,E,P,g,az,R,l,ζ]
   ·rcases h.ucJ with ⟨J,g⟩|⟨J,g⟩|⟨J,g,x,f⟩|⟨J,g,x,f⟩|⟨J,g,x,f⟩|⟨J,g,x,f⟩|⟨J,g,x,f⟩
    ·rcases h.cash67 with U|⟨U,t⟩;linarith only[J,U];linarith only[M,ezr,ez,erz,B,S,D,F,A,E,P,t,o,az,R,l,ζ]
    ·linarith only[M,ezr,ez,B,S,D,un,A,d,E,P,o,R,Q,g,A0,ζ]
    ·rcases h.ucM with U|U|U|U|⟨U,t⟩|U|U|U;linarith only[U,J];linarith only[g,U];linarith only[M,ez,x,erz,B,S,D,F,A,E,P,ut,f,R,U,J,ζ];linarith only[M,G,erz,B,U,S,D,F,V,A,E,P,ut,R,Q,J,ζ];linarith only[M,ezr,G,erz,B,t,S,D,un,V,A,d,E,P,R,Q,ζ];linarith only[M,G,x,erz,B,U,S,D,F,V,A,E,P,ut,R,J,ζ];linarith only[M,ezr,G,erz,B,U,S,D,un,V,A,d,E,P,R,Q,ζ];linarith only[M,ezr,G,erz,B,U,S,D,un,V,A,d,E,P,R,Q,ζ]
    ·rcases h.zero66 with U|U|U|U;linarith only[U,J];linarith only[g,U];rcases h.zero67 with C|C|C|⟨C,j⟩|C|C|C;linarith only[C,J];linarith only[g,C];rcases h.ucM with W|W|W|W|⟨W,y⟩|W|W|W;linarith only[W,J];linarith only[g,W];linarith only[M,erz,B,C,S,F,V,A,E,P,ut,f,R,l,W,J,ζ];linarith only[M,G,erz,B,W,S,F,V,A,E,P,ut,R,Q,l,J,ζ];linarith only[M,ezr,erz,B,y,W,S,F,un,A,d,E,P,R,Q,U,ζ];linarith only[M,ezr,G,erz,B,W,S,F,A,E,P,ut,f,R,U,J,ζ];linarith only[M,G,erz,B,W,S,D,F,A,E,P,ut,R,Q,U,J,ζ];linarith only[M,G,erz,B,W,S,D,F,A,E,P,ut,R,Q,U,J,ζ];rcases h.ucM with W|W|W|W|⟨W,y⟩|W|W|W;linarith only[W,J];linarith only[g,W];linarith only[M,ezr,erz,B,j,S,F,A,E,P,ut,f,R,W,U,J,ζ];linarith only[M,G,erz,B,W,S,F,V,A,E,P,ut,R,Q,l,J,ζ];linarith only[M,G,erz,B,y,W,S,F,A,E,P,ut,R,Q,U,J,ζ];linarith only[M,ezr,G,erz,B,W,S,F,A,E,P,ut,f,R,U,J,ζ];linarith only[M,G,erz,B,W,S,D,F,A,E,P,ut,R,Q,U,J,ζ];linarith only[M,G,erz,B,W,S,F,A,E,P,ut,R,Q,l,U,J,ζ];linarith only[M,ezr,G,erz,B,C,S,F,A,E,P,ut,f,R,U,J,ζ];rcases h.ucM with W|W|W|W|⟨W,y⟩|W|W|W;linarith only[W,J];linarith only[g,W];linarith only[M,ezr,erz,B,C,S,F,A,E,P,ut,f,R,W,U,J,ζ];linarith only[M,G,erz,B,W,S,F,V,A,E,P,ut,R,Q,l,J,ζ];linarith only[M,G,erz,B,y,S,D,F,A,E,P,ut,R,Q,U,J,ζ];linarith only[M,ezr,G,erz,B,W,S,F,A,E,P,ut,f,R,U,J,ζ];linarith only[M,G,erz,B,W,S,D,F,A,E,P,ut,R,Q,U,J,ζ];linarith only[M,G,erz,B,W,S,D,F,A,E,P,ut,R,Q,U,J,ζ];rcases h.ucM with W|W|W|W|⟨W,y⟩|W|W|W;linarith only[W,J];linarith only[g,W];linarith only[M,ezr,erz,B,C,S,F,A,E,P,ut,f,R,W,U,J,ζ];linarith only[M,G,erz,B,W,S,D,F,V,A,E,P,ut,R,Q,J,ζ];linarith only[M,G,erz,B,y,S,F,A,E,P,ut,R,Q,l,U,J,ζ];linarith only[M,ezr,G,erz,B,W,S,F,A,E,P,ut,f,R,U,J,ζ];linarith only[M,G,erz,B,W,S,D,F,A,E,P,ut,R,Q,U,J,ζ];linarith only[M,G,erz,B,W,S,D,F,A,E,P,ut,R,Q,U,J,ζ];linarith only[M,ezr,erz,B,s,S,D,un,A,d,E,P,f,R,U,A0,ζ]
    ·linarith only[M,ezr,ez,x,erz,B,S,D,A,d,E,P,ut,f,R,l,ζ]
    ·rcases h.zero67 with U|U|U|⟨U,t⟩|U|U|U;linarith only[U,J];linarith only[g,U];rcases h.ucM with C|C|C|C|⟨C,j⟩|C|C|C;linarith only[C,J];linarith only[g,C];linarith only[M,erz,B,U,S,D,F,V,A,E,P,ut,f,R,C,J,ζ];linarith only[M,ez,erz,B,C,S,D,F,V,A,E,P,ut,R,Q,J,ζ];linarith only[M,ezr,erz,B,j,C,S,D,F,un,A,d,E,P,R,Q,ζ];linarith only[M,ez,erz,B,C,S,D,F,V,A,E,P,ut,f,R,J,ζ];linarith only[M,ez,erz,B,C,S,D,F,V,A,E,P,ut,R,Q,J,ζ];linarith only[M,ez,erz,B,C,S,D,F,V,A,E,P,ut,R,Q,J,ζ];rcases h.ucM with C|C|C|C|⟨C,j⟩|C|C|C;linarith only[C,J];linarith only[g,C];linarith only[M,ezr,erz,B,t,U,S,D,F,A,E,P,ut,R,C,J,ζ];linarith only[M,G,erz,B,C,S,F,V,A,E,P,ut,R,Q,l,J,ζ];linarith only[M,ez,erz,B,j,C,S,F,V,A,E,P,ut,R,Q,J,ζ];linarith only[M,ez,G,erz,B,C,S,F,A,E,P,ut,f,R,l,J,ζ];linarith only[M,ez,G,erz,B,C,S,D,F,A,E,P,ut,R,Q,J,ζ];linarith only[M,ez,G,erz,B,C,S,D,F,A,E,P,ut,R,Q,J,ζ];linarith only[M,G,erz,B,U,S,D,F,A,E,P,ut,f,R,l,J,ζ];rcases h.ucM with C|C|C|C|⟨C,j⟩|C|C|C;linarith only[C,J];linarith only[g,C];linarith only[M,ezr,erz,B,U,S,F,A,E,P,ut,f,R,C,re,J,ζ];linarith only[M,ez,erz,B,C,S,D,F,V,A,E,P,ut,R,Q,J,ζ];linarith only[M,ez,G,erz,B,j,S,D,F,A,E,P,ut,R,Q,J,ζ];linarith only[M,G,erz,B,C,S,D,F,V,A,E,P,ut,f,R,J,ζ];linarith only[M,ez,G,erz,B,C,S,D,F,A,E,P,ut,R,Q,J,ζ];linarith only[M,ez,G,erz,B,C,S,D,F,A,E,P,ut,R,Q,J,ζ];rcases h.ucM with C|C|C|C|⟨C,j⟩|C|C|C;linarith only[C,J];linarith only[g,C];linarith only[M,ezr,erz,B,U,S,F,A,E,P,ut,f,R,C,re,J,ζ];linarith only[M,ez,erz,B,C,S,D,F,V,A,E,P,ut,R,Q,J,ζ];linarith only[M,ez,G,erz,B,j,S,D,F,A,E,P,ut,R,Q,J,ζ];linarith only[M,G,erz,B,C,S,D,F,V,A,E,P,ut,f,R,J,ζ];linarith only[M,ez,G,erz,B,C,S,D,F,A,E,P,ut,R,Q,J,ζ];linarith only[M,ez,G,erz,B,C,S,D,F,A,E,P,ut,R,Q,J,ζ]
    ·rcases h.zero67 with U|U|U|⟨U,t⟩|U|U|U;linarith only[U,J];linarith only[g,U];rcases h.ucM with C|C|C|C|⟨C,j⟩|C|C|C;linarith only[C,J];linarith only[g,C];linarith only[M,erz,B,U,S,D,F,V,A,E,P,ut,f,R,C,J,ζ];linarith only[M,ez,erz,B,C,S,D,F,V,A,E,P,ut,R,Q,J,ζ];linarith only[M,ezr,erz,B,j,C,S,D,F,un,A,d,E,P,R,Q,ζ];linarith only[M,ez,erz,B,C,S,D,F,V,A,E,P,ut,f,R,J,ζ];linarith only[M,ez,erz,B,C,S,D,F,V,A,E,P,ut,R,Q,J,ζ];linarith only[M,ez,erz,B,C,S,D,F,V,A,E,P,ut,R,Q,J,ζ];rcases h.ucM with C|C|C|C|⟨C,j⟩|C|C|C;linarith only[C,J];linarith only[g,C];linarith only[M,ezr,erz,B,t,S,D,F,A,E,P,ut,f,R,C,J,ζ];linarith only[M,G,erz,B,C,S,D,F,V,A,E,P,ut,R,Q,J,ζ];linarith only[M,ez,erz,B,j,C,S,F,V,A,E,P,ut,R,Q,J,ζ];linarith only[M,G,erz,B,C,S,D,F,A,E,P,ut,f,R,l,J,ζ];linarith only[M,ez,G,erz,B,C,S,D,F,A,E,P,ut,R,Q,J,ζ];linarith only[M,ez,G,erz,B,C,S,D,F,A,E,P,ut,R,Q,J,ζ];linarith only[M,G,erz,B,U,S,D,F,A,E,P,ut,f,R,l,J,ζ];rcases h.ucM with C|C|C|C|⟨C,j⟩|C|C|C;linarith only[C,J];linarith only[g,C];linarith only[M,ezr,erz,B,U,S,F,A,E,P,ut,f,R,C,re,J,ζ];linarith only[M,ez,erz,B,C,S,D,F,V,A,E,P,ut,R,Q,J,ζ];linarith only[M,ez,G,erz,B,j,S,D,F,A,E,P,ut,R,Q,J,ζ];linarith only[M,G,erz,B,C,S,D,F,A,E,P,ut,f,R,l,J,ζ];linarith only[M,ez,G,erz,B,C,S,D,F,A,E,P,ut,R,Q,J,ζ];linarith only[M,ez,G,erz,B,C,S,D,F,A,E,P,ut,R,Q,J,ζ];rcases h.ucM with C|C|C|C|⟨C,j⟩|C|C|C;linarith only[C,J];linarith only[g,C];linarith only[M,ezr,erz,B,U,S,F,A,E,P,ut,f,R,C,re,J,ζ];linarith only[M,ez,erz,B,C,S,D,F,V,A,E,P,ut,R,Q,J,ζ];linarith only[M,ez,G,erz,B,j,S,D,F,A,E,P,ut,R,Q,J,ζ];linarith only[M,G,erz,B,C,S,D,F,V,A,E,P,ut,f,R,J,ζ];linarith only[M,ez,G,erz,B,C,S,D,F,A,E,P,ut,R,Q,J,ζ];linarith only[M,ez,G,erz,B,C,S,D,F,A,E,P,ut,R,Q,J,ζ]
  ·linarith only[M,A4,ezr,ez,erz,B,F,A,P,E,n,az,rb,R,l,re,ζ]
  ·linarith only[A4,ezr,ez,erz,B,S,F,A,E,P,M,az,rb,R,l,re,ζ]
  ·rcases h.fix with o|⟨o,A1,A9⟩
   ·obtain J|J:=h.byR74 31
    ·linarith only[M,ez,kwz,D,J]
    ·rcases h.neg hz with U|⟨U,t⟩
     ·rcases h.vCases with C|⟨C,j,B0,A6,B1,A7⟩
      ·linarith only[M,h.so,B,P,s,S,A,m,n,J,ut,R,C,A0,o,ζ]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv C
       linarith only[M,C,ve,B,P,s,S,U,A,m,d,A6,n,R,A7,ζ]
     ·linarith only[M,ez,B,P,s,S,A,m,n,J,ut,R,U,t,o,ζ]
   ·rcases h.cash67 with J|⟨J,g⟩;linarith only[o,J];rcases h.uCases with U|⟨U,t,A8,B2,B3⟩;obtain C|C:=h.byR74 31;linarith only[M,ez,kwz,D,C];linarith only[M,h.so,B,P,s,S,A,m,o,n,C,R,A1,U,A0,ζ];obtain C|C:=h.byR74 31;linarith only[M,ez,kwz,D,C];obtain W|W:=step53 T 10;linarith only[M,B,P,s,S,A,U,A8,n,C,g,R,A1,uk,A0,W,ζ];obtain A3|A3:=h.byT74 2;linarith only[W,A3,um];linarith only[B,P,s,S,A,m,n,C,A3,R,A1,uk,um,A0,ζ]
  ·linarith only[M,ez,uv,B,kwz,s,A,m,P,E,n,ut,R,uk,um,ζ]
  ·linarith only[ez,P,uv,B,kwz,s,S,A,m,E,ut,M,R,uk,um,ζ]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have D:=h.pay.pos
  have F:=h.q.hi
  have J:=h.q.hX
  have M:=h.pay.pole.1
  have P:=h.q.hL
  have Q:=h.cz
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases ucN cost hp with ⟨B,A⟩|⟨B,A,E⟩|⟨B,A,E⟩|⟨B,A⟩;rcases hf with C|C;linarith only[A,h.q.hv.2,ie,uv,P,F,Q,D,M,hg,J,C,cm,h.bi,uk,ζ];linarith only[A,C,h.so,av,P,F,h.b0,Q,h.q.ha,h.q.hv.1,h.q.he.1,D,M,hg,J,B,cm,ζ];rcases hf with C|C;linarith only[h.so,ie,uv,P,B,F,Q,D,hg,J,E,ut,C,cm,h.bi,um,ζ];linarith only[C,h.so,av,P,F,h.b0,Q,h.q.ha,h.q.hv.1,h.q.he.1,D,M,hg,J,E,A,cm,ζ];linarith only[B,her,h.so,ie,F,Q,A,D,hg,J,E,ut,cm,h.bi,gr,um,ζ];linarith only[h.pay.floor,her,ie,av,uv,P,F,Q,J,A,ut,B,cm,h.bi,gr,hw,um,ζ]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have D:=h.q.hi
  have Q:=h.so
  have R:=h.cz
  have U:=h.q.hc
  have f:=h.q.he.1
  have g:=h.bi
  have l:=h.q.ha
  have m:=h.q.hv.1
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  obtain J|J:=h.step hg
  ·specialize eqn J
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨E,F⟩|⟨E,F,P,S⟩|⟨E,F,P,S⟩|⟨E,F,P⟩;rcases nu with C|C;linarith only[hk,Q,av,hX,D,h.b0,R,hL,l,m,f,U,A,B,hg,F,C,E,ζ];linarith only[hk,Q,ie,uv,hX,D,R,hL,U,A,hg,F,ut,C,g,E,um,ζ];rcases nu with C|C;linarith only[hk,Q,av,D,h.b0,R,P,l,m,f,U,A,B,hg,S,F,C,E,ζ];linarith only[hk,Q,ie,uv,D,R,P,U,A,hg,S,F,ut,C,g,E,um,ζ];rcases nu with C|C;linarith only[hk,Q,av,D,h.b0,R,l,m,f,U,A,B,hg,P,F,C,S,E,ζ];linarith only[hk,Q,ie,uv,D,R,U,A,hg,P,F,ut,S,C,g,E,um,ζ];linarith only[J,hk,Q,ie,D,R,un,U,A,B,P,rv,ur,F,E,g,ζ]
  ·have y:=rest (by clear * - J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with C|C;linarith only[hk,y,Q,av,D,R,l,f,A,B,J,ur,hs,C,cm,lmu,xmu,uk,ζ];rcases uca nuq with V|⟨V,j⟩;linarith only[hk,y,Q,ie,uv,D,R,A,J,ut,C,cm,lmu,xmu,g,V,um,ζ];rcases h.bucket hg with W|⟨W,d⟩|⟨W,d⟩|⟨W,d⟩;linarith only[W,J];linarith only[hk,d,y,Q,ie,D,R,un,A,B,J,rv,ur,V,j,xmu,g,ζ];linarith only[W,hk,y,Q,ie,D,R,un,A,B,d,rv,ur,V,j,xmu,g,ζ];linarith only[hk,y,Q,ie,ue,D,R,f,A,B,ut,d,V,C,cm,xmu,g,ζ]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  apply Int.not_lt.mp
  intro ζ
  have A:=high.eq
  have B:=h.q.hc
  have D:=h.q.hX
  have E:=h.q.hv.1
  have Q:=h.pay.pole.1
  have R:=h.pay.floor
  have S:=h.cz
  have W:=h.q.he.1
  have g:=h.q.hi
  have l:=h.bi
  have m:=h.pay.pos
  have o:=h.q.hv.2
  have t:=h.q.hL
  have A1:=h.q.ha
  have A4:=h.q.he.2
  have A8:=h.b0
  have B4:=h.so
  have B8:=high.w5
  have D3:=high.w2
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with J|⟨J,B0⟩|⟨J,B0⟩|⟨J,B0⟩
  ·specialize one J
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨C,F,M,B9⟩|⟨C,F,M⟩|⟨C,F,M⟩|⟨C,F⟩|⟨C,F,M,B9⟩|⟨C,F,M⟩|⟨C,F,M,_⟩|⟨C,F⟩
   ·linarith only[C,A,B4,o,hw,A8,E,A1,hg]
   ·linarith only[C,A,B4,o,hw,A8,E,A1,hg]
   ·linarith only[C,A,B4,ie,av,hw,la,A8,S,F,E,B,m,Q,hg,D,M,ζ]
   ·linarith only[C,A,B4,av,la,t,g,A8,S,E,W,B,m,Q,hg,D,F,ζ]
   ·linarith only[C,A,B4,av,la,M,g,A8,S,F,E,W,B,m,Q,hg,B9,ζ]
   ·obtain n|n:=h.byR74 89;linarith only[C,A,B4,ie,av,t,A8,S,F,E,un,B,m,Q,hg,M,n,ζ];rcases h.uCases with j|⟨j,s,C0,C2,C3⟩;rcases h.ueM high with ⟨P,B1⟩|P|⟨P,B1,B5,C1⟩|⟨P,B1,B5,C1⟩;obtain d|d:=h.byT74 0;linarith only[P,d,j];linarith only[C,J,B4,ie,t,g,S,F,W,B,m,M,n,d,l,j,ζ];linarith only[C,J,A,ie,t,g,S,F,W,B,m,Q,M,n,l,P,j,ζ];linarith only[C,A,B4,ie,t,g,A8,S,F,W,B,m,Q,B1,hg,M,j,ζ];linarith only[C,A,R,B4,o,t,A8,S,F,E,B,Q,hg,M,B5,j,A4,ζ];linarith only[C,A,B4,uv,t,g,A8,S,F,W,B,m,s,hg,C0,M,um,ζ]
   ·rcases h.ubv high with ⟨n,x⟩|⟨n,x,A9,A2⟩|⟨n,x,A9,A2⟩|⟨n,x,A9,A2,C4⟩|⟨n,x,A9,A2,C4⟩
    ·rcases h.cash67 with j|⟨j,s⟩
     ·linarith only[n,j]
     ·obtain P|P:=h.byR74 85
      ·obtain d|d:=h.byT74 87;obtain V|V:=step53 r 170;exact f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) k9 17 lm o ie E A1 hg V;rcases h.vCases with U|⟨U,C5,C6,C7,B6,C8⟩;rcases h.uCases with f|⟨f,C9,B7,D0,D1⟩;obtain A0|A0:=step53 a 0;linarith only[C,J,A,V,g,S,F,B,D,M,s,P,d,l,A0,U,f,ζ];linarith only[C,J,A,lm,A0,V,S,F,B,D,M,s,P,d,l,U,f,ζ];exact f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) k9 10 lm o E hg B7 P A4;linarith only[n,B6];obtain V|V:=step53 r 170;exact f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) k9 17 lm o ie E A1 hg V;rcases h.vCases with U|⟨U,C5,C6,C7,B6,C8⟩;rcases h.uCases with f|⟨f,C9,B7,D0,D1⟩;obtain A0|A0:=step53 T 355;obtain A5|A5:=h.byT74 88;obtain A6|A6:=step53 p 286;obtain A3|A3:=step53 b 0;linarith only[C,J,A,lm,V,S,F,B,D,M,s,P,A5,A3,U,f,A6,ζ];linarith only[C,J,A,lm,A3,V,S,F,B,D,M,s,P,A5,l,U,f,ζ];obtain A3|A3:=step53 b 0;linarith only[C,J,A,lm,R,V,A6,S,F,B,D,M,d,P,A3,U,f,ζ];linarith only[C,J,A,lm,A3,V,A6,S,F,B,D,M,d,P,l,U,f,ζ];linarith only[un,A5,A0];obtain A5|A5:=step53 k 212;exact f11 (x8:=0) (x9:=0) (x10:=0) k9 18 C J A lm o ie E A5;obtain A6|A6:=step53 p 283;linarith only[C,J,A,R,V,A5,A0,S,F,B,D,M,P,l,U,f,A6,ζ];linarith only[C,J,A,lm,R,V,A6,A0,S,F,B,D,M,P,l,U,f,ζ];exact f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) k9 10 lm o E hg B7 P A4;linarith only[un,d,B6]
      ·rcases h.uCases with d|⟨d,A7,B2,B3,D2⟩
       ·obtain V|V:=step53 p 304
        ·obtain U|U:=step53 T 340;obtain f|f:=step53 k 213;linarith only[C,A,J,lm,ie,E,un,B8,s,f,V,U];linarith only[C,J,A,R,f,ie,S,F,B,D,M,B8,s,l,d,V,U,ζ];obtain f|f:=step53 k 213;linarith only[C,J,A,R,ie,S,F,E,B,D,M,P,B8,s,l,f,d,ζ];linarith only[C,J,A,R,f,ie,S,F,E,B,D,M,P,s,l,d,V,ζ]
        ·obtain U|U:=step53 k 213
         ·linarith only[C,J,A,V,ie,S,F,E,B,D,M,P,B8,s,l,U,d,ζ]
         ·rcases ubS (show (a-a%2)%2=0 by clear * - a;omega) (by decide) (0) with f|f
          ·linarith only[C,J,A,R,ie,g,S,F,W,B,D,M,P,s,f,l,ay,d,ζ]
          ·obtain A0|A0:=step53 T 347;linarith only[C,J,A,U,ie,g,S,F,B,D,M,f,P,s,ya,l,d,A0,ζ];linarith only[C,J,A,R,U,A0,ie,g,S,F,B,D,M,f,P,ya,l,d,ζ]
       ·obtain V|V:=step53 k 213
        ·rcases ubS (show (a-a%2)%2=0 by clear * - a;omega) (by decide) (1) with U|U
         ·exact f11 (x9:=0) (x10:=0) k9 20 C J A lm ie E P U V ay
         ·obtain f|f:=step53 r 172;exact f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) k9 21 lm ie E hg U P ya f;linarith only[C,J,A,R,f,ie,S,F,E,B,D,M,B8,s,l,V,um,ζ]
        ·obtain U|U:=step53 r 172;exact f11 (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) k9 22 C A V hg B2 U;obtain f|f:=h.byR74 86;linarith only[C,J,A,R,U,V,uv,g,S,F,B,d,D,M,s,f,l,ζ];linarith only[C,J,A,R,V,uv,g,S,F,W,B,d,D,M,f,s,l,ζ]
    ·obtain j|j:=h.byR74 85
     ·obtain P|P:=step53 r 170;exact f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) k9 23 A lm o x E A1 hg P;rcases h.vCases with d|⟨d,A7,B2,B3,D2,D5⟩;obtain V|V:=step53 p 798;exact f11 (x9:=0) (x10:=0) k9 24 C J A o x E A2 j A4 V;obtain U|U:=step53 k 213;linarith only[C,J,A,P,V,S,F,B,D,M,ut,A9,j,l,d,U,n,ζ];linarith only[J,P,U,g,S,F,A1,B,D,M,ut,A2,j,l,d,n,ζ];linarith only[d,A,A7,o,hg,j,A4,D3]
     ·rcases h.vCases with P|⟨P,B1,B5,C1,D6,D4⟩
      ·rcases h.ueM high with ⟨d,A7⟩|d|⟨d,A7,B2,B3⟩|⟨d,A7,B2,B3⟩
       ·linarith only[d,n]
       ·linarith only[C,J,A,g,S,F,W,B,D,M,j,ut,A2,l,d,P,n,ζ]
       ·rcases ubS (show (a-a%2)%2=0 by clear * - a;omega) (by decide) (0) with V|V
        ·linarith only[A7,V,ay]
        ·obtain U|U:=step53 p 829;linarith only[C,J,A,ie,x,S,F,B,D,M,j,ut,B3,l,P,U,n,ζ];linarith only[C,J,A,U,x,g,S,F,W,B,A7,D,M,ut,l,P,n,ζ]
       ·linarith only[C,J,A,x,g,S,F,B,D,M,j,ut,B2,B3,l,P,n,ζ]
      ·linarith only[C,J,A,B1,P,ie,g,S,F,B,Q,D,M,j,A2,l,D4,ζ]
    ·rcases h.vCases with j|⟨j,s,C0,C2,C3,D7⟩;obtain P|P:=step53 k 213;exact f11 (x8:=0) (x9:=0) (x10:=0) k9 25 C J A lm x j P A4;linarith only[C,A,P,g,S,F,A1,B,hg,D,M,ut,A9,A2,l,j,n,ζ];linarith only[j,s,g,A9,A4,D3]
    ·linarith only[C,J,A,lm,ie,S,F,E,W,B,D,M,ut,x,A2,l,n,ζ]
    ·linarith only[C,J,A,lm,ie,S,F,E,W,B,D,M,ut,x,A2,l,n,ζ]
   ·rcases se J C with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[J,A,lm,R,ie,av,t,S,A1,W,B,Q,D,F,C,l,D3,ζ]
    ·linarith only[J,A,lm,R,ie,av,t,S,A1,W,B,Q,D,F,ge8,l,D3,ζ]
  ·have y:=rest (by clear * - J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[J,A,B0,lm,ie,av,la,t,g,A8,S,A1,W,m,Q,D,y,ζ]
  ·have y:=rest (by clear * - J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[J,A,lm,ie,av,la,t,g,A8,S,A1,W,m,Q,D,y,B0,ζ]
  ·have y:=rest (by clear * - J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[A,lm,ie,av,la,t,g,A8,S,un,W,m,Q,D,y,J,B0,ζ]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
